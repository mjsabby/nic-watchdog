use std::error::Error;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

const DEFAULT_INTERFACE: &str = "enp16s0";
const DEFAULT_MESSAGE: &str = "PCIe link lost, device now detached";
const STATE_DIR: &str = "/var/lib/nic-watchdog";
const MAX_ATTEMPTS: u32 = 3;
const RETRY_SECONDS: u64 = 60;
const VERIFY_SECONDS: u64 = 30;
type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::other(message.into())
}

fn write_control(path: &Path, value: &str) -> io::Result<()> {
    OpenOptions::new()
        .write(true)
        .truncate(true)
        .open(path)?
        .write_all(value.as_bytes())
}

struct Target {
    interface: String,
    device: PathBuf,
    bdf: String,
    driver: PathBuf,
    driver_name: String,
    vendor: String,
    product: String,
}

impl Target {
    fn discover(interface: &str) -> Result<Self> {
        if interface.is_empty()
            || interface.len() > 15
            || interface == "."
            || interface == ".."
            || !interface
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || b"_.-".contains(&byte))
        {
            return Err(invalid("invalid interface name").into());
        }
        Self::from_device(
            interface,
            fs::canonicalize(Path::new("/sys/class/net").join(interface).join("device"))?,
        )
    }

    fn from_device(interface: &str, device: PathBuf) -> Result<Self> {
        if fs::canonicalize(device.join("subsystem"))? != Path::new("/sys/bus/pci") {
            return Err(invalid("only PCI network interfaces are supported").into());
        }
        let driver = fs::canonicalize(device.join("driver"))?;
        let name = |path: &Path| -> Result<String> {
            Ok(path
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or_else(|| invalid("invalid PCI device or driver name"))?
                .to_owned())
        };
        let target = Self {
            interface: interface.to_owned(),
            bdf: name(&device)?,
            driver_name: name(&driver)?,
            vendor: fs::read_to_string(device.join("vendor"))?,
            product: fs::read_to_string(device.join("device"))?,
            device,
            driver,
        };
        if !target.validate()? {
            return Err(invalid("driver detached during discovery; retry when it is bound").into());
        }
        Ok(target)
    }

    fn validate(&self) -> Result<bool> {
        if fs::read_to_string(self.device.join("vendor"))? != self.vendor
            || fs::read_to_string(self.device.join("device"))? != self.product
        {
            return Err(invalid("PCI device identity changed; refusing reset").into());
        }
        let bound = match fs::read_link(self.device.join("driver")) {
            Ok(_) => {
                if fs::canonicalize(self.device.join("driver"))? != self.driver {
                    return Err(invalid("device is bound to an unexpected driver").into());
                }
                // Resetting one PCI function affects all of its network ports.
                if fs::read_dir(self.device.join("net"))?.count() != 1
                    || !self.device.join("net").join(&self.interface).is_dir()
                {
                    return Err(
                        invalid("expected a single-port PCI function; refusing reset").into(),
                    );
                }
                true
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(error.into()),
        };
        if !fs::read_to_string(self.device.join("reset_method"))?
            .split_whitespace()
            .any(|method| method == "flr")
        {
            return Err(invalid(
                "function-level reset unavailable; refusing a shared PCI bus reset",
            )
            .into());
        }
        Ok(bound)
    }
}

fn reset_device(target: &Target) -> Result<()> {
    let bound = target.validate()?;
    // Restrict the kernel to FLR: its default fallback can reset sibling devices.
    write_control(&target.device.join("reset_method"), "flr\n")?;
    if bound {
        write_control(&target.driver.join("unbind"), &target.bdf)?;
    }
    let reset = write_control(&target.device.join("reset"), "1\n");
    // Always try to reattach the driver, including when reset fails.
    let bind = write_control(&target.driver.join("bind"), &target.bdf);
    match (reset, bind) {
        (Ok(()), Ok(())) => Ok(()),
        (reset, bind) => {
            Err(invalid(format!("reset result: {reset:?}; rebind result: {bind:?}")).into())
        }
    }
}

fn failure_sequence(record: &str, target: &Target, failure_message: &str) -> Option<u64> {
    let (header, message) = record.split_once(';')?;
    let mut fields = header.split(',');
    let facility_priority = fields.next()?.parse::<u32>().ok()?;
    let sequence = fields.next()?.parse::<u64>().ok()?;
    fields.next()?.parse::<u64>().ok()?;
    fields.next()?;
    // Only kernel-facility records, not user-injected /dev/kmsg messages.
    if facility_priority >> 3 != 0 {
        return None;
    }
    let prefix = format!("{} {}", target.driver_name, target.bdf);
    let message = message.lines().next()?.strip_prefix(&prefix)?;
    if message != format!(" {}: {failure_message}", target.interface)
        && message != format!(": {failure_message}")
    {
        return None;
    }
    Some(sequence)
}

fn kernel_log() -> Result<File> {
    let fd = rustix::fs::open(
        "/dev/kmsg",
        rustix::fs::OFlags::RDONLY | rustix::fs::OFlags::CLOEXEC | rustix::fs::OFlags::NONBLOCK,
        rustix::fs::Mode::empty(),
    )?;
    let mut file = File::from(fd);
    // Ignore historical failures: replaying an old event could reset a healthy NIC.
    file.seek(SeekFrom::End(0))?;
    Ok(file)
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Budget {
    attempts: u32,
    last_uptime: u64,
}

impl Budget {
    fn parse(text: &str, boot_id: &str) -> Result<Self> {
        let fields: Vec<_> = text.split_whitespace().collect();
        let [saved_boot, attempts, last_uptime] = fields.as_slice() else {
            return Err(
                invalid("invalid recovery state; refusing to discard the attempt limit").into(),
            );
        };
        let budget = Self {
            attempts: attempts.parse()?,
            last_uptime: last_uptime.parse()?,
        };
        if *saved_boot == boot_id {
            Ok(budget)
        } else {
            Ok(Self::default())
        }
    }

    fn reserve(&mut self, directory: &Path, boot_id: &str, uptime: u64) -> Result<()> {
        if self.attempts >= MAX_ATTEMPTS {
            return Err(invalid(
                "three recovery attempts already used this boot; refusing further resets",
            )
            .into());
        }
        let attempts = self.attempts.saturating_add(1);
        let text = format!("{boot_id} {attempts} {uptime}\n");
        let path = directory.join("attempts");
        let mut file = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .mode(0o600)
            .open(path)?;
        file.write_all(text.as_bytes())?;
        file.sync_all()?;
        File::open(directory)?.sync_all()?;
        self.attempts = attempts;
        self.last_uptime = uptime;
        Ok(())
    }

    fn cooldown(&self, uptime: u64) -> u64 {
        if self.attempts == 0 {
            0
        } else {
            self.last_uptime
                .saturating_add(RETRY_SECONDS)
                .saturating_sub(uptime)
        }
    }
}

fn state(boot_id: &str) -> Result<(File, Budget)> {
    fs::DirBuilder::new()
        .mode(0o700)
        .recursive(true)
        .create(STATE_DIR)?;
    let metadata = fs::symlink_metadata(STATE_DIR)?;
    if !metadata.is_dir() || metadata.uid() != 0 || metadata.mode() & 0o022 != 0 {
        return Err(invalid(
            "state directory must be a root-owned directory, not writable by others",
        )
        .into());
    }
    let lock = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .mode(0o600)
        .open(Path::new(STATE_DIR).join("lock"))?;
    lock.try_lock()?;
    let budget = match fs::read_to_string(Path::new(STATE_DIR).join("attempts")) {
        Ok(text) => Budget::parse(&text, boot_id)?,
        Err(error) if error.kind() == io::ErrorKind::NotFound => Budget::default(),
        Err(error) => return Err(error.into()),
    };
    Ok((lock, budget))
}

fn uptime() -> Result<u64> {
    let text = fs::read_to_string("/proc/uptime")?;
    let seconds = text
        .split_whitespace()
        .next()
        .and_then(|value| value.split('.').next());
    Ok(seconds
        .ok_or_else(|| invalid("invalid /proc/uptime"))?
        .parse()?)
}

fn default_gateway(routes: &str, interface: &str) -> Option<Ipv4Addr> {
    routes.lines().find_map(|line| {
        let mut fields = line.split_whitespace();
        if fields.next()? != interface || fields.next()? != "00000000" {
            return None;
        }
        let gateway = u32::from_str_radix(fields.next()?, 16).ok()?;
        let flags = u32::from_str_radix(fields.next()?, 16).ok()?;
        if flags & 3 != 3 || gateway == 0 {
            return None;
        }
        Some(Ipv4Addr::from(gateway.to_le_bytes()))
    })
}

fn network_ready(target: &Target) -> Result<()> {
    let net = Path::new("/sys/class/net").join(&target.interface);
    if fs::canonicalize(net.join("device"))? != target.device {
        return Err(invalid("interface no longer belongs to the expected PCI device").into());
    }
    if fs::read_to_string(net.join("carrier"))?.trim() != "1" {
        return Err(invalid("no Ethernet carrier").into());
    }
    let gateway = default_gateway(&fs::read_to_string("/proc/net/route")?, &target.interface)
        .ok_or_else(|| invalid("IPv4 default route not restored on the target interface"))?;
    // UDP connect performs a local route lookup; it sends no traffic.
    let socket = UdpSocket::bind(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0))?;
    socket.connect(SocketAddrV4::new(gateway, 9))?;
    if socket.local_addr()?.ip().is_unspecified() {
        return Err(invalid("no local IPv4 source address").into());
    }
    Ok(())
}

fn wait(seconds: u64, stop: &AtomicBool) -> bool {
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(seconds) {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        thread::sleep(Duration::from_millis(100));
    }
    !stop.load(Ordering::Relaxed)
}

fn verify_network(target: &Target, stop: &AtomicBool) -> bool {
    let start = Instant::now();
    loop {
        match network_ready(target) {
            Ok(()) => {
                eprintln!(
                    "recovered: carrier, IPv4 route and source address restored; remote reachability not tested"
                );
                return true;
            }
            Err(error) if start.elapsed() >= Duration::from_secs(VERIFY_SECONDS) => {
                eprintln!("network did not recover within {VERIFY_SECONDS}s: {error}");
                return false;
            }
            Err(_) => {
                if !wait(1, stop) {
                    return false;
                }
            }
        }
    }
}

fn recover(target: &Target, budget: &mut Budget, boot_id: &str, stop: &AtomicBool) -> Result<()> {
    loop {
        if budget.attempts >= MAX_ATTEMPTS {
            return Err(invalid(
                "recovery budget exhausted (three attempts per boot); manual intervention required",
            )
            .into());
        }
        if !wait(budget.cooldown(uptime()?), stop) {
            return Ok(());
        }
        budget.reserve(Path::new(STATE_DIR), boot_id, uptime()?)?;
        eprintln!(
            "recovery attempt {}/{MAX_ATTEMPTS}: {} ({})",
            budget.attempts, target.bdf, target.interface
        );
        // SIGTERM/SIGINT only set a flag, so stopping cannot interrupt unbind/reset/bind.
        match reset_device(target) {
            Ok(()) if verify_network(target, stop) => return Ok(()),
            Ok(()) => {}
            Err(error) => eprintln!("recovery failed: {error}"),
        }
        if stop.load(Ordering::Relaxed) {
            return Ok(());
        }
    }
}

fn run() -> Result<()> {
    let mut recover_enabled = false;
    let mut check = false;
    let mut option_seen = false;
    let mut interface = DEFAULT_INTERFACE.to_owned();
    let mut failure_message = DEFAULT_MESSAGE.to_owned();
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        if argument == "--help" || argument == "-h" {
            println!(
                "nic-watchdog [--interface NAME] [--failure-message TEXT] [--dry-run | --recover | --check]\n\
                 Watches one single-port PCI NIC; discovers its PCI address, driver and identity.\n\
                 --interface: network interface to watch (default: {DEFAULT_INTERFACE}).\n\
                 --failure-message: exact kernel message body (default: {DEFAULT_MESSAGE}).\n\
                 Matches 'DRIVER PCI [INTERFACE]: TEXT'; other drivers need their exact message.\n\
                 Default/--dry-run: log matching failures, never write sysfs or recovery state.\n\
                 --check: read-only hardware, kernel-log access and local network checks, then exit.\n\
                 --recover: unbind, FLR-only reset, rebind; networkd restores configuration.\n\
                 Recovery needs root; at most 3 attempts per boot, at least 60 seconds apart.\n\
                 No subprocesses, bus resets, remove/rescan, or reboot fallback.\n\
                 Requires a bound driver at startup and IPv4 default routing for verification.\n\
                 A device that disappears completely may still need a power cycle."
            );
            return Ok(());
        }
        if argument == "--interface" || argument == "--failure-message" {
            let value = arguments
                .next()
                .ok_or_else(|| invalid(format!("missing value for {argument}")))?;
            if argument == "--interface" {
                interface = value;
            } else {
                if value.trim().is_empty() || value.chars().any(char::is_control) {
                    return Err(invalid("failure message must be a nonempty single line").into());
                }
                failure_message = value;
            }
            continue;
        }
        if option_seen {
            return Err(invalid("choose only one of --dry-run, --recover, --check").into());
        }
        match argument.as_str() {
            "--recover" => recover_enabled = true,
            "--check" => check = true,
            "--dry-run" => {}
            _ => return Err(invalid(format!("unknown argument: {argument}")).into()),
        }
        option_seen = true;
    }
    let target = Target::discover(&interface)?;
    let mut log = kernel_log()?;
    if check {
        network_ready(&target)?;
        println!(
            "{} ({}): {} bound, identity pinned, FLR supported, kernel log readable; carrier and IPv4 routing ready",
            target.bdf, target.interface, target.driver_name
        );
        return Ok(());
    }
    let boot_id = fs::read_to_string("/proc/sys/kernel/random/boot_id")?;
    let boot_id = boot_id.trim();
    let (_lock, mut budget) = if recover_enabled {
        let (lock, budget) = state(boot_id)?;
        (Some(lock), budget)
    } else {
        (None, Budget::default())
    };
    let stop = Arc::new(AtomicBool::new(false));
    signal_hook::flag::register(signal_hook::consts::SIGTERM, Arc::clone(&stop))?;
    signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&stop))?;
    eprintln!(
        "watching future kernel events for {} ({}), driver={}; mode={}; attempts this boot={}; failure message={failure_message:?}",
        target.bdf,
        target.interface,
        target.driver_name,
        if recover_enabled {
            "RECOVER"
        } else {
            "DRY-RUN"
        },
        budget.attempts
    );
    let mut buffer = [0_u8; 65536];
    let mut last_sequence = None;
    while !stop.load(Ordering::Relaxed) {
        let count = match log.read(&mut buffer) {
            Ok(count) => count,
            Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(250));
                continue;
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) if error.raw_os_error() == Some(rustix::io::Errno::PIPE.raw_os_error()) => {
                eprintln!("WARNING: kernel log overrun; some failure events may have been lost");
                continue;
            }
            Err(error) => return Err(error.into()),
        };
        if count == 0 {
            return Err(invalid("unexpected EOF reading kernel log").into());
        }
        let bytes = buffer
            .get(..count)
            .ok_or_else(|| invalid("invalid kernel record length"))?;
        let record = String::from_utf8_lossy(bytes);
        if let Some(sequence) = failure_sequence(&record, &target, &failure_message)
            && last_sequence.is_none_or(|last| sequence > last)
        {
            last_sequence = Some(sequence);
            eprintln!("detected target failure at kernel sequence {sequence}");
            if recover_enabled {
                recover(&target, &mut budget, boot_id, &stop)?;
            } else {
                eprintln!(
                    "DRY-RUN: would unbind {}, reset using FLR, and rebind {}",
                    target.bdf, target.driver_name
                );
            }
        }
    }
    eprintln!("stopped");
    Ok(())
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("nic-watchdog: {error}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;
    use std::sync::atomic::AtomicU64;

    static NEXT_DIRECTORY: AtomicU64 = AtomicU64::new(0);

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Result<Self> {
            let id = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
            let root =
                std::env::temp_dir().join(format!("nic-watchdog-test-{}-{id}", std::process::id()));
            fs::create_dir(&root)?;
            let fixture = Self(root);
            fs::create_dir(fixture.0.join("device"))?;
            fs::create_dir(fixture.0.join("r8169"))?;
            fs::create_dir_all(fixture.0.join("device/net/test0"))?;
            for (file, value) in [
                ("vendor", "0x10ec\n"),
                ("device", "0x8125\n"),
                ("reset_method", "flr bus\n"),
                ("reset", ""),
            ] {
                fs::write(fixture.0.join("device").join(file), value)?;
            }
            symlink("/sys/bus/pci", fixture.0.join("device/subsystem"))?;
            symlink("../r8169", fixture.0.join("device/driver"))?;
            fs::write(fixture.0.join("r8169/bind"), "")?;
            fs::write(fixture.0.join("r8169/unbind"), "")?;
            Ok(fixture)
        }

        fn target(&self) -> Result<Target> {
            Target::from_device("test0", self.0.join("device"))
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn matches_only_target_kernel_failure_records() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        let message = format!(
            "{} {} {}: {DEFAULT_MESSAGE}\n",
            target.driver_name, target.bdf, target.interface
        );
        let sequence = |record: &str| failure_sequence(record, &target, DEFAULT_MESSAGE);
        assert_eq!(sequence(&format!("3,42,123,-;{message}")), Some(42));
        assert_eq!(
            sequence(&format!(
                "3,42,123,-;{} {}: {DEFAULT_MESSAGE}\n",
                target.driver_name, target.bdf
            )),
            Some(42)
        );
        for record in [
            format!("11,42,123,-;{message}"),
            format!(
                "3,42,123,-;{}",
                message.replace(&target.bdf, "other-device")
            ),
            format!(
                "3,42,123,-;{}",
                message.replace(&target.interface, "other0")
            ),
            format!("3,42,123,-;{}", message.replace(&target.driver_name, "igc")),
            format!("3,42,123,-;prefix {message}"),
            format!("3,42,123,-;{message}").replace(",42,", ",bad,"),
            "malformed".to_owned(),
        ] {
            assert_eq!(sequence(&record), None);
        }
        let custom = format!(
            "3,43,123,-;{} {}: custom failure\n",
            target.driver_name, target.bdf
        );
        assert_eq!(
            failure_sequence(&custom, &target, "custom failure"),
            Some(43)
        );
        assert_eq!(sequence(&custom), None);
        Ok(())
    }

    #[test]
    fn resets_only_function_then_rebinds() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        reset_device(&target)?;
        assert_eq!(
            fs::read_to_string(fixture.0.join("device/reset_method"))?,
            "flr\n"
        );
        assert_eq!(fs::read_to_string(fixture.0.join("device/reset"))?, "1\n");
        assert_eq!(
            fs::read_to_string(fixture.0.join("r8169/unbind"))?,
            target.bdf
        );
        assert_eq!(
            fs::read_to_string(fixture.0.join("r8169/bind"))?,
            target.bdf
        );
        Ok(())
    }

    #[test]
    fn failed_reset_still_attempts_rebind() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::remove_file(fixture.0.join("device/reset"))?;
        assert!(reset_device(&target).is_err());
        assert_eq!(
            fs::read_to_string(fixture.0.join("r8169/bind"))?,
            target.bdf
        );
        Ok(())
    }

    #[test]
    fn can_retry_when_previous_bind_failed() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::remove_file(fixture.0.join("device/driver"))?;
        reset_device(&target)?;
        assert_eq!(fs::read_to_string(fixture.0.join("r8169/unbind"))?, "");
        assert_eq!(
            fs::read_to_string(fixture.0.join("r8169/bind"))?,
            target.bdf
        );
        Ok(())
    }

    #[test]
    fn refuses_wrong_device_driver_or_bus_only_reset_before_unbinding() -> Result<()> {
        for (file, value) in [
            ("vendor", "0x1234"),
            ("device", "0xffff"),
            ("reset_method", "bus"),
        ] {
            let fixture = Fixture::new()?;
            let target = fixture.target()?;
            fs::write(fixture.0.join("device").join(file), value)?;
            assert!(reset_device(&target).is_err());
            assert_eq!(fs::read_to_string(fixture.0.join("r8169/unbind"))?, "");
        }
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::remove_file(fixture.0.join("device/driver"))?;
        fs::create_dir(fixture.0.join("other"))?;
        symlink("../other", fixture.0.join("device/driver"))?;
        assert!(reset_device(&target).is_err());
        assert_eq!(fs::read_to_string(fixture.0.join("r8169/unbind"))?, "");
        Ok(())
    }

    #[test]
    fn refuses_missing_controls_and_surfaces_rebind_failure() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::remove_file(fixture.0.join("r8169/unbind"))?;
        assert!(reset_device(&target).is_err());
        assert_eq!(fs::read_to_string(fixture.0.join("device/reset"))?, "");
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::remove_file(fixture.0.join("r8169/bind"))?;
        assert!(reset_device(&target).is_err());
        Ok(())
    }

    #[test]
    fn refuses_non_pci_and_shared_network_functions() -> Result<()> {
        let fixture = Fixture::new()?;
        let target = fixture.target()?;
        fs::create_dir(fixture.0.join("device/net/other0"))?;
        assert!(reset_device(&target).is_err());
        assert_eq!(fs::read_to_string(fixture.0.join("r8169/unbind"))?, "");
        fs::remove_file(fixture.0.join("device/subsystem"))?;
        symlink("/sys/bus/usb", fixture.0.join("device/subsystem"))?;
        assert!(fixture.target().is_err());
        for interface in [
            "",
            ".",
            "..",
            "../enp16s0",
            "/sys",
            "bad name",
            "0123456789012345",
        ] {
            assert!(Target::discover(interface).is_err());
        }
        Ok(())
    }

    #[test]
    fn budget_survives_restart_and_refuses_fourth_attempt() -> Result<()> {
        let fixture = Fixture::new()?;
        let mut budget = Budget::default();
        for now in [100, 160, 220] {
            budget.reserve(&fixture.0, "boot", now)?;
            budget = Budget::parse(&fs::read_to_string(fixture.0.join("attempts"))?, "boot")?;
        }
        assert_eq!(budget.attempts, 3);
        assert!(budget.reserve(&fixture.0, "boot", 280).is_err());
        assert_eq!(
            Budget::parse("old-boot 3 220", "new-boot")?,
            Budget::default()
        );
        assert_eq!(budget.cooldown(250), 30);
        assert_eq!(budget.cooldown(300), 0);
        assert!(Budget::parse("boot garbage", "boot").is_err());
        assert!(Budget::parse("boot nope 0", "boot").is_err());
        Ok(())
    }

    #[test]
    fn selects_only_an_active_target_default_gateway() {
        let route = "enp16s0 00000000 0100A8C0 0003 0 0 0 00000000 0 0 0\n";
        assert_eq!(
            default_gateway(route, "enp16s0"),
            Some(Ipv4Addr::new(192, 168, 0, 1))
        );
        assert_eq!(
            default_gateway(&route.replace("enp16s0", "other"), "other"),
            Some(Ipv4Addr::new(192, 168, 0, 1))
        );
        assert_eq!(default_gateway(route, "other"), None);
        assert_eq!(
            default_gateway(&route.replace("0003", "0000"), "enp16s0"),
            None
        );
        assert_eq!(
            default_gateway(&route.replace("00000000", "00000001"), "enp16s0"),
            None
        );
        assert_eq!(default_gateway("malformed", "enp16s0"), None);
    }
}
