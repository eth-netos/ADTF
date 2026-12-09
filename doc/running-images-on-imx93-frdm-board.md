# Running images on the FRDM i.MX93 board

Living planning document on how to load images built in the adtf3
container (see `doc/building/building_imx93_images.md`) onto the NXP FRDM
i.MX93 board, boot them, reset or power-cycle the board, and use its
console, all from inside the container.

Decisions (D…) and open questions (Q…) keep their numbers, as in the
build document. A resolved question is removed from "Open questions" and
becomes a decision that names it. Decisions marked *(proposed)* were
written by an agent and still need the human project owner's
confirmation.

## Goals

G1. Load a newly built image onto the board and boot it from inside the
container, with no physical action (no SD card, no buttons, no DIP
switches). One-time physical setup (cables, switches, wiring) is ok.

G2. Reset or power-cycle the board from inside the container, also when a
bad image has hung it.

G3. Read the board's console and run commands in its booted Linux from
inside the container.

G4. `sudo` on the desktop host is used only for one-time setup, never per
image. Agents can later do G1–G3 on their own.

Short answer: all four are possible. G1 and G3 need only USB cables and
a one-time change to the host and to how the container is started. G2
needs one extra piece of hardware, because the board cannot be
power-cycled over its own USB ports (Q1).

## Verified facts

From the board manual (UM12181, "FRDM-IMX93 Board User Manual", read by
an agent on 2026-12-02), unless stated otherwise.

### Connectors, power and buttons

| Part | What it is                                                        |
|------|-------------------------------------------------------------------|
| P1   | USB-C **power only**, USB PD sink, VBUS_IN 12 V–20 V, no data     |
| P2   | USB-C 2.0, i.MX93 USB1 controller, device or host                 |
| P16  | USB-C, CH342F USB-to-dual-UART debug chip                         |
| P17  | USB-A 2.0, i.MX93 USB2 controller                                 |
| P19  | 2-pin header, `SYS_nRST`                                          |
| P14  | 3-pin SWD header                                                  |
| P3/4 | Two Gigabit Ethernet RJ45 jacks                                   |
| K1   | Power button on the SoC's `ONOFF` pin (PMIC on/off, ~5 s to off)  |

- "P1 … is used for power only. It does not support USB data transfer.
  It is the only power supply port therefore it must always be supplied
  for system power." So the board needs a USB PD power supply that can
  deliver 12 V–20 V; a PC USB port or a USB hub cannot power it.
- The manual lists no reset button. Reset is only available on the P19
  header; what exactly `SYS_nRST` is wired to is "see the board
  schematic" (Q4).
- Storage: 32 GB eMMC (default boot device) and a microSD slot.

### Boot modes (SW1)

| SW1[3:0] | Boot device             |
|----------|-------------------------|
| 0001     | Serial downloader (USB) |
| 0010     | eMMC (uSDHC1), default  |
| 0011     | microSD (uSDHC2)        |

The serial downloader uses the USB port P2 (USB1). With SW1 at `0001`,
the boot ROM waits for an image over USB after every power-on and reset.
On our board, `0001` is switch 1 up and switches 2 to 4 down, looking at
the numbers 1234 printed on the switch (experiment 000006).

### Debug UART

P16 gives two serial ports through the CH342F: the first is the
Cortex-A55 console (LPUART1, which Linux calls `ttyLP0`, matching
`SERIAL_CONSOLES = "115200;ttyLP0"` of our build), the second is the
Cortex-M33 console. Settings: 115200 baud, 8N1. U-Boot's documentation
for this board says the console shows up as `/dev/ttyACM0` on a Linux
host, which is what we see (experiment 000006).

### Our build (checked by an agent on 2026-12-02)

- `DEPLOY_DIR_IMAGE` has everything a RAM boot needs: `imx-boot` (the
  boot container with SPL, TF-A, U-Boot and the ELE and DDR firmware),
  the kernel `Image`, and `imx93-11x11-frdm.dtb`. Since experiment
  000005, also the root file system as a RAM disk (D2).
- The built U-Boot (`u-boot.bin`) has fastboot and NXP's manufacturing
  mode: when it is started over USB, it runs `bootcmd_mfg`, which starts
  fastboot over USB unless a RAM disk is already loaded. That is what
  `uuu` talks to after loading the boot container.
- Root logs in on the console without a password (D10).

### The board on our desktop (experiment 000006)

Seen by the human project owner on the host, and by an agent in the
container on 2026-12-09:

- With SW1 at `0001` and the cables of D3 plugged in, `lsusb` on the
  host shows two new devices:

  ```
  Bus 003 Device 005: ID 1a86:55d2 QinHeng Electronics USB Dual_Serial
  Bus 003 Device 006: ID 1fc9:014e NXP Semiconductors OO Blank 93
  ```

  So 5 V on P1 is enough for the boot ROM to start and wait in the
  serial downloader.
- The CH342F uses Linux's `cdc_acm` driver: its first port (USB interface
  0) is `ttyACM0`, its second (interface 2) `ttyACM1`, both major 166,
  owned by `root:dialout` with mode `0660`. The host's standard udev
  rules give them stable names that include this board's CH342F serial
  number:

  ```
  /dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if00 -> ../../ttyACM0
  /dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if02 -> ../../ttyACM1
  ```

- In the container (recreated with the options of D4), `uuu -lsusb`
  lists the board: `3:2  MX93  SDPS:  0x1FC9 0x014E  0x0001`. The
  board's USB device belongs to `plugdev`, as the D5 rule sets.
- The host's `plugdev` group is 46, like the container's. `ttyACM*` show
  up as group `dialout` in the container too, so the host's `dialout` is
  20, like the container's.
- The container can open the console port through the read-only bind
  mount of D4 (experiment 000007). Not seen yet: whether the ports stay
  present while the board has no power (Q5).

### The container

- Started with `--cap-drop ALL`, so it cannot create device nodes. Since
  experiment 000006, it is started with the options of D4
  (`setup/adtf3-sandbox/README.md`).
- Installed already (adtf3 Dockerfile): `uuu` 1.5.243 (NXP's Universal
  Update Utility, uses libusb), `picocom`, `minicom`, `socat`,
  `python3-serial` and `pexpect`. The `ubuntu` user is in the groups
  `dialout` (20) and `plugdev` (46).

## Boot phases

How the board boots with SW1 at `0001` (D1) and `uuu` (D2). "Console"
means the first CH342F port (LPUART1, `ttyLP0`). Facts about our build
were checked by an agent on 2026-12-02 in `DEPLOY_DIR_IMAGE` and in the
`imx-atf` submodule. All phases were seen on the board's console in
experiment 000007.

| # | Phase           | Runs on, where       | Output        | Loaded by       |
|---|-----------------|----------------------|---------------|-----------------|
| 1 | Boot ROM        | A55, on-chip ROM     | none          | (in the chip)   |
| 2 | ELE firmware    | EdgeLock enclave     | none          | boot ROM, USB   |
| 3 | U-Boot SPL      | A55, EL3, OCRAM      | console       | boot ROM, USB   |
| 4 | TF-A BL31       | A55, EL3, OCRAM      | console (boot)| SPL, USB        |
| 5 | U-Boot          | A55, EL2, DDR        | console       | SPL, USB        |
| 6 | Linux kernel    | A55, EL2/EL1, DDR    | console       | U-Boot, fastboot|
| 7 | User space      | A55, EL0, RAM disk   | console login | U-Boot, fastboot|

1. **Boot ROM.** Reads `BOOT_MODE` (SW1), sees "serial downloader", and
   waits on P2 for the USB serial download protocol (SDP). `uuu` sends
   the file `imx-boot`. The ROM prints nothing; `uuu` and the USB device
   list are the only signs of this phase.
2. **ELE firmware.** The first container in `imx-boot` holds
   `mx93a1-ahab-container.img`, NXP's unmodified firmware (build doc D1)
   for the EdgeLock Secure Enclave, which the ROM hands to the enclave.
   The enclave then checks the next container. No output.
3. **U-Boot SPL.** Runs from on-chip RAM (OCRAM), sets up clocks and the
   PMIC, trains the DDR with the `lpddr4_*` firmware, and prints
   `U-Boot SPL 2026.04-…`. Then it asks the boot ROM (its "ROM API") for
   the next container of the same `imx-boot` file, which `uuu` keeps
   sending over USB. That container holds TF-A and U-Boot.
4. **TF-A BL31** (`bl31-imx93.bin`, built from our `imx-atf` submodule,
   build doc D18). Runs at EL3 from OCRAM (`BL31_BASE` = `0x204E0000`),
   prints its banner, sets up the secure world (TrustZone address space
   controller, power control), and drops to U-Boot at EL2 at
   `0x80200000`. **BL31 stays in memory** after that: Linux calls it
   (PSCI, through `SMC`) to start the second core, reboot, power off and
   suspend, and through NXP's SiP calls.
5. **U-Boot.** Started over USB, so it runs `bootcmd_mfg`, which starts
   fastboot on P2. `uuu` sends the kernel, device tree and RAM disk,
   and tells U-Boot to run `booti`.
6. **Linux kernel.** Starts at EL2, prints its log on `ttyLP0`, and uses
   TF-A's PSCI to bring up the second Cortex-A55 core.
7. **User space.** `init` from the RAM disk, then a login prompt on
   `ttyLP0`, as root without a password (D10).

Without `uuu`, the board stops in phase 1 and waits; that is what makes
D1 safe. A hang in phases 2 to 7 needs a reset or power cycle (Q1),
after which the board is back in phase 1.

### TF-A's debug output

From `plat/imx/imx93/` in the `imx-atf` submodule and our build log:

- BL31 registers LPUART1 (`IMX_LPUART_BASE` = `0x44380000`, 115200
  baud, `imx93_bl31_setup.c` line 73), the same UART as the SPL, U-Boot
  and Linux console. So TF-A's output shows up on the same serial port,
  between SPL's and U-Boot's.
- Our build is a release build (`DEBUG=0`), so only messages at
  `NOTICE` and above are printed: `ERROR`, `WARNING` and `NOTICE`, such
  as `NOTICE:  BL31: v2.14.1(release):…` and `NOTICE:  BL31: Built : …`
  (found in `bl31-imx93.bin`). `INFO` and `VERBOSE` messages are
  compiled out. The recipe has a `debug` `PACKAGECONFIG` that builds
  with `DEBUG=1`, which prints `INFO` too and adds assertions.
- The console is registered for the boot phase only
  (`console_set_scope(&console, CONSOLE_FLAG_BOOT)`, line 77). Once BL31
  has handed over to U-Boot, TF-A prints nothing more: not its messages
  during PSCI calls from Linux, and not even its crash report (register
  dump) if it takes an unexpected exception, because setting the scope
  also clears the "crash" flag.
- TF-A can only print after it has registered the console, in
  `bl31_early_platform_setup2`. If it hangs or crashes before that, the
  console just stops after SPL's last line.

## Decisions

D1. **SW1 stays at `0001` (serial downloader).** Every power-on or reset
then lands in the boot ROM's USB downloader, so a bad image can never
stop the board from accepting the next one, as long as the board can be
reset (G2). The eMMC is not needed for booting at all.

D2. **Images are booted from RAM, loaded with `uuu` over USB (P2)**
(resolves Q2). `uuu` sends `imx-boot` to the boot ROM (SDP), U-Boot then
starts fastboot, and `uuu` sends the kernel, device tree and root file
system (as a RAM disk) into RAM and boots them. Nothing is written to
the eMMC, so a new image takes seconds and does not wear out flash.

The RAM disk is built by the `meta-adtf` fragment
(`IMAGE_FSTYPES:append = " cpio.gz.u-boot"`, commit `652437a`; built in
experiment 000005), in `DEPLOY_DIR_IMAGE`:

```
core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs.cpio.gz.u-boot
```

It is 5.8 MB, a U-Boot "AArch64 Linux RAMDisk Image" with `/init` ->
`/sbin/init`.

`tools/frdm-imx93/boot_ram.sh` does this in two stages, each a `uuu`
process of its own, with a script it writes into a temporary directory
next to links to the files in `DEPLOY_DIR_IMAGE`; `--dry-run` prints the
scripts. It worked in experiment 000007 (attempt 3): Linux booted 1.5 s
after the second stage started, with a login prompt 15 s later. With
the files' real names (`rootfs.cpio.gz.u-boot` stands for the RAM disk
file above):

```
# Stage 1, boot ROM's serial downloader (1fc9:014e)
uuu_version 1.5.0
SDPS: boot -f imx-boot

# Stage 2, U-Boot's fastboot (1fc9:0152)
uuu_version 1.5.0
FB: ucmd setenv fastboot_buffer ${loadaddr}
FB: download -f Image
FB: ucmd setenv fastboot_buffer ${fdt_addr}
FB: download -f imx93-11x11-frdm.dtb
FB: ucmd setenv fastboot_buffer ${initrd_addr}
FB: download -f rootfs.cpio.gz.u-boot
FB: ucmd setenv bootargs console=ttyLP0,115200 earlycon rdinit=/sbin/init
FB: acmd booti ${loadaddr} ${initrd_addr} ${fdt_addr}
```

- Stage 1 sends the whole `imx-boot` (the `sd` boot container) to the
  boot ROM, and SPL then loads TF-A and U-Boot from the rest of it over
  the same USB connection ("Boot Stage: USB boot" on the console).
- Two `uuu` processes, because a running `uuu` in the container never
  noticed U-Boot's fastboot device appearing after the serial download
  (experiment 000007, attempt 2), probably because libusb learns about
  new devices from kernel events that do not reach the container. Each
  stage starts when a fresh `uuu -lsusb` shows the board in that stage.
  If the board is already in fastboot, stage 1 is skipped.
- `uuu` refuses file names without an extension, such as `imx-boot` and
  `Image`, and looks up files relative to its script, hence the links
  (`imx-boot.bin`, `Image.bin`, …).
- `uuu` does not exit at the end of either stage (experiments 000007
  and 000009, resolves Q7): apparently it waits to see its USB device
  disconnect, which it does not notice in the container. So each stage
  runs `uuu` in the background and stops it once the stage's device
  (`1fc9:014e`, then `1fc9:0152`) has been gone from
  `/sys/bus/usb/devices` for 2 s. Then, if `console_log.py` is logging
  (D8), `boot_ram.sh` waits for `Starting kernel` in the part of the log
  written during stage 2, and exits with 0. In experiment 000009, it
  took 11.9 s from the serial downloader and 7.3 s from fastboot.
- U-Boot expands `${loadaddr}`, `${fdt_addr}` and `${initrd_addr}` from
  its default environment: `0x80400000`, `0x83000000` and `0x83800000`
  (`strings` on our `u-boot.bin`, 2026-12-09). Our kernel needs 34.8 MiB
  in memory (`image_size` in the header of `Image`), so it ends at
  `0x826d0000`, below the device tree; the device tree (60 KB) ends far
  below the RAM disk.
- `earlycon` makes the kernel print on the console before its serial
  driver is up, as U-Boot's own default `console` setting does.
- `acmd` starts `booti` without waiting for an answer, because U-Boot
  leaves USB when the kernel starts. For the same reason, the script
  does not end with `FB: done`.

Alternative for later, if a persistent root file system is needed:
`uuu` writes the `.wic` image to the eMMC (`uuu -b emmc_all`), and
every boot still goes through the serial downloader with a script that
tells U-Boot to boot from the eMMC.

D3. **Cables:** P1 to a USB PD power supply (12 V–20 V), P2 to the
desktop (`uuu`), P16 to the desktop (console). Ethernet is not needed
for G1–G3. For the first tests, P1 gets 5 V from a USB port of the
desktop or of a hub instead, which is below the specified 12 V–20 V but
reportedly worked before (Q1). In experiment 000006, P2 and P16 are in
the left front USB ports of the desktop and P1 in the bottom right USB
port at its back, all with USB-C to USB-A cables.

D4. **The container gets USB and serial access through device cgroup
rules and bind mounts, not `--device`** *(proposed)*. `--device` only
passes device nodes that exist when the container starts, but the
board's USB device disappears and comes back with a different product ID
at every step (boot ROM, then U-Boot fastboot, then nothing while Linux
runs), and is gone while the board is off. So the container is recreated
once with these extra `docker run` options (the full command is in
step 3 of "One-time setup"):

```
--device-cgroup-rule='c 189:* rmw' \
--device-cgroup-rule='c 166:* rmw' \
-v /dev/bus/usb:/dev/bus/usb \
-v /dev:/host-dev:ro \
```

- Major 189 is raw USB devices (what libusb, and so `uuu`, opens);
  major 166 is `ttyACM*` (the CH342F with Linux's `cdc_acm` driver;
  `ttyUSB*` would be 188, see Q5). These numbers are fixed in the Linux
  kernel's list of devices (`Documentation/admin-guide/devices.txt`,
  quoted from an agent's memory). On 2026-12-04, the host kernel's
  `/proc/devices` (readable in the container) listed `189 usb_device`;
  166 and 188 were not listed, because no `ttyACM` or `ttyUSB` driver
  was loaded.
- `/dev/bus/usb` must be at its usual path for libusb. Device nodes
  that appear on the host later also appear in the bind mount.
- `/host-dev` makes the host's udev symlinks (D5) usable: a symlink
  `/dev/adtf/frdm-a55 -> ../ttyACM0` resolves correctly inside
  `/host-dev`, but not when only `/dev/adtf` is mounted.
- The cgroup rules allow every USB and `ttyACM` device in principle;
  file permissions (D5) keep the container to the board's devices,
  because the container user is not root and has no capabilities.
- Works for `uuu` (experiment 000006) and for the serial console
  through the read-only `/host-dev` mount (experiment 000007).
- The volume keeps `/home/ubuntu`, so recreating the container loses
  nothing but running processes.

D5. **A host udev rule gives the `plugdev` group access to the board's
USB device; the serial ports use the host's standard names and the
`dialout` group.** The file `/etc/udev/rules.d/70-adtf-frdm-imx93.rules`
on the host (written once with `sudo`, then
`sudo udevadm control --reload-rules` and `sudo udevadm trigger`):

```
# FRDM i.MX93 board, for the ADTF container (see
# doc/running-images-on-imx93-frdm-board.md in the ADTF repository).

# i.MX93 boot ROM in serial download mode.
SUBSYSTEM=="usb", ATTR{idVendor}=="1fc9", ATTR{idProduct}=="014e", \
  GROUP="plugdev", MODE="0660"
# Our U-Boot in fastboot mode.
SUBSYSTEM=="usb", ATTR{idVendor}=="1fc9", ATTR{idProduct}=="0152", \
  GROUP="plugdev", MODE="0660"
```

The serial ports need no rule of our own (experiment 000006): Linux
already makes them `root:dialout`, mode `0660`, the container's `ubuntu`
user is in `dialout` (20, the same number on the host), and the host's
standard udev rules create stable symlinks, which resolve correctly
inside the container's `/host-dev` (D4). The console of the Cortex-A55
is

```
/host-dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if00
```

and the Cortex-M33's is the same with `-if02`. The number in the middle
is this board's CH342F serial number; another board has another one.

The first version of this decision also had rules for the two serial
ports (group `plugdev` and symlinks `/dev/adtf/frdm-a55` and
`/dev/adtf/frdm-m33`). In experiment 000006 they had no effect, although
their conditions match the ports' attributes (`1a86:55d2`, interface `00`
and `02`, checked by an agent in `/sys`). The cause was not
investigated, because the standard names make them unnecessary; they can
be deleted from the host's file.

Where the numbers come from (checked by an agent on 2026-12-04):

- `1fc9:014e`, the i.MX93 boot ROM: `uuu`'s built-in table,
  `ConfigItem{"SDPS:", "MX93", "MX815", NXP_VID, 0x014E}` in
  `libuuu/config.cpp` of https://github.com/nxp-imx/mfgtools, with
  `NXP_VID = 0x1FC9`.
- `1fc9:0152`, our U-Boot's fastboot: `CONFIG_USB_GADGET_VENDOR_NUM=0x1fc9`
  and `CONFIG_USB_GADGET_PRODUCT_NUM=0x0152` in
  `configs/imx93_11x11_frdm_defconfig` of `uboot-imx` at the commit our
  build uses (`bb41975ae`, in BitBake's download directory;
  `UBOOT_CONFIG_BASENAME = "imx93_11x11_frdm"` from `bitbake-getvar`).
  `uuu` also knows this ID (`ConfigItem{"FB:", …, NXP_VID, 0x0152}`).
- Both IDs seen with `lsusb` and `uuu -lsusb` in experiment 000006:
  `1fc9:014e` while the board waits in the serial downloader; `1fc9:0152`
  not yet, because U-Boot has not run.
- `plugdev`: group 46 in the container (`id`) and on the host
  (`getent group plugdev`, experiment 000006).

D6. **Commands in the booted Linux run over the serial console**, driven
by a script in this repo (`pexpect` on top of `pyserial`, both
installed): it logs in and runs a command, and it recognises the output
of SPL, TF-A, U-Boot and Linux (boot phases) so that agents can tell
what state the board is in. SSH over Ethernet or over USB gadget
networking can come later; `core-image-minimal` has no SSH server (build
doc D14). For now, `tools/frdm-imx93/console_send.py` types single lines
(D8). Right after login, the shell sends a terminal size query
(`ESC[6n`) and reads the answer from the console, which swallows the
first characters typed next (experiment 000009); sending an empty line
first avoids that.

D7. **Agents use the board only when explicitly told to.** The human
project owner makes sure to tell only one agent at a time, so the board
scripts need no locking.

D8. **The console is logged from before power-on, for every boot.**
Because we will change TF-A and may break it, its output (phase 4) must
never be missed. A logger process opens the console port before the
board is powered on and writes everything it reads, with timestamps, to
one log file per boot attempt, which agents read afterwards; the D6
script reads from the same stream rather than opening the port a second
time. Implemented in `tools/frdm-imx93/console_log.py` (log files
`~/board-logs/console-<time>.log`, with `~/board-logs/latest.log`
pointing to the newest; it waits for a missing port and reopens a lost
one), and `tools/frdm-imx93/console_send.py`, which only writes a line
to the port. Both were tested with a pair of pseudo-terminals (`socat`),
not yet with the board. Whether this works depends on the CH342F staying
present while the board is off (Q5).

D9. **TF-A also prints after boot and on crashes.** Once we change TF-A,
our submodule branch registers the console with `CONSOLE_FLAG_BOOT |
CONSOLE_FLAG_RUNTIME | CONSOLE_FLAG_CRASH` instead of only
`CONSOLE_FLAG_BOOT`, so that messages and crash reports during PSCI
calls from Linux show up too, interleaved with Linux's output. For
debugging, we build with `DEBUG=1` (the `debug` `PACKAGECONFIG`, set in
`meta-adtf/recipes-bsp/imx-atf/imx-atf_%.bbappend`).

D10. **Root logs in on the console without a password** (resolves Q3).
The `meta-adtf` fragment adds the image features `empty-root-password`
and `allow-root-login` (commit `652437a`). Checked in experiment 000005:
the RAM disk's `/etc/passwd` has `root::0:0:…` and there is a getty on
`ttyLP0` at 115200. Without PAM in our distro, `empty-root-password` is
what allows the console login; `allow-root-login` only matters for an
SSH server, which the image does not have.

## One-time setup

Steps 1 to 3 were done by the human project owner in experiment 000006.

1. Physical: set SW1 to `0001`, connect P1, P2 and P16 (D3).
2. Host, with `sudo`: check the `plugdev` group number, write the udev
   rules file of D5, reload the rules, replug the board's USB cables,
   and do the checks listed in D5.
3. Host, without `sudo` if the user is in the `docker` group: recreate
   the container with the options of D4. **This stops everything running
   in the container, including agent sessions**, so do it when none is
   running. The volume, and with it `/home/ubuntu`, is kept:

   ```
   docker stop "$(whoami)-adtf3-sandbox"
   docker rm "$(whoami)-adtf3-sandbox"
   docker run -dit --init --name "$(whoami)-adtf3-sandbox" \
     --cap-drop ALL --security-opt no-new-privileges \
     --pids-limit 4096 --memory 24g \
     --read-only \
     -p 127.0.0.1::8100 \
     --mount type=volume,source="$(whoami)-adtf3-volume",target=/home/ubuntu,volume-subpath=home-ubuntu \
     --mount type=volume,source="$(whoami)-adtf3-volume",target=/tmp,volume-subpath=tmp \
     --mount type=volume,source="$(whoami)-adtf3-volume",target=/var/tmp,volume-subpath=var-tmp \
     --device-cgroup-rule='c 189:* rmw' \
     --device-cgroup-rule='c 166:* rmw' \
     -v /dev/bus/usb:/dev/bus/usb \
     -v /dev:/host-dev:ro \
     "$(whoami)-adtf3-image"
   ```

   This is the `docker run` command of `setup/adtf3-sandbox/README.md`,
   which has the new options since experiment 000006.
4. Build: done. The `meta-adtf` fragment builds the RAM disk (D2) and
   allows the root login (D10); experiment 000005.
5. Container: check that `uuu -lsusb` sees the board after a power-on
   (done, experiment 000006), and that `picocom -b 115200 <console>`
   can open the console, with `<console>` the Cortex-A55 path of D5.
   Then test the script of D2.

## Per-image workflow

0. After a TF-A change: `bitbake imx-boot` (rebuilds `bl31` and packs it
   into `imx-boot`); after other changes, `bitbake core-image-minimal`.
1. Start the console logger (D8) in the background:
   `tools/frdm-imx93/console_log.py`. Then bring the board into the
   serial downloader (D1): if Linux is running and responds,
   `tools/frdm-imx93/console_send.py reboot` (experiment 000009);
   otherwise the human project owner powers the board off and on (Q1).
2. `tools/frdm-imx93/boot_ram.sh` (D2). It returns once the kernel has
   started.
3. Watch `~/board-logs/latest.log` through all phases: SPL, TF-A,
   U-Boot, Linux, until the login prompt; then log in with
   `tools/frdm-imx93/console_send.py root` and run commands the same
   way (D6, D10).

Agents can do all of this, except a power cycle when Linux does not
respond (Q1).

## Open questions

Q1. **How to power-cycle the board from the container** (postponed). As
long as Linux responds, `reboot` on the console brings the board back
into the serial downloader (experiment 000009), so a power cycle is only
needed when it does not. For now, the human project owner power-cycles
the board by unplugging the P1 cable, or with `uhubctl` on the host when
P1 is powered from a USB hub port with per-port power switching (D3). P1
is specified for 12 V–20 V USB PD, which a USB hub cannot provide.
Options for later:

- a. *USB-controlled power outlet* for the PD power supply, e.g. a
  Gembird EnerGenie EG-PMS2, controlled with `sispmctl` over libusb
  (works through the D4/D5 setup). A real power cycle, no wiring on the
  board, certified mains hardware.
- b. *USB relay module* whose contacts are wired across P19
  (`SYS_nRST`), and optionally across K1, for a reset without cutting
  power. Needs the board schematic first (Q4) and some wiring; does not
  help if the PMIC itself is stuck.
- c. *Network smart plug* (Wi-Fi, HTTP API) for the PD power supply.
  Needs the container to reach it on the local network.
- d. If 5 V on P1 turns out to work reliably: `uhubctl` from inside the
  container. It talks to the hub over libusb, so it would need a D5
  rule for the hub's USB IDs and `uhubctl` in the adtf3 Dockerfile.
  First, find out whether the port P1 is plugged into can be switched:
  `sudo uhubctl` on the host lists four hubs with per-port power
  switching (`1-1`, `2-1`, `3-10`, `4-6`), but not the root hubs, and P1
  carries no USB data, so the list does not show which port it is in.
  Switching ports off one by one with
  `sudo uhubctl -l <hub> -p <port> -a off` and watching the board's
  power LED would tell. (P2 and P16 are on root hub port `3-1`, which
  `uhubctl` does not list.)

Q4. What is `SYS_nRST` (P19) wired to (PMIC reset input or the SoC's
`POR_B`), and which pin is ground? Only relevant for Q1 b.

Q5. Is the CH342F powered over P16, so that its two serial ports stay
present while the board has no power on P1? (It uses `cdc_acm`, so the
ports are `ttyACM*`, experiment 000006.) To check: unplug P1 and see
whether the `/dev/serial/by-id/usb-1a86_*` links stay. This matters for
D8: if the ports disappear with the board's power, the logger has to
reopen them at every power-on, and the first lines (SPL, maybe TF-A)
could be lost.

Q6. How do we debug a TF-A that hangs or crashes before it prints
anything (phase 4, before `bl31_early_platform_setup2`)? Options: the
SWD header P14 with a debug probe (e.g. NXP MCU-Link or SEGGER J-Link,
both USB devices that the container could reach through D4 and D5, with
OpenOCD or the vendor's tools), or writing characters directly to the
LPUART1 registers from early assembly code. Not needed until we hit
such a case.
