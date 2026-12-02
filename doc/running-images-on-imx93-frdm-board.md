# Running images on the FRDM i.MX93 board

Living planning document on how to load images built in the adtf3
container (see `doc/building/building_imx93_images.md`) onto the NXP FRDM
i.MX93 board, boot them, reset or power-cycle the board, and use its
console, all from inside the container.

Decisions (D…) and open questions (Q…) keep their numbers, as in the
build document. Decisions marked *(proposed)* were written by an agent
and still need the human project owner's confirmation.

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

### Debug UART

P16 gives two serial ports through the CH342F: the first is the
Cortex-A55 console (LPUART1, which Linux calls `ttyLP0`, matching
`SERIAL_CONSOLES = "115200;ttyLP0"` of our build), the second is the
Cortex-M33 console. Settings: 115200 baud, 8N1. U-Boot's documentation
for this board says the console shows up as `/dev/ttyACM0` on a Linux
host.

### Our build (checked by an agent on 2026-12-02)

- `DEPLOY_DIR_IMAGE` has everything a RAM boot needs: `imx-boot` (the
  boot container with SPL, TF-A, U-Boot and the ELE and DDR firmware),
  the kernel `Image`, and `imx93-11x11-frdm.dtb`. It has no root file
  system as a RAM disk yet (`IMAGE_FSTYPES = "wic.bmap wic.gz"`).
- The built U-Boot (`u-boot.bin`) has fastboot and NXP's manufacturing
  mode: when it is started over USB, it runs `bootcmd_mfg`, which starts
  fastboot over USB unless a RAM disk is already loaded. That is what
  `uuu` talks to after loading the boot container.
- `IMAGE_FEATURES` is empty, so the image may have no way to log in as
  root on the console (Q3).

### The container today

- No USB or serial devices: no `/dev/bus/usb`, no `/dev/ttyACM*`. The
  container is started with `--cap-drop ALL` and without any `--device`
  options (`setup/adtf3-sandbox/README.md`), so it cannot create device
  nodes either.
- Installed already (adtf3 Dockerfile): `uuu` 1.5.243 (NXP's Universal
  Update Utility, uses libusb), `picocom`, `minicom`, `socat`,
  `python3-serial` and `pexpect`. The `ubuntu` user is in the groups
  `dialout` (20) and `plugdev` (46).

## Boot phases

How the board boots with SW1 at `0001` (D1) and `uuu` (D2). "Console"
means the first CH342F port (LPUART1, `ttyLP0`). Facts about our build
were checked by an agent on 2026-12-02 in `DEPLOY_DIR_IMAGE` and in the
`imx-atf` submodule; how SPL loads the rest over USB is from the strings
in our SPL, and still to be seen on the board (Q2).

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
   `ttyLP0` (Q3).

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

D1. **SW1 stays at `0001` (serial downloader)** *(proposed; the human
    project owner's suggestion)*. Every power-on or reset then lands in
    the boot ROM's USB downloader, so a bad image can never stop the
    board from accepting the next one, as long as the board can be reset
    (G2). The eMMC is not needed for booting at all.

D2. **Images are booted from RAM, loaded with `uuu` over USB (P2)**
    *(proposed)*. `uuu` sends `imx-boot` to the boot ROM (SDP), U-Boot
    then starts fastboot, and `uuu` sends the kernel, device tree and
    root file system (as a RAM disk) into RAM and boots them. Nothing is
    written to the eMMC, so a new image takes seconds and does not wear
    out flash. Sketch of the `uuu` script, to be tested (Q2):

    ```
    uuu_version 1.5.0
    SDPS: boot -f imx-boot
    FB: ucmd setenv fastboot_buffer ${loadaddr}
    FB: download -f Image
    FB: ucmd setenv fastboot_buffer ${fdt_addr}
    FB: download -f imx93-11x11-frdm.dtb
    FB: ucmd setenv fastboot_buffer ${initrd_addr}
    FB: download -f rootfs.cpio.gz.u-boot
    FB: ucmd setenv bootargs console=ttyLP0,115200 rdinit=/sbin/init
    FB: acmd booti ${loadaddr} ${initrd_addr} ${fdt_addr}
    ```

    This needs `cpio.gz.u-boot` in `IMAGE_FSTYPES` (a change to the
    `meta-adtf` fragment). `rootfs.cpio.gz.u-boot` stands for
    `core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs.cpio.gz.u-boot`.

    Alternative for later, if a persistent root file system is needed:
    `uuu` writes the `.wic` image to the eMMC
    (`uuu -b emmc_all`), and every boot still goes through the serial
    downloader with a script that tells U-Boot to boot from the eMMC.

D3. **Cables** *(proposed)*: P1 to a USB PD power supply (12 V–20 V), P2
    to the desktop (`uuu`), P16 to the desktop (console). Ethernet is not
    needed for G1–G3.

D4. **The container gets USB and serial access through device cgroup
    rules and bind mounts, not `--device`** *(proposed)*. `--device` only
    passes device nodes that exist when the container starts, but the
    board's USB device disappears and comes back with a different
    product ID at every step (boot ROM, then U-Boot fastboot, then
    nothing while Linux runs), and is gone while the board is off. So
    the container is recreated once with these extra `docker run`
    options:

    ```
    --device-cgroup-rule='c 189:* rmw' \
    --device-cgroup-rule='c 166:* rmw' \
    -v /dev/bus/usb:/dev/bus/usb \
    -v /dev:/host-dev:ro \
    ```

    - Major 189 is raw USB devices (what libusb, and so `uuu`, opens);
      major 166 is `ttyACM*` (the CH342F with Linux's `cdc_acm` driver;
      `ttyUSB*` would be 188, see Q5).
    - `/dev/bus/usb` must be at its usual path for libusb. Device nodes
      that appear on the host later also appear in the bind mount.
    - `/host-dev` makes the host's udev symlinks (D5) usable: a symlink
      `/dev/adtf/frdm-a55 -> ../ttyACM0` resolves correctly inside
      `/host-dev`, but not when only `/dev/adtf` is mounted.
    - The cgroup rules allow every USB and `ttyACM` device in principle;
      file permissions (D5) keep the container to the board's devices,
      because the container user is not root and has no capabilities.
    - To be checked when setting this up: that a char device on a
      read-only bind mount can still be opened for writing (it should:
      read-only mounts block writes to files, not to devices).
    - The volume keeps `/home/ubuntu`, so recreating the container
      (`docker rm`, then `docker run` with the old and the new options)
      loses nothing but running processes.

D5. **Host udev rules give the `plugdev` group access** *(proposed)*.
    One file, e.g. `/etc/udev/rules.d/70-adtf-frdm-imx93.rules`, written
    once with `sudo`:

    - the i.MX93 boot ROM's serial downloader and U-Boot's fastboot
      device (NXP vendor ID `1fc9`; the exact product IDs are read with
      `lsusb` during setup),
    - the CH342F (WCH vendor ID `1a86`), plus symlinks
      `/dev/adtf/frdm-a55` and `/dev/adtf/frdm-m33` for its two ports,
    - the power switch of Q1, if it is a USB device.

    Each rule sets `GROUP="plugdev", MODE="0660"`. This works only if the
    host's `plugdev` group has the same number (46) as the container's;
    otherwise the rules use the host group whose number matches a group
    of the container's `ubuntu` user.

D6. **Commands in the booted Linux run over the serial console**
    *(proposed)*, driven by a script in this repo (`pexpect` on top of
    `pyserial`, both installed): it logs in and runs a command, and it
    recognises the output of SPL, TF-A, U-Boot and Linux (boot phases) so
    that agents can tell what state the board is in. SSH over Ethernet or
    over USB gadget networking can come later; `core-image-minimal` has no
    SSH server (build doc D14).

D7. **One agent at a time uses the board** *(proposed)*. The board
    scripts take an exclusive `flock` on a lock file in the shared home
    volume, and say who holds it when it is busy.

D8. **The console is logged from before power-on, for every boot**
    *(proposed)*. Because we will change TF-A and may break it, its output
    (phase 4) must never be missed. A logger process opens the console
    port before the board is powered on and writes everything it reads,
    with timestamps, to one log file per boot attempt, which agents read
    afterwards; the D6 script reads from the same stream rather than
    opening the port a second time. Whether this works depends on the
    CH342F staying present while the board is off (Q5).

D9. **TF-A also prints after boot and on crashes** *(proposed)*. Once we
    change TF-A, our submodule branch registers the console with
    `CONSOLE_FLAG_BOOT | CONSOLE_FLAG_RUNTIME | CONSOLE_FLAG_CRASH` instead
    of only `CONSOLE_FLAG_BOOT`, so that messages and crash reports during
    PSCI calls from Linux show up too, interleaved with Linux's output. For
    debugging, we build with `DEBUG=1` (the `debug` `PACKAGECONFIG`, set in
    `meta-adtf/recipes-bsp/imx-atf/imx-atf_%.bbappend`).

## One-time setup (planned, not done yet)

1. Physical: set SW1 to `0001`, connect P1, P2 and P16 (D3). Set up the
   power switch (Q1).
2. Host, with `sudo`: write the udev rules (D5), then
   `sudo udevadm control --reload` and replug the board.
3. Host, without `sudo` if the user is in the `docker` group: recreate
   the container with the options of D4, and document them in
   `setup/adtf3-sandbox/README.md`. Add the power switch's tool to the
   adtf3 Dockerfile if it needs one (e.g. `sispmctl`).
4. Build: add `cpio.gz.u-boot` to `IMAGE_FSTYPES` and a way to log in
   (Q3) in the `meta-adtf` fragment, and rebuild.
5. Container: check that `uuu -lsusb` sees the board after a power-on,
   that `picocom -b 115200 /host-dev/adtf/frdm-a55` shows the console,
   and that the power switch works. Then test the script of D2.

## Per-image workflow (planned)

0. After a TF-A change: `bitbake imx-boot` (rebuilds `bl31` and packs it
   into `imx-boot`); after other changes, `bitbake core-image-minimal`.
1. Start the console logger (D8), then power the board off and on (Q1).
   It enters the serial downloader (D1).
2. `uuu` with the script of D2, using files from `DEPLOY_DIR_IMAGE`.
3. Watch the console log through all phases: SPL, TF-A, U-Boot, Linux,
   until the login prompt (D6); then log in and run commands.

These steps go into a script so that agents can run them.

## Open questions

Q1. **How to power-cycle the board.** P1 is the only power input and
    needs 12 V–20 V USB PD, so per-port power switching on a USB hub
    (`uhubctl`) cannot do it. Options:

    a. *USB-controlled power outlet* for the PD power supply, e.g. a
       Gembird EnerGenie EG-PMS2, controlled with `sispmctl` over libusb
       (works through the D4/D5 setup). A real power cycle, no wiring on
       the board, certified mains hardware. Recommended.
    b. *USB relay module* whose contacts are wired across P19
       (`SYS_nRST`), and optionally across K1, for a reset without
       cutting power. Needs the board schematic first (Q4) and some
       wiring; does not help if the PMIC itself is stuck.
    c. *Network smart plug* (Wi-Fi, HTTP API) for the PD power supply.
       Needs the container to reach it on the local network.

    Which hardware is acceptable is the human project owner's decision.

Q2. Does the `uuu` script of D2 work as written: which product IDs the
    boot ROM and U-Boot show, whether the `sd` boot container
    (`imx-boot-…-sd.bin-flash_singleboot`) is accepted over SDP, and
    whether U-Boot's `${loadaddr}`, `${fdt_addr}` and `${initrd_addr}`
    are far enough apart for our kernel and RAM disk?

Q3. How do we log in on the console? With an empty `IMAGE_FEATURES`,
    root probably has no password and is locked. Options: the image
    features `empty-root-password` and `allow-root-login` (fine for a
    board on a desk without network), or a fixed password set in the
    fragment.

Q4. What is `SYS_nRST` (P19) wired to (PMIC reset input or the SoC's
    `POR_B`), and which pin is ground? Only relevant for Q1 b.

Q5. Is the CH342F handled by `cdc_acm` (`ttyACM*`, major 166) or by
    WCH's `ch341`-style driver (`ttyUSB*`, major 188) on the desktop's
    kernel, and is it powered over P16, so that its two serial ports stay
    present while the board is off? Checked during setup with `lsusb`
    and `ls -l /dev/ttyACM* /dev/ttyUSB*` on the host. This matters for
    D8: if the ports disappear with the board's power, the logger has to
    reopen them at every power-on, and the first lines (SPL, maybe TF-A)
    could be lost.

Q6. How do we debug a TF-A that hangs or crashes before it prints
    anything (phase 4, before `bl31_early_platform_setup2`)? Options:
    the SWD header P14 with a debug probe (e.g. NXP MCU-Link or SEGGER
    J-Link, both USB devices that the container could reach through D4
    and D5, with OpenOCD or the vendor's tools), or writing characters
    directly to the LPUART1 registers from early assembly code. Not
    needed until we hit such a case.
