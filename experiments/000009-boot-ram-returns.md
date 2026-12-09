# Experiment 000009: boot_ram.sh returns after the boot; reboot into the serial downloader

Commits: abb3de8 (attempt 1), 93f4e81 (attempts 2 and 3)

Setup as in experiment 000007. At the start, the board was still running
Linux from experiment 000007 (root logged in, see experiment 000008).
The agent ran `tools/frdm-imx93/console_log.py` in the background
throughout (log `~/board-logs/console-20261209-144958.log`).

## `reboot` puts the board back into the serial downloader

`tools/frdm-imx93/console_send.py reboot` in the board's shell:

```
[14:50:07.827] Rebooting... [ 1798.583794] ci_hdrc ci_hdrc.1: remove, state 4
[14:50:07.928] [ 1798.617770] reboot: Restarting system
```

Afterwards, `uuu -lsusb` listed `MX93 SDPS: 0x1FC9 0x014E`: with SW1 at
`0001`, a reboot from Linux brings the board back into the serial
downloader, without anyone touching it. This worked twice more in this
experiment.

## Attempt 1 (abb3de8): stage 1's uuu does not exit either

`boot_ram.sh` ran stage 1. SPL, TF-A and U-Boot came up as in experiment
000007, within 2.5 s, and U-Boot entered fastboot:

```
[14:50:21.554] U-Boot SPL 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:50:22.255] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-dirty
[14:50:22.656] U-Boot 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:50:23.859] fastboot_set_alt: func: f_fastboot intf: 0 alt: 0
```

But stage 1's `uuu` (a script with only `SDPS: boot -f imx-boot.bin`) did
not exit, until the agent's `timeout 400` stopped `boot_ram.sh` (exit
code 124). So `uuu` hangs at the end of both stages: apparently it waits
to see its USB device disconnect, which it does not notice in the
container. Fixed in 93f4e81: both stages run `uuu` in the background and
stop it once the stage's device (`1fc9:014e`, then `1fc9:0152`) has been
gone from `/sys/bus/usb/devices` for 2 s.

## Attempt 2 (93f4e81): stage 2 from fastboot

The board was still in U-Boot's fastboot from attempt 1:

```
boot_ram.sh: board already in fastboot, skipping stage 1
boot_ram.sh: stage 2, fastboot
uuu (Universal Update Utility) for nxp imx chips -- libuuu_1.5.243-0-g230f1b1
Wait for Known USB Device Appear...
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

Exit code 0 after 7.3 s; Linux booted to the login prompt.

## Attempt 3 (93f4e81): both stages, after a reboot

The first try to reboot failed: the agent sent `root` and, 2 s later,
`reboot`, but the board received `boot` (`-sh: boot: not found`). Right
after login, the shell sends a terminal size query (`ESC[6n`, visible in
the log as `7[r[999;999H[6n`) and reads the answer from the console,
which swallowed the first two characters. Sending `reboot` again worked.
Then `boot_ram.sh`:

```
boot_ram.sh: stage 1, serial downloader
uuu (Universal Update Utility) for nxp imx chips -- libuuu_1.5.243-0-g230f1b1
Wait for Known USB Device Appear...
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

Exit code 0 after 11.9 s. Timeline from the console log:

```
[14:59:15.789] [   97.705123] reboot: Restarting system
[14:59:17.793] U-Boot SPL 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:59:17.893] Training FAILED
[14:59:18.595] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-dirty
[14:59:18.996] U-Boot 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:59:20.199] fastboot_set_alt: func: f_fastboot intf: 0 alt: 0
[14:59:23.605] Starting kernel ...
[14:59:38.145] imx93-11x11-lpddr4x-frdm login:
```

So from `reboot` to the login prompt took 22 s. The agent logged in,
sent an empty line first (for the terminal size query), and ran a
command:

```
root@imx93-11x11-lpddr4x-frdm:~# uptime; cat /proc/cmdline
 13:14:22 up 0 min,  load average: 0.22, 0.04, 0.01
console=ttyLP0,115200 earlycon rdinit=/sbin/init
```

The first DDR training failed again in every boot ("Training FAILED",
then a successful one), as in experiment 000007.
