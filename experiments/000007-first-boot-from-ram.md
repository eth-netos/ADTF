# Experiment 000007: First boot of our image from RAM over USB

Commits: 43e3226 (attempt 1), f952d13 (attempt 2), b4a71c4 (attempt 3)

Setup as in experiment 000006: SW1 at `0001`, P1 on 5 V from a USB port
of the desktop, P2 and P16 to the desktop. The board was waiting in the
serial downloader (`uuu -lsusb`: `MX93 SDPS: 0x1FC9 0x014E`). Image from
experiment 000005.

The agent started `tools/frdm-imx93/console_log.py` in the background
(log `~/board-logs/console-20261209-141302.log`) and then ran
`tools/frdm-imx93/boot_ram.sh`. The logger opened the console through the
container's read-only `/host-dev` mount without problems and kept it
open through all three attempts.

## Attempt 1 (43e3226): uuu refuses the file names

`uuu` stopped at once, before sending anything:

```
Error: can't find ext name in path: >/tmp//home/ubuntu/yocto-builds/imx93-frdm/build/tmp/deploy/images/imx93-11x11-lpddr4x-frdm/imx-boot
```

`uuu` puts the script's directory in front of the file names, and
refuses names without an extension. Fixed in f952d13: the script goes
into a temporary directory next to links with extensions.

## Attempt 2 (f952d13): SPL, TF-A and U-Boot boot, uuu stalls

The serial download worked: the console shows SPL, TF-A and U-Boot, all
loaded over USB. Shortened:

```
[14:14:06.514] U-Boot SPL 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:14:06.515] PMIC: PCA9451A
[14:14:06.515] DDR: 3733MTS
[14:14:06.615] Training FAILED
[14:14:06.615] DDR: 3733MTS
[14:14:06.715] found DRAM 1CS_2GB DRAM matched
[14:14:06.715] M33 prepare ok
[14:14:06.715] Trying to boot from BOOTROM
[14:14:06.715] Boot Stage: USB boot
[14:14:06.715] Download 1300480, Total size 1301504
[14:14:07.316] NOTICE:  TRDC init done
[14:14:07.316] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-dirty
[14:14:07.316] NOTICE:  BL31: Built : 06:32:40, Sep  1 2026
[14:14:07.717] U-Boot 2026.04-lf_v2026.04+gbb41975aeb4+p0 (Sep 03 2026 - 07:13:46 +0000)
[14:14:07.717] Reset Status: POR
[14:14:07.918] CPU:   NXP i.MX93(52) Rev1.1 A55 at 1700 MHz
[14:14:07.918] Model: NXP i.MX93 11X11 FRDM board
[14:14:07.918] DRAM:  2 GiB
[14:14:07.918] optee optee: OP-TEE api uid mismatch
[14:14:08.519] tcpc_pd_receive_message: Polling ALERT register, TCPC_ALERT_RX_STATUS bit failed, ret = -62
[14:14:08.619] Detect USB boot. Will enter fastboot mode!
[14:14:08.920] Run bootcmd_mfg: run mfgtool_args; if iminfo ${initrd_addr}; ...
[14:14:08.920] ## Checking Image at 83800000 ...
[14:14:08.920] Unknown image format!
[14:14:08.920] Run fastboot ...
[14:14:09.421] fastboot_set_alt: func: f_fastboot intf: 0 alt: 0
```

A new `uuu -lsusb` then listed the board as `FB: 0x1FC9 0x0152`, but the
running `uuu` kept printing only `Wait for Known USB Device Appear...`
and never sent the kernel. The agent stopped it after about 5 minutes.
Probably libusb in the container never learns about USB devices that
appear after it started. Fixed in b4a71c4: one `uuu` process per stage,
each started when `uuu -lsusb` shows the board in that stage, and stage
1 skipped when the board is already in fastboot.

## Attempt 3 (b4a71c4): Linux boots, uuu does not exit

With the board still in U-Boot's fastboot, `boot_ram.sh` skipped stage 1
and ran stage 2. U-Boot received the kernel (35682816 bytes), the device
tree (61248 bytes) and the RAM disk (6067248 bytes), and booted Linux
1.5 s after `uuu` started; the login prompt came 15 s later:

```
[14:20:07.208] Starting download of 35682816 bytes
[14:20:08.410] downloading of 35682816 bytes finished
...
[14:20:08.611] ## Loading init Ramdisk from Legacy Image at 83800000 ...
[14:20:08.611]    Verifying Checksum ... OK
[14:20:08.611] ## Flattened Device Tree blob at 83000000
[14:20:08.711] Starting kernel ...
[14:20:08.711] [    0.000000] Linux version 6.18.37-2.1.0-g6e694eda40aa (oe-user@oe-host) (aarch64-poky-linux-gcc (GCC) 15.3.0, GNU ld (GNU Binutils) 2.46.1) #1 SMP PREEMPT Tue Sep  8 10:24:39 UTC 2026
[14:20:08.711] [    0.000000] earlycon: lpuart32 at MMIO32 0x0000000044380000 (options '')
[14:20:09.013] [    0.000000] psci: PSCIv1.1 detected in firmware.
[14:20:09.013] [    0.000000] Kernel command line: console=ttyLP0,115200 earlycon rdinit=/sbin/init
[14:20:09.315] [    0.075876] CPU1: Booted secondary processor 0x0000000100 [0x412fd050]
[14:20:09.315] [    0.076015] smp: Brought up 1 node, 2 CPUs
[14:20:23.251] Poky (Yocto Project Reference Distro) 6.0.2 imx93-11x11-lpddr4x-frdm /dev/ttyLP0
[14:20:23.251] imx93-11x11-lpddr4x-frdm login:
```

`uuu` itself printed nothing after `Wait for Known USB Device Appear...`
(it shows no progress when its output is not a terminal) and did not
exit after `booti`; `timeout 240` stopped `boot_ram.sh` with exit code
124.

The kernel log has 9 lines with "error" or "fail", all about hardware or
software the image does not use: OP-TEE (removed, build doc D15), the
display links of `imx93-ldb`, an `adp5585` I/O expander at I2C `2-0034`
that does not answer (`error -EIO: Failed to read device ID`), and the
Wi-Fi regulatory database (`regulatory.db`).

Then the agent logged in with `tools/frdm-imx93/console_send.py root`
and ran commands the same way:

```
root@imx93-11x11-lpddr4x-frdm:~# uname -a; cat /proc/cpuinfo | grep -c processor; free -m; uptime
Linux imx93-11x11-lpddr4x-frdm 6.18.37-2.1.0-g6e694eda40aa #1 SMP PREEMPT Tue Sep  8 10:24:39 UTC 2026 aarch64 GNU/Linux
2
              total        used        free      shared  buff/cache   available
Mem:        2018828       57600     1937056       16216       24172     1907244
Swap:             0           0           0
 12:39:27 up 4 min,  load average: 0.02, 0.10, 0.05
```

The board ran Linux on 5 V from the desktop's USB port without resets
during these minutes. SPL's first DDR training failed and the second one
succeeded ("Training FAILED", then "found DRAM 1CS_2GB DRAM matched");
whether that is normal or caused by the low supply voltage is not known.
