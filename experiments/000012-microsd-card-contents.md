# Experiment 000012: Contents of the microSD card in the board

Commit: 4545a99

No build and no reboot: the board was still running the image of
experiment 000010 (kernel `6.18.37-2.1.0-g8612ef3626bc`, up 1 day 23 h).
The agent started `tools/frdm-imx93/console_log.py` (log
`~/board-logs/console-20261211-152844.log`) and typed shell commands
with `console_send.py`.

## The card

The SD slot is uSDHC2, `mmc1` (`mmc0` is the eMMC, `mmc2` the Wi-Fi
module). The kernel log shows the card detected at boot and again at
67974 s, so it was reinserted while the board ran.

```
/sys/class/mmc_host/mmc1/mmc1:0001 type=SD name=SD16G size_dev=mmcblk1
/dev/mmcblk1p2: LABEL="root" UUID="583cdbe1-5395-4c00-ac29-cc93b1eecd77" TYPE="ext4"
/dev/mmcblk1p1: LABEL="boot" UUID="C98F-D40D" TYPE="vfat"

Disk /dev/mmcblk1: 14 GB, 15524167680 bytes, 30320640 sectors
Device       Boot StartCHS    EndCHS        StartLBA     EndLBA    Sectors  Size Id Type
/dev/mmcblk1p1 *  128,0,1     1023,3,32        16384     540671     524288  256M  c Win95 FAT32 (LBA)
/dev/mmcblk1p2    1023,3,32   1023,3,32       540672    5005599    4464928 2180M 83 Linux
```

This is the layout of an i.MX Yocto `.wic` image (the boot partition at
8 MiB, as in our own build's `imx-imx-boot-bootpart.wks`). The eMMC has
the same layout (`boot` vfat and `root` ext4), with other UUIDs.

Boot loader, from the raw card at 32 KiB
(`dd if=/dev/mmcblk1 bs=1024 skip=32 count=2048 | strings`):

```
U-Boot SPL 2025.04-g4ddbad60eff3 (Nov 19 2025 - 07:56:58 +0000)
v2.12.0(release):lf-6.12.49-2.2.0-dirty
U-Boot 2025.04-g4ddbad60eff3 (Nov 19 2025 - 07:56:58 +0000)
```

So NXP's `lf-6.12.49-2.2.0` release: U-Boot 2025.04 and TF-A 2.12.

## Boot partition

Mounted with `mount -t vfat -o ro`:

```
drwxr-xr-x    3 root     root         16384 Jan  1  1970 .
drwxr-xr-x    3 root     root          4096 Jun 18  2026 .Spotlight-V100
-rwxr-xr-x    1 root     root          4096 Jun 18  2026 ._poc-module.ko
-rwxr-xr-x    1 root     root      34238976 Apr  5  2011 Image
-rwxr-xr-x    1 root     root         49621 Apr  5  2011 imx93-11x11-frdm-8mic-reve.dtb
...  (7 more imx93-11x11-frdm-*.dtb)
-rwxr-xr-x    1 root     root         61019 Apr  5  2011 imx93-11x11-frdm.dtb
-rwxr-xr-x    1 root     root         54368 Jun 18  2026 poc-module.ko
-rwxr-xr-x    1 root     root        647536 Apr  5  2011 tee.bin
```

`tee.bin` is OP-TEE. `poc-module.ko`, `._poc-module.ko` and
`.Spotlight-V100` were added later from a Mac (the `._` file and the
Spotlight index are macOS metadata). From `strings` on the module:

```
license=GPL
description=Proof of concept kernel module that modifies OP-TEE memory
author=Joshua Stalder
name=poc_module
vermagic=6.12.49-gdf24f9428e38 SMP preempt mod_unload modversions aarch64
6loading op-tee poc module
6finished loading op-tee poc module
6unloading op-tee poc module
/home/joshua/Project/thesis/test-module/poc-module.c
```

It was built for the card's kernel (`6.12.49-gdf24f9428e38`), not for
ours.

## Root partition

Mounted with `mount -t ext4 -o ro,noload`:

```
ID=fsl-imx-wayland
NAME="NXP i.MX Release Distro"
VERSION="6.12-walnascar (walnascar)"
PRETTY_NAME="NXP i.MX Release Distro 6.12-walnascar (walnascar)"
```

`/etc/timestamp` is `20180309123456`. Top-level directories: `bin boot
dev etc home lib lost+found media mnt opt proc root run sbin srv sys tmp
unit_tests usr var`. Kernel modules for `6.12.49-lts-next-gdf24f9428e38`.
`/home/weston` has only `.bashrc` and `.profile`. 1.2 GiB of 2.0 GiB
used; the boot partition has 34.8 MiB of 255.7 MiB used.

Files newer than `/etc/os-release` (outside `/var`), i.e. changed since
the image was written: `/root/.bash_history` (553 bytes, dated
2026-10-08), `/root/.local/state/lesshst`,
`/root/.local/state/wireplumber/stream-properties`, `/etc/machine-id`,
`/etc/ld.so.cache`, the SSH host key `/etc/ssh/ssh_host_ecdsa_key*` and
`/etc/.pwd.lock`. So the card was booted and used as root at least once.
The agent did not read the shell history.

## Was the card changed?

Both partitions were mounted read-only and unmounted again at the end.
Mounting the ext4 partition logged

```
[171043.294724] EXT4-fs (mmcblk1p2): orphan cleanup on readonly fs
[171043.301268] EXT4-fs (mmcblk1p2): mounted filesystem 583cdbe1-5395-4c00-ac29-cc93b1eecd77 ro without journal. Quota mode: none.
```

For this cleanup, ext4 temporarily lifts the read-only flag
(`fs/ext4/orphan.c`, `ext4_orphan_cleanup()`). It found nothing to do:
neither "orphan inodes deleted" nor "truncates cleaned up" was logged,
so no file was changed. Whether it rewrote superblock fields is not
known. `blockdev --setro /dev/mmcblk1` before mounting would rule out
any write.
