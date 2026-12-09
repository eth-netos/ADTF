# Experiment 000010: TRDC logging in TF-A, cafe page in Linux

Commit: 3af79ad (submodules: imx-atf 31d691656, linux 8612ef362, both on
branch `adtf`)

## Build

Ran steps 4 and 8 of the "Build procedure" in
`doc/building/building_imx93_images.md`, with the log written to
`$BUILDDIR/build-core-image-minimal-000010.log`. It succeeded after
20min, with the two expected `license-exception` warnings:

```
NOTE: Tasks Summary: Attempted 4132 tasks of which 4022 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
```

The kernel was rebuilt from the `adtf` branch
(`Image--6.18.37+git0+8612ef3626-r0-…bin`), and its compile log has no
warnings (`CC drivers/misc/adtf_cafe.o`). `imx-boot` contains the new
TRDC format strings of TF-A.

## Boot

The board was running Linux from experiment 000009. The agent started
`tools/frdm-imx93/console_log.py` (log
`~/board-logs/console-20261209-155812.log`), sent `reboot` with
`console_send.py`, and ran `boot_ram.sh`: exit code 0 after 11.9 s.

TF-A's new lines, just before `TRDC init done`:

```
NOTICE:  TRDC: TRDC_A (AONMIX) at 0x44270000: 2 MBCs (on), 1 MRCs (on), 20 MBC and 2 MRC config entries
NOTICE:  TRDC: TRDC_W (WAKEUPMIX) at 0x42460000: 2 MBCs (on), 2 MRCs (on), 20 MBC and 3 MRC config entries
NOTICE:  TRDC: TRDC_N (NICMIX) at 0x49010000: 4 MBCs (on), 1 MRCs (on), 201 MBC and 11 MRC config entries
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC init done
NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-1-g31d691656-dirty
NOTICE:  BL31: Built : 15:34:26, Dec  9 2026
```

So the Cortex-A55 cores (DID3) have one valid DRAM region, all 2 GiB,
with read, write and execute for secure and non-secure, privileged and
user accesses (`0x7777`), and its GLBAC is not locked. This matches the
configuration: `plat/imx/imx93/trdc_config.h` has two tables for the
DRAM regions, selected by `#if defined(SPD_opteed) ||
defined(SPD_trusty)`. Our build has no OP-TEE (build doc D15) and so
uses the second one, with 11 entries: one region of all 2 GiB for each
domain. The first one would split the A55's DRAM into three regions,
with a secure-only one for OP-TEE at `BL32_BASE` (`0x96000000`).
(`-dirty` comes from `meta-freescale`'s patch, which the recipe applies
on top of the submodule; the build time is the commit time of 31d691656,
BitBake's `SOURCE_DATE_EPOCH`.)

Linux came up 14.6 s after `Starting kernel`. The kernel's message:

```
[    3.699835] adtf_cafe: 2 MiB at 0x0000000085c00000, first 8 u16 words are 0xcafe
```

After logging in as root:

```
root@imx93-11x11-lpddr4x-frdm:~# dmesg | grep adtf; ls -l /proc/adtf_cafe /usr/bin/cafe-read; cafe-read; cafe-read 64
[    3.699835] adtf_cafe: 2 MiB at 0x0000000085c00000, first 8 u16 words are 0xcafe
-r--r--r--    1 root     root             0 Mar  9 14:13 /proc/adtf_cafe
-rwxr-xr-x    1 root     root           482 Mar  9 12:34 /usr/bin/cafe-read
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
0000020
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
*
0000040
```

The cafe page is 2 MiB-aligned, as expected for an order-9 allocation.
