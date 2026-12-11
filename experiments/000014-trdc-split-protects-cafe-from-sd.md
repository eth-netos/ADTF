# Experiment 000014: TRDC split, SD card works, buggy SD cannot write the cafe page

Commit: 0e675dd (submodules: imx-atf bf07c750f, linux 1cd45b3b1)

Same image as experiment 000013, except that TF-A is built with
`ADTF_TRDC_DRAM_SPLIT = "1"`: the DMA masters (DID5, 6, 7, 10, 11) may
only access the shared region `0xc0000000-0xffffffff`.

## Build

Steps 4 and 8, log `$BUILDDIR/build-core-image-minimal-000014.log`:
succeeded after 1.5min (only TF-A, `imx-boot` and the image were
rebuilt), with the two expected `license-exception` warnings.

## Boot

The board was running the image of experiment 000013. The agent started
`console_log.py` (log `~/board-logs/console-20261211-164408.log`), sent
`reboot` and ran `boot_ram.sh`: exit code 0 after 11.9 s. TF-A:

```
NOTICE:  TRDC: TRDC_N (NICMIX) at 0x49010000: 4 MBCs (on), 1 MRCs (on), 201 MBC and 14 MRC config entries
NOTICE:  TRDC: DRAM regions: ADTF split (Linux, TF-A, shared)
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 0: 0x80000000-0x95ffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 1: 0x96000000-0x97ffffff, secure only, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 2: 0x98000000-0xbfffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 3: 0xc0000000-0xffffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID5 region 0: 0xc0000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID6 region 0: 0xc0000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID7 region 0: 0xc0000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID10 region 0: 0xc0000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID11 region 0: 0xc0000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC init done
```

U-Boot's fastboot download over USB (USB1, DID11) worked, because U-Boot
relocates itself, with its buffers, to the top of the DRAM, which is in
the shared region. Linux booted to the login prompt (15 s after
`Starting kernel`) with no new errors; the cafe page is in the Linux-only
region:

```
[    3.785644] adtf_cafe: 2 MiB at 0x0000000088200000, first 8 u16 words are 0xcafe
```

## SD card with adtf_buggy off

```
===read===
7e30c0dd7386bdd0858e9da16cc95b33  -
real	0m 1.63s
===write===
write: random data read back correctly
write: original data restored
2fdd6851b32ae931637d4845c037b550  /tmp/adtf-sd-test/orig
dd47a6814f0d39ec25f81068d9c89ff2  /tmp/adtf-sd-test/pattern
real	0m 0.62s
===read2===
7e30c0dd7386bdd0858e9da16cc95b33  -
```

The checksum of the card's first 64 MiB is the same as in experiment
000013, and so is that of the 1 MiB test area before writing, so the
write test of experiment 000013 left it unchanged. The eMMC (uSDHC1,
DID5) could be read as well: 16 MiB, checksum
`71d63143af875ec28a3e68b6372f9e46`, no errors.

## SD card with adtf_buggy on

`adtf-sd-test buggy` (shortened; each `ADMA error` is followed by an
SDHCI register dump in the log):

```
cafe page before:
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
[  109.352548] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000eb7b1000
[  109.364848] mmc1: ADMA error: 0x02000000
[  109.463212] mmc1: sdhci: ADMA Err:  0x00000000 | ADMA Ptr: 0xe021e208
[  109.531009] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000eb7b2000
[  109.543030] mmc1: ADMA error: 0x02000000
...
[  110.016147] mmc1: tried to HW reset card, got error -5
...
[  110.390243] I/O error, dev mmcblk1, sector 16384 op 0x0:(READ) flags 0x80700 phys_seg 1 prio class 2
...
[  113.642919] Buffer I/O error on dev mmcblk1, logical block 2048, async page read
buggy: read failed
cafe page after:
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
*
0000040
sector 16384, read normally:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
```

All 10 reads that the driver sent to the cafe page (the first try and
the MMC core's retries, with smaller sizes down to single sectors) ended
in an ADMA error (interrupt status bit 25, `0x02000000`), 23 ADMA errors
in all, and the read failed with I/O errors. The cafe page is unchanged.
There was no kernel panic, oops or SError, and the shell stayed usable.
With `adtf_buggy` off again, the same sector was read correctly.

The next full read (`adtf-sd-test read`) first had two timeouts
("Timeout waiting for hardware interrupt", "timeout waiting for data
transfer completion", `ADMA Err: 0x00000003`), then finished with the
right checksum:

```
7e30c0dd7386bdd0858e9da16cc95b33  -
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
 15:01:48 up 2 min,  load average: 0.45, 0.21, 0.08
```
