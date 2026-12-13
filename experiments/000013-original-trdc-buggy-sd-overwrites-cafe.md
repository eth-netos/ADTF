# Experiment 000013: Original TRDC table, buggy SD driver overwrites the cafe page

Commit: 132a930 (submodules: imx-atf bf07c750f, linux 1cd45b3b1)

The image has the new Linux (restricted DMA pool for all DMA masters,
`adtf_buggy` switch in `sdhci-esdhc-imx`, `adtf-sd-test`) and TF-A built
with `ADTF_TRDC_DRAM_SPLIT = "0"`, i.e. NXP's original TRDC table.

## Build

Steps 4 and 8 of the build procedure, log
`$BUILDDIR/build-core-image-minimal-000013.log`: succeeded after 20min
with the two expected `license-exception` warnings; the kernel compile
log has no warnings, and `.config` has `CONFIG_DMA_RESTRICTED_POOL=y`.

## Boot

The board was running the image of experiment 000010. The agent started
`console_log.py` (log `~/board-logs/console-20261211-163953.log`), sent
`reboot` and ran `boot_ram.sh`: exit code 0 after 11.8 s; login prompt
15 s after `Starting kernel`. TF-A:

```
NOTICE:  TRDC: DRAM regions: NXP original
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID5 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID6 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID7 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID10 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID11 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC init done
NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-2-gbf07c750f-dirty
```

Linux (shortened):

```
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000d0000000, size 256 MiB
[    0.000000] OF: reserved mem: 0x0000000096000000..0x0000000097ffffff (32768 KiB) nomap non-reusable adtf-atf@96000000
[    0.000000] software IO TLB: Reserved memory: created restricted DMA pool at 0x00000000e0000000, size 512 MiB
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000c0000000, size 256 MiB
[    1.653121] sdhci-esdhc-imx 42850000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    1.866739] fsl-edma 44000000.dma-controller: assigned reserved memory node adtf-dma-pool@e0000000
[    1.878096] fsl-edma 42000000.dma-controller: assigned reserved memory node adtf-dma-pool@e0000000
[    1.957655] fec 42890000.ethernet: assigned reserved memory node adtf-dma-pool@e0000000
[    1.983876] imx-dwmac 428a0000.ethernet: assigned reserved memory node adtf-dma-pool@e0000000
[    2.087146] imx_usb 4c100000.usb: assigned reserved memory node adtf-dma-pool@e0000000
[    2.114958] imx_usb 4c200000.usb: assigned reserved memory node adtf-dma-pool@e0000000
[    2.734250] sdhci-esdhc-imx 42860000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    2.735082] sdhci-esdhc-imx 428b0000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    2.996853] mmc1: new UHS-I speed SDR104 SDHC card at address 0001
[    3.826693] adtf_cafe: 2 MiB at 0x0000000088a00000, first 8 u16 words are 0xcafe
```

(The `ci_hdrc` children of both USB controllers and a second probe of
both Ethernets also logged "assigned reserved memory node".)

## SD card tests

After logging in as root (kernel `6.18.37-2.1.0-g1cd45b3b13ed`), the
agent checked that the SD driver's `adtf_buggy` switch was off:
`/sys/module/sdhci_esdhc_imx/parameters/adtf_buggy` read `N`, which is
how sysfs shows a bool module parameter that is false (`Y` is true).
That is its default; only `adtf-sd-test buggy` turns it on, for a single
read. So the `read` and `write` tests below ran with the normal driver:

```
===read===
7e30c0dd7386bdd0858e9da16cc95b33  -
real	0m 1.57s
===write===
write: random data read back correctly
write: original data restored
2fdd6851b32ae931637d4845c037b550  /tmp/adtf-sd-test/orig
c1ad0e96231c0b38b735ef865b918ff8  /tmp/adtf-sd-test/pattern
real	0m 0.58s
```

The write test wrote 1 MiB at sector 20000000, beyond both partitions of
the card (which end at sector 5005599), and then wrote back the data that
was there before. Writing to the whole device made the kernel reread the
partition table (`mmcblk1: p1 p2`).

`adtf-sd-test buggy` (4 KiB read at sector 16384, the start of the boot
partition, with `adtf_buggy` set):

```
cafe page before:
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
[   84.146616] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000e5ce0000
buggy: read succeeded
cafe page after:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
0000010 0002 0002 f800 0100 0020 0010 0000 0000
0000020 0000 0008 0180 0d29 8fd4 62c9 6f6f 2074
0000030 2020 2020 2020 4146 3154 2036 2020 1f0e
sector 16384, read normally:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
0000010 0002 0002 f800 0100 0020 0010 0000 0000
0000020 0000 0008 0180 0d29 8fd4 62c9 6f6f 2074
0000030 2020 2020 2020 4146 3154 2036 2020 1f0e
```

So with NXP's original TRDC table, the SD controller (DID6) overwrote the
cafe page with the card's FAT boot sector (`eb 3c 90 "mkfs.fat"`, "boot",
"FAT16"). The redirected address shows that the read's real DMA buffer
was `0xe5ce0000`, in the restricted DMA pool. (The kernel log line in the
middle of the "after" dump in the console log was moved out here.)
