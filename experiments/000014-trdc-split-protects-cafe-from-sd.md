# Experiment 000014: TRDC split, SD card works, buggy SD cannot write the cafe page

Commit: 0e675dd (submodules: imx-atf bf07c750f, linux 1cd45b3b1)

Same image as experiment 000013, except that TF-A is built with
`ADTF_TRDC_DRAM_SPLIT = "1"`: the DMA masters (DID5, 6, 7, 10, 11) may
only access the shared region `0xc0000000-0xffffffff`.

## Build

Steps 4 and 8 of the build procedure, from the root of the repo:

```
source ~/yocto-builds/imx93-frdm/build/init-build-env >/dev/null
bitbake core-image-minimal > build-core-image-minimal-000014.log 2>&1
```

It succeeded after 1.5 min (only TF-A, `imx-boot` and the image were
rebuilt). In `$BUILDDIR`:

```
$ grep -E '^(WARNING|ERROR)' build-core-image-minimal-000014.log | cut -c1-120
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible license
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible
$ grep -E 'Tasks Summary|^Summary' build-core-image-minimal-000014.log
NOTE: Tasks Summary: Attempted 4151 tasks of which 4107 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
```

These are the two expected `license-exception` warnings.

## Boot

The board was running the image of experiment 000013, with root logged
in on the console. Same commands as in experiment 000013, in
`tools/frdm-imx93`, the first one as a background task of the agent:

```
./console_log.py
```

```
./console_send.py --no-enter $'\x03'
./console_send.py ''
./console_send.py reboot
for i in $(seq 40); do
    uuu -lsusb 2>/dev/null | grep -q "SDPS:" && break
    sleep 1
done
./boot_ram.sh > ~/board-logs/uuu-exp14.txt 2>&1; echo "exit $?"
```

`boot_ram.sh` exited with 0 after 11.9 s:

```
$ grep -a -o "boot_ram.sh: .*" ~/board-logs/uuu-exp14.txt
boot_ram.sh: stage 1, serial downloader
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

The console log is `~/board-logs/console-20261211-164408.log` (the `sed`
below removes the host's time stamps):

```
$ L=~/board-logs/console-20261211-164408.log
$ grep -E "Starting kernel|login:" $L | head -2 | cut -c1-80
[2026-12-11T16:44:23.580] Starting kernel ...
[2026-12-11T16:44:38.320] imx93-11x11-lpddr4x-frdm login: root
$ sed 's/^\[[^]]*\] //' $L | grep -E "TRDC: (DRAM|TRDC_N \(NICMIX\) MRC0)|TRDC init|BL31: v"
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
NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-2-gbf07c750f-dirty
$ sed 's/^\[[^]]*\] //' $L | grep -E "adtf_cafe"
[    3.785644] adtf_cafe: 2 MiB at 0x0000000088200000, first 8 u16 words are 0xcafe
$ sed 's/^\[[^]]*\] //' $L | grep -c -E "Kernel panic|Oops|SError"
0
```

U-Boot's fastboot download over USB (USB1, DID11) worked, because U-Boot
relocates itself, with its buffers, to the top of the DRAM, which is in
the shared region. Linux booted to the login prompt 15 s after
`Starting kernel`. The cafe page is in the Linux-only region.

## SD card with adtf_buggy off

As in experiment 000013, the agent logged in and typed each command
below with `./console_send.py '<command>'`, after `./console_send.py
root` and `./console_send.py ''`. The outputs are from the console log,
with the host time stamps removed; the commands are wrapped here with
`\`.

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===info===; uname -r; \
    dmesg | grep -i -E "mmc1|mmcblk1|error|fail|serror|abort|swiotlb" \
    | grep -v -i "regulatory\|optee\|adp5585\|device link" | head -n 20; \
    cat /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy; \
    ip link show eth0 | head -n 1
===info===
6.18.37-2.1.0-g1cd45b3b13ed
[    0.000000] software IO TLB: SWIOTLB bounce buffer size adjusted to 2MB
[    2.802472] mmc1: SDHCI controller on 42860000.mmc [42860000.mmc] using ADMA
[    2.951381] mmc1: host does not support reading read-only switch, assuming write-enable
[    3.010758] mmc1: new UHS-I speed SDR104 SDHC card at address 0001
[    3.017501] mmcblk1: mmc1:0001 SD16G 14.5 GiB
[    3.023883]  mmcblk1: p1 p2
N
2: eth0: <NO-CARRIER,BROADCAST,MULTICAST,UP> mtu 1500 qdisc mq qlen 1000
root@imx93-11x11-lpddr4x-frdm:~# echo ===read===; time adtf-sd-test read
===read===
[   28.488759] adtf-sd-test (344): drop_caches: 3
7e30c0dd7386bdd0858e9da16cc95b33  -
real	0m 1.63s
user	0m 0.56s
sys	0m 0.22s
root@imx93-11x11-lpddr4x-frdm:~# echo ===write===; time adtf-sd-test write
===write===
[   48.546569] adtf-sd-test (352): drop_caches: 3
[   48.844163]  mmcblk1: p1 p2
[   48.857278] adtf-sd-test (352): drop_caches: 3
write: random data read back correctly
[   49.059663] adtf-sd-test (352): drop_caches: 3
write: original data restored
2fdd6851b32ae931637d4845c037b550  /tmp/adtf-sd-test/orig
dd47a6814f0d39ec25f81068d9c89ff2  /tmp/adtf-sd-test/pattern
real	0m 0.62s
user	0m 0.08s
sys	0m 0.12s
root@imx93-11x11-lpddr4x-frdm:~# echo ===read2===; adtf-sd-test read
===read2===
[   78.568792] adtf-sd-test (382): drop_caches: 3
7e30c0dd7386bdd0858e9da16cc95b33  -
```

`N` means that the `adtf_buggy` switch is off (experiment 000013). The
checksum of the card's first 64 MiB is the same as in experiment
000013, and so is that of the 1 MiB test area before writing, so the
write test of experiment 000013 left it unchanged.

The eMMC (uSDHC1, DID5) could be read as well:

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===emmc===; sync; \
    echo 3 > /proc/sys/vm/drop_caches; \
    dd if=/dev/mmcblk0 bs=1048576 count=16 2>/dev/null | md5sum; \
    dmesg | tail -n 2
===emmc===
[  100.676227] sh (332): drop_caches: 3
71d63143af875ec28a3e68b6372f9e46  -
[   78.568792] adtf-sd-test (382): drop_caches: 3
[  100.676227] sh (332): drop_caches: 3
```

## SD card with adtf_buggy on

`adtf-sd-test buggy` does the same as in experiment 000013: it shows the
cafe page, then reads 4 KiB at sector 16384 with the switch on,

```
echo 1 > /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy
dd if=/dev/mmcblk1 of=/dev/null bs=512 skip=16384 count=8
echo 0 > /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy
```

and then shows the cafe page again and the same sector read normally.
Each `ADMA error` is followed by a register dump of 26 lines, which
ends with the ADMA descriptor; most of these lines are left out below
(`...`), as are the last 15 `dmesg` lines, which repeat the end of the
output:

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===buggy===; adtf-sd-test buggy; \
    echo ===buggydone===; \
    dmesg | grep -i -E "adtf_buggy|mmc1|error|serror" | tail -n 15
===buggy===
cafe page before:
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
0000020
[  109.345076] adtf-sd-test (400): drop_caches: 3
[  109.352548] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000eb7b1000
[  109.364848] mmc1: ADMA error: 0x02000000
[  109.368773] mmc1: sdhci: ============ SDHCI REGISTER DUMP ===========
...
[  109.413768] mmc1: sdhci: Timeout:   0x0000008c | Int stat: 0x02008002
...
[  109.463212] mmc1: sdhci: ADMA Err:  0x00000000 | ADMA Ptr: 0xe021e208
...
[  109.524174] mmc1: sdhci: e021e200: DMA 0x88200000, LEN 0x1000, Attr=0x23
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
[  113.664966] adtf-sd-test (400): drop_caches: 3
sector 16384, read normally:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
0000010 0002 0002 f800 0100 0020 0010 0000 0000
0000020 0000 0008 0180 0d29 8fd4 62c9 6f6f 2074
0000030 2020 2020 2020 4146 3154 2036 2020 1f0e
0000040
===buggydone===
...
```

The ADMA descriptor in the dump points to the cafe page
(`DMA 0x88200000`). On the host, in the console log of this
experiment:

```
$ sed 's/^\[[^]]*\] //' $L | grep -c "adtf_buggy: read DMA"
10
$ sed 's/^\[[^]]*\] //' $L | grep "adtf_buggy: read DMA" | grep -o "of [0-9]* bytes"
of 4096 bytes
of 4096 bytes
of 64 bytes
of 4096 bytes
of 512 bytes
of 512 bytes
of 512 bytes
of 512 bytes
of 512 bytes
of 512 bytes
```

So all 10 reads that the driver sent to the cafe page (the first try and
the MMC core's retries, down to single sectors) ended in an ADMA error
(interrupt status bit 25, `0x02000000`), and the read failed with I/O
errors. The cafe page is unchanged. There was no kernel panic, oops or
SError, and the shell stayed usable. With `adtf_buggy` off again, the
same sector was read correctly.

Then the agent checked the switch, the card and the cafe page again:

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===after===; \
    cat /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy; \
    adtf-sd-test read; cafe-read 16; dmesg | grep -c "ADMA error"; uptime
===after===
N
[  145.817708] adtf-sd-test (417): drop_caches: 3
[  156.039180] mmc1: Timeout waiting for hardware interrupt.
...
[  156.139044] mmc1: sdhci: ADMA Err:  0x00000003 | ADMA Ptr: 0xe021e434
...
[  156.309147] sdhci-esdhc-imx 42860000.mmc: timeout waiting for data transfer completion
[  166.535182] mmc1: Timeout waiting for hardware interrupt.
...
[  166.805124] sdhci-esdhc-imx 42860000.mmc: timeout waiting for data transfer completion
7e30c0dd7386bdd0858e9da16cc95b33  -
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010
23
 15:01:48 up 2 min,  load average: 0.45, 0.21, 0.08
```

In all, there were 23 ADMA errors. The first full read after the buggy
test had two timeouts, then finished with the right checksum; the
`...` are again register dumps.
