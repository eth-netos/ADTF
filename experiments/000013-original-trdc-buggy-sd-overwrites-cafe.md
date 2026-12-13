# Experiment 000013: Original TRDC table, buggy SD driver overwrites the cafe page

Commit: 132a930 (submodules: imx-atf bf07c750f, linux 1cd45b3b1)

The image has the new Linux (restricted DMA pool for all DMA masters,
`adtf_buggy` switch in `sdhci-esdhc-imx`, `adtf-sd-test`) and TF-A built
with `ADTF_TRDC_DRAM_SPLIT = "0"`, i.e. NXP's original TRDC table.

## Build

Steps 4 and 8 of the build procedure, from the root of the repo, with
the log file named after the experiment:

```
source ~/yocto-builds/imx93-frdm/build/init-build-env >/dev/null
bitbake core-image-minimal > build-core-image-minimal-000013.log 2>&1
```

It succeeded after 20 min. In `$BUILDDIR`:

```
$ grep -E '^(WARNING|ERROR)' build-core-image-minimal-000013.log | cut -c1-120
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible license
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible
$ grep -E 'Tasks Summary|^Summary' build-core-image-minimal-000013.log
NOTE: Tasks Summary: Attempted 4151 tasks of which 4043 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
$ W=$(ls -d tmp/work/*/linux-imx/*/)
$ grep -c -i "warning:" $(ls -t $W/temp/log.do_compile.* | head -1)
0
$ grep DMA_RESTRICTED_POOL $W/build/.config
CONFIG_DMA_RESTRICTED_POOL=y
```

The two warnings are the expected `license-exception` ones; the kernel
compiled without warnings.

## Boot

The board was running the image of experiment 000010, with root logged
in on the console. The agent ran these commands in
`tools/frdm-imx93`, the first one as a background task of its own:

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
./boot_ram.sh > ~/board-logs/uuu-exp13.txt 2>&1; echo "exit $?"
```

The first two `console_send.py` commands cancel whatever is typed at
the shell prompt and give a fresh prompt; `reboot` brings the board
back to the serial downloader (SW1 = 0001), which the loop waits for.
`boot_ram.sh` exited with 0 after 11.8 s:

```
$ grep -a -o "boot_ram.sh: .*" ~/board-logs/uuu-exp13.txt
boot_ram.sh: stage 1, serial downloader
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

The console log is `~/board-logs/console-20261211-163953.log`; each of
its lines starts with a time stamp of the host, which the `sed` below
removes. The login prompt came 15 s after `Starting kernel`:

```
$ L=~/board-logs/console-20261211-163953.log
$ grep -E "Starting kernel|login:" $L | head -2 | cut -c1-80
[2026-12-11T16:40:09.105] Starting kernel ...
[2026-12-11T16:40:23.846] imx93-11x11-lpddr4x-frdm login: root
$ sed 's/^\[[^]]*\] //' $L | grep -E "TRDC: (DRAM|TRDC_N \(NICMIX\) MRC0)|TRDC init|BL31: v"
NOTICE:  TRDC: DRAM regions: NXP original
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID5 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID6 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID7 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID10 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID11 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC init done
NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-2-gbf07c750f-dirty
$ sed 's/^\[[^]]*\] //' $L | grep -E "Reserved memory|adtf-atf@|assigned reserved memory|new UHS-I|adtf_cafe"
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000d0000000, size 256 MiB
[    0.000000] OF: reserved mem: 0x0000000096000000..0x0000000097ffffff (32768 KiB) nomap non-reusable adtf-atf@96000000
[    0.000000] software IO TLB: Reserved memory: created restricted DMA pool at 0x00000000e0000000, size 512 MiB
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000c0000000, size 256 MiB
[    0.000000] Reserved memory: created DMA memory pool at 0x00000000a4020000, size 1 MiB
[    0.000000] Reserved memory: created DMA memory pool at 0x00000000a4120000, size 1 MiB
[    1.547738] fsl-se secure-enclave: assigned reserved memory node ele-reserved@a4120000
[    1.601561] ethosu ethosu: assigned reserved memory node ethosu_region@C0000000
[    1.653121] sdhci-esdhc-imx 42850000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    1.866739] fsl-edma 44000000.dma-controller: assigned reserved memory node adtf-dma-pool@e0000000
[    1.878096] fsl-edma 42000000.dma-controller: assigned reserved memory node adtf-dma-pool@e0000000
[    1.957655] fec 42890000.ethernet: assigned reserved memory node adtf-dma-pool@e0000000
[    1.983876] imx-dwmac 428a0000.ethernet: assigned reserved memory node adtf-dma-pool@e0000000
[    2.087146] imx_usb 4c100000.usb: assigned reserved memory node adtf-dma-pool@e0000000
...
[    2.734250] sdhci-esdhc-imx 42860000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    2.735082] sdhci-esdhc-imx 428b0000.mmc: assigned reserved memory node adtf-dma-pool@e0000000
[    2.878222] mmc2: new UHS-I speed SDR104 SDIO card at address 0001
[    2.996853] mmc1: new UHS-I speed SDR104 SDHC card at address 0001
[    3.826693] adtf_cafe: 2 MiB at 0x0000000088a00000, first 8 u16 words are 0xcafe
...
$ sed 's/^\[[^]]*\] //' $L | grep -c -E "Kernel panic|Oops|SError"
0
```

The lines left out (`...`) are the second USB controller
(`4c200000.usb`), the `ci_hdrc` children of both USB controllers and a
second probe of both Ethernets, which all logged "assigned reserved
memory node", and a repetition of the `mmc1` line
from a `dmesg` command further down.

## SD card tests

The agent logged in and typed each command below with
`./console_send.py '<command>'`, after `./console_send.py root` and
`./console_send.py ''` (right after login, the shell's query of the
terminal size eats the next typed characters, hence the empty line). The
outputs are from the console log, with the host time stamps removed;
the commands are wrapped here with `\`.

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===info===; uname -r; cat /proc/cmdline; \
    dmesg | grep -i -E "mmc1|mmcblk1|error|fail" \
    | grep -v -i "regulatory\|optee\|adp5585\|device link" | head -n 20; \
    cat /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy
===info===
6.18.37-2.1.0-g1cd45b3b13ed
console=ttyLP0,115200 earlycon rdinit=/sbin/init
[    2.793861] mmc1: SDHCI controller on 42860000.mmc [42860000.mmc] using ADMA
[    2.937473] mmc1: host does not support reading read-only switch, assuming write-enable
[    2.996853] mmc1: new UHS-I speed SDR104 SDHC card at address 0001
[    3.003589] mmcblk1: mmc1:0001 SD16G 14.5 GiB
[    3.009924]  mmcblk1: p1 p2
N
```

The last command checks that the SD driver's `adtf_buggy` switch is
off: `N` is how sysfs shows a bool module parameter that is false (`Y`
is true). Off is its default; only `adtf-sd-test buggy` turns it on, for
a single read (see below). So the `read` and `write` tests ran with the
normal driver.

`adtf-sd-test` is `meta-adtf/recipes-adtf/adtf-sd-test/files/adtf-sd-test`;
`read` prints the MD5 checksum of the first 64 MiB of `/dev/mmcblk1`,
`write` writes 1 MiB of random data at sector 20000000, reads it back,
writes back the data that was there before and checks it:

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===read===; time adtf-sd-test read
===read===
[   28.713738] adtf-sd-test (343): drop_caches: 3
7e30c0dd7386bdd0858e9da16cc95b33  -
real	0m 1.57s
user	0m 0.56s
sys	0m 0.22s
root@imx93-11x11-lpddr4x-frdm:~# echo ===write===; time adtf-sd-test write
===write===
[   48.772432] adtf-sd-test (351): drop_caches: 3
[   49.021024]  mmcblk1: p1 p2
[   49.034045] adtf-sd-test (351): drop_caches: 3
write: random data read back correctly
[   49.234829] adtf-sd-test (351): drop_caches: 3
write: original data restored
2fdd6851b32ae931637d4845c037b550  /tmp/adtf-sd-test/orig
c1ad0e96231c0b38b735ef865b918ff8  /tmp/adtf-sd-test/pattern
real	0m 0.58s
user	0m 0.07s
sys	0m 0.13s
```

Sector 20000000 is beyond both partitions of the card (which end at
sector 5005599). Writing to the whole device made the kernel reread the
partition table (`mmcblk1: p1 p2`).

`adtf-sd-test buggy` shows the start of the cafe page with `cafe-read
32`, writes the page cache back and drops it, and then reads 4 KiB at
sector 16384 (the start of the boot partition) with the switch on:

```
echo 1 > /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy
dd if=/dev/mmcblk1 of=/dev/null bs=512 skip=16384 count=8
echo 0 > /sys/module/sdhci_esdhc_imx/parameters/adtf_buggy
```

Then it shows the cafe page again with `cafe-read 64`, drops the caches
again, and shows the same sector read normally with `dd
if=/dev/mmcblk1 bs=512 skip=16384 count=1 | hexdump -n 64`:

```
root@imx93-11x11-lpddr4x-frdm:~# echo ===buggy===; adtf-sd-test buggy; \
    dmesg | grep adtf_buggy | head -n 5
===buggy===
cafe page before:
0000000 cafe cafe cafe cafe cafe cafe cafe cafe
0000010 0000 0000 0000 0000 0000 0000 0000 0000
0000020
[   84.139244] adtf-sd-test (382): drop_caches: 3
[   84.146616] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000e5ce0000
buggy: read succeeded
cafe page after:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
0000010 0002 0002 f800 0100 0020 0010 0000 0000
0000020 0000 00[   84.173686] adtf-sd-test (382): drop_caches: 3
08 0180 0d29 8fd4 62c9 6f6f 2074
0000030 2020 2020 2020 4146 3154 2036 2020 1f0e
0000040
sector 16384, read normally:
0000000 3ceb 6d90 666b 2e73 6166 0074 0802 0008
0000010 0002 0002 f800 0100 0020 0010 0000 0000
0000020 0000 0008 0180 0d29 8fd4 62c9 6f6f 2074
0000030 2020 2020 2020 4146 3154 2036 2020 1f0e
0000040
[   84.146616] sdhci-esdhc-imx 42860000.mmc: adtf_buggy: read DMA of 4096 bytes sent to cafe page + 0x0 instead of 0x00000000e5ce0000
```

(A kernel message landed in the middle of the line `0000020 ...` of the
cafe page.) So with NXP's original TRDC table, the SD controller (DID6)
overwrote the cafe page with the card's FAT boot sector (`eb 3c 90
"mkfs.fat"`, "boot", "FAT16"). The redirected address shows that the
read's real DMA buffer was `0xe5ce0000`, in the restricted DMA pool.
