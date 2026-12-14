# Experiment 000017: TF-A logs its page tables and TRDC writes (no DRAM split)

Commit: 9e0c6e8 (submodules: imx-atf e3a3de6df, linux 1cd45b3b1)

Same as experiment 000016, but with `ADTF_TRDC_DRAM_SPLIT = "0"`, so
that TF-A configures the DRAM regions of the TRDC as NXP's original
code does.

## Build

From the root of the repo:

```
source ~/yocto-builds/imx93-frdm/build/init-build-env >/dev/null
bitbake core-image-minimal > build-core-image-minimal-000017.log 2>&1
```

It succeeded after 142 s. In `$BUILDDIR`:

```
$ grep -E '^(WARNING|ERROR)' build-core-image-minimal-000017.log | cut -c1-120
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible licens
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible
$ grep -E 'Tasks Summary|^Summary' build-core-image-minimal-000017.log
NOTE: Tasks Summary: Attempted 4151 tasks of which 4107 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
$ grep -o "ADTF_TRDC_LOG=[01]\|ADTF_TRDC_DRAM_SPLIT=[01]" \
    tmp/work/*/imx-atf/*/temp/log.do_compile | sort | uniq -c
      1 ADTF_TRDC_DRAM_SPLIT=0
      1 ADTF_TRDC_LOG=1
```

These are the two expected `license-exception` warnings.

## Boot

The console logger of experiment 000015 (`./console_log.py`) was still
running, and the board was at the login prompt of experiment 000016. In
`tools/frdm-imx93`:

```
L=~/board-logs/console-20261214-122115.log
./console_send.py root
for i in $(seq 15); do
    tail -c 200 $L | grep -q "~# *$" && break
    sleep 1
done
./console_send.py reboot
for i in $(seq 40); do
    uuu -lsusb 2>/dev/null | grep -q "SDPS:" && break
    sleep 1
done
./boot_ram.sh > ~/board-logs/uuu-exp17.txt 2>&1; echo "exit $?"
```

`boot_ram.sh` exited with 0 after 41 s:

```
$ grep -a -o "boot_ram.sh: .*" ~/board-logs/uuu-exp17.txt
boot_ram.sh: stage 1, serial downloader
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

## Log

The boot of this experiment is lines 12187 to 19839 of the console log:

```
$ L=~/board-logs/console-20261214-122115.log
$ sed -n '12187,19839p' $L | sed 's/^\[[^]]*\] //' > /tmp/exp17.log
$ sed -n '12187,19839p' $L \
    | grep -E "BL31: v|TRDC-BEGIN|TRDC-END|Starting kernel|login:" \
    | cut -c1-90
[2026-12-14T12:39:54.297] NOTICE:  ADTF-LOG TRDC-BEGIN
[2026-12-14T12:40:09.292] NOTICE:  ADTF-LOG TRDC-END
[2026-12-14T12:40:09.392] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-4-ge3a3de6d
[2026-12-14T12:40:14.102] Starting kernel ...
[2026-12-14T12:40:28.742] imx93-11x11-lpddr4x-frdm login:
$ grep -E "TRDC: (TRDC_|DRAM)" /tmp/exp17.log
NOTICE:  TRDC: TRDC_A (AONMIX) at 0x44270000: 2 MBCs (on), 1 MRCs (on), 20 MBC and 2 MRC config entries
NOTICE:  TRDC: TRDC_W (WAKEUPMIX) at 0x42460000: 2 MBCs (on), 2 MRCs (on), 20 MBC and 3 MRC config entries
NOTICE:  TRDC: TRDC_N (NICMIX) at 0x49010000: 4 MBCs (on), 1 MRCs (on), 201 MBC and 11 MRC config entries
NOTICE:  TRDC: DRAM regions: NXP original
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID3 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC1 = 0x00007777
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID5 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID6 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID7 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID10 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
NOTICE:  TRDC: TRDC_N (NICMIX) MRC0 DID11 region 0: 0x80000000-0xffffffff, non-secure allowed, GLBAC0 = 0x00006666
$ grep -c "ADTF-LOG XLAT " /tmp/exp17.log
3230
$ grep -c "ADTF-LOG W32" /tmp/exp17.log
3836
$ sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp17.log \
    | grep -o "W32 0x[0-9a-f]*" | sort -u | wc -l
594
$ sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp17.log \
    | grep -o "W32 0x[0-9a-f]*" | uniq | wc -l
656
```

Compared with experiment 000016 (`/tmp/exp16.log` as extracted there),
the system registers and translation tables differ only in where the
base table is, and the TRDC writes differ only in the DRAM regions of
MRC0 of TRDC_N (registers at `0x49028000` and up):

```
$ diff <(grep "ADTF-LOG SYSREG" /tmp/exp16.log) \
    <(grep "ADTF-LOG SYSREG" /tmp/exp17.log)
7c7
< NOTICE:  ADTF-LOG SYSREG TTBR0_EL3 0x00000000204f1381
---
> NOTICE:  ADTF-LOG SYSREG TTBR0_EL3 0x00000000204f1341
$ diff <(grep "ADTF-LOG XLAT" /tmp/exp16.log) \
    <(grep "ADTF-LOG XLAT" /tmp/exp17.log)
2c2
< NOTICE:  ADTF-LOG XLAT 0x204f1380 0x00000000204f2003
---
> NOTICE:  ADTF-LOG XLAT 0x204f1340 0x00000000204f2003
68c68
< NOTICE:  ADTF-LOG XLAT 0x204f1388 0x00000000204f4003
---
> NOTICE:  ADTF-LOG XLAT 0x204f1348 0x00000000204f4003
$ diff <(sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp16.log | grep W32) \
    <(sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp17.log | grep W32) \
    | head -6
2105,2108d2104
< NOTICE:  ADTF-LOG W32 0x49028840 0x80000001
< NOTICE:  ADTF-LOG W32 0x49028844 0xffffc011
< NOTICE:  ADTF-LOG W32 0x49028940 0x80000001
< NOTICE:  ADTF-LOG W32 0x49028944 0xffffc011
2110,2117c2106,2107
...
$ diff <(sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp16.log | grep W32) \
    <(sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp17.log | grep W32) \
    | grep "^[<>]" | grep -v "W32 0x4902[89]" | wc -l
0
```

Linux booted to the login prompt.

## Outcome

TF-A logged the system registers, the 3230 translation table
descriptors and the 3836 TRDC writes of the configuration without the
DRAM split. In it, the DMA domains 5, 6, 7, 10 and 11 may read and write
all of DRAM (`0x80000000-0xffffffff`, GLBAC0 = `0x00006666`), as the
domain of the Cortex-A55 (DID3) may.
