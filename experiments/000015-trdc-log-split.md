# Experiment 000015: TF-A logs its TRDC writes (DRAM split), page tables missing

Commit: ac3c6f5 (submodules: imx-atf d45ad006e, linux 1cd45b3b1)

Same image as experiment 000014 (`ADTF_TRDC_DRAM_SPLIT = "1"`), except
that TF-A is built with `ADTF_TRDC_LOG = "1"`. With it, TF-A prints the
EL3 system registers and translation table descriptors right after it
enables the MMU, and every register write of `trdc_config()` as an
`ADTF-LOG W32 <address> <value>` line between `ADTF-LOG TRDC-BEGIN` and
`ADTF-LOG TRDC-END`.

## Build

From the root of the repo:

```
source ~/yocto-builds/imx93-frdm/build/init-build-env >/dev/null
bitbake core-image-minimal > build-core-image-minimal-000015.log 2>&1
```

It succeeded after 2.9 min. In `$BUILDDIR`:

```
$ grep -E '^(WARNING|ERROR)' build-core-image-minimal-000015.log | cut -c1-120
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible licens
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible
$ grep -E 'Tasks Summary|^Summary' build-core-image-minimal-000015.log
NOTE: Tasks Summary: Attempted 4151 tasks of which 4095 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
$ grep -o "ADTF_TRDC_LOG=[01]" \
    tmp/work/*/imx-atf/*/temp/log.do_compile | sort | uniq -c
      1 ADTF_TRDC_LOG=1
```

These are the two expected `license-exception` warnings.

## Boot

The board was running the image of experiment 000014, with root logged
in on the console. In `tools/frdm-imx93`, the first command as a
background task of the agent:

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
./boot_ram.sh > ~/board-logs/uuu-exp15.txt 2>&1; echo "exit $?"
```

`boot_ram.sh` exited with 0 after 26 s:

```
$ grep -a -o "boot_ram.sh: .*" ~/board-logs/uuu-exp15.txt
boot_ram.sh: stage 1, serial downloader
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

## Log

The console log is `~/board-logs/console-20261214-122115.log`:

```
$ L=~/board-logs/console-20261214-122115.log
$ grep -E "BL31: v|TRDC-BEGIN|TRDC-END|Starting kernel|login:" $L | cut -c1-80
[2026-12-14T12:21:29.202] NOTICE:  ADTF-LOG TRDC-BEGIN
[2026-12-14T12:21:44.099] NOTICE:  ADTF-LOG TRDC-END
[2026-12-14T12:21:44.300] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-3
[2026-12-14T12:21:48.809] Starting kernel ...
[2026-12-14T12:22:03.851] imx93-11x11-lpddr4x-frdm login:
$ sed 's/^\[[^]]*\] //' $L | grep -E "ADTF-LOG (SYSREG|XLAT-BASE)"
NOTICE:  ADTF-LOG SYSREG CurrentEL 0x000000000000000c
NOTICE:  ADTF-LOG SYSREG MPIDR_EL1 0x0000000081000000
NOTICE:  ADTF-LOG SYSREG SCTLR_EL3 0x0000000030cd183f
NOTICE:  ADTF-LOG SYSREG SCR_EL3 0x0000000000000238
NOTICE:  ADTF-LOG SYSREG TCR_EL3 0x0000000080803520
NOTICE:  ADTF-LOG SYSREG MAIR_EL3 0x00000000004400ff
NOTICE:  ADTF-LOG SYSREG TTBR0_EL3 0x00000000204f1381
NOTICE:  ADTF-LOG SYSREG ID_AA64PFR0_EL1 0x0000000011112222
NOTICE:  ADTF-LOG SYSREG ID_AA64MMFR0_EL1 0x0000000000101122
NOTICE:  ADTF-LOG SYSREG ID_AA64MMFR1_EL1 0x0000000010212122
NOTICE:  ADTF-LOG SYSREG ID_AA64MMFR2_EL1 0x0000000000001011
NOTICE:  ADTF-LOG XLAT-BASE level 1, 4 entries
$ grep -c "ADTF-LOG XLAT " $L
0
$ grep -c "ADTF-LOG W32" $L
3842
$ sed 's/^\[[^]]*\] //' $L | grep -A3 "TRDC-BEGIN"
NOTICE:  ADTF-LOG TRDC-BEGIN
NOTICE:  ADTF-LOG W32 0x44270880 0x800000a1
NOTICE:  ADTF-LOG W32 0x44270820 0x80008002
NOTICE:  ADTF-LOG W32 0x4428003c 0x00006000
$ sed 's/^\[[^]]*\] //' $L | grep -E "TRDC: (TRDC_[AWN] .* at|DRAM)"
NOTICE:  TRDC: TRDC_A (AONMIX) at 0x44270000: 2 MBCs (on), 1 MRCs (on), 20 MBC and 2 MRC config entries
NOTICE:  TRDC: TRDC_W (WAKEUPMIX) at 0x42460000: 2 MBCs (on), 2 MRCs (on), 20 MBC and 3 MRC config entries
NOTICE:  TRDC: TRDC_N (NICMIX) at 0x49010000: 4 MBCs (on), 1 MRCs (on), 201 MBC and 14 MRC config entries
NOTICE:  TRDC: DRAM regions: ADTF split (Linux, TF-A, shared)
```

The 3842 TRDC writes go to only 600 distinct addresses, and to 662 if
consecutive writes to the same address are counted once:

```
$ sed 's/^\[[^]]*\] //' $L | sed -n '/TRDC-BEGIN/,/TRDC-END/p' \
    | grep -o "W32 0x[0-9a-f]*" | sort -u | wc -l
600
$ sed 's/^\[[^]]*\] //' $L | sed -n '/TRDC-BEGIN/,/TRDC-END/p' \
    | grep -o "W32 0x[0-9a-f]*" | uniq | wc -l
662
```

Printing them over the 115200 baud console made `trdc_config()` take
15 s. Linux booted to the login prompt as before.

## Outcome

The system registers and the TRDC writes are logged, but no translation
table descriptor is. TTBR0_EL3 is `0x204f1381`: the base table (level
1, 4 entries, as T0SZ is 32) is only 32 bytes and aligned to 32 bytes,
at `0x204f1380`. `adtf_log_el3_mmu()` cleared the low 12 bits of TTBR0
to get the table address, so it read the table at `0x204f1000`, whose
first 4 entries are zero. imx-atf e3a3de6df fixes this by only clearing
bit 0 (CnP).
