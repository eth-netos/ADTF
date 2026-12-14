# Experiment 000016: TF-A logs its page tables and TRDC writes (DRAM split)

Commit: 464a610 (submodules: imx-atf e3a3de6df, linux 1cd45b3b1)

Same as experiment 000015 (`ADTF_TRDC_DRAM_SPLIT = "1"`,
`ADTF_TRDC_LOG = "1"`), but with imx-atf e3a3de6df, which reads the base
translation table at the right address.

## Build

From the root of the repo:

```
source ~/yocto-builds/imx93-frdm/build/init-build-env >/dev/null
bitbake core-image-minimal > build-core-image-minimal-000016.log 2>&1
```

It succeeded after 67 s. In `$BUILDDIR`:

```
$ grep -E '^(WARNING|ERROR)' build-core-image-minimal-000016.log | cut -c1-120
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible licens
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible
$ grep -E 'Tasks Summary|^Summary' build-core-image-minimal-000016.log
NOTE: Tasks Summary: Attempted 4151 tasks of which 4095 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
$ grep -o "ADTF_TRDC_LOG=[01]\|ADTF_TRDC_DRAM_SPLIT=[01]" \
    tmp/work/*/imx-atf/*/temp/log.do_compile | sort | uniq -c
      1 ADTF_TRDC_DRAM_SPLIT=1
      1 ADTF_TRDC_LOG=1
```

These are the two expected `license-exception` warnings.

## Boot

The console logger of experiment 000015 (`./console_log.py`) was still
running, and the board was at the login prompt (not logged in). In
`tools/frdm-imx93`, the first attempt was the same as in experiment
000015:

```
./console_send.py --no-enter $'\x03'
./console_send.py ''
./console_send.py reboot
for i in $(seq 40); do
    uuu -lsusb 2>/dev/null | grep -q "SDPS:" && break
    sleep 1
done
./boot_ram.sh > ~/board-logs/uuu-exp16.txt 2>&1; echo "exit $?"
```

`boot_ram.sh` exited with 1 after 30 s with
`boot_ram.sh: board not in SDPS: after 30s`, because `reboot` was taken
as the user name at the login prompt. A second attempt, with
`./console_send.py root; sleep 2` before `./console_send.py reboot`,
failed in the same way, as `root` was again sent while the login prompt
waited for the password of user `reboot`. After that prompt timed out,
this worked:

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
./boot_ram.sh > ~/board-logs/uuu-exp16.txt 2>&1; echo "exit $?"
```

`boot_ram.sh` exited with 0 after 42 s:

```
$ grep -a -o "boot_ram.sh: .*" ~/board-logs/uuu-exp16.txt
boot_ram.sh: stage 1, serial downloader
boot_ram.sh: stage 1 done, board has left 1fc9:014e
boot_ram.sh: stage 2, fastboot
boot_ram.sh: stage 2 done, board has left 1fc9:0152
boot_ram.sh: kernel started (see /home/ubuntu/board-logs/latest.log)
```

## Log

The boot of this experiment is lines 4496 to 12161 of the console log:

```
$ L=~/board-logs/console-20261214-122115.log
$ sed -n '4496,12161p' $L | sed 's/^\[[^]]*\] //' > /tmp/exp16.log
$ sed -n '4496,12161p' $L \
    | grep -E "BL31: v|TRDC-BEGIN|TRDC-END|Starting kernel|login:" \
    | cut -c1-90
[2026-12-14T12:30:39.599] NOTICE:  ADTF-LOG TRDC-BEGIN
[2026-12-14T12:30:54.597] NOTICE:  ADTF-LOG TRDC-END
[2026-12-14T12:30:54.698] NOTICE:  BL31: v2.14.1(release):android-17.0.0_1.0.0-4-ge3a3de6df-di
[2026-12-14T12:30:59.408] Starting kernel ...
[2026-12-14T12:31:14.850] imx93-11x11-lpddr4x-frdm login: [   64.647345] cfg80211: failed to l
```

The system registers are the same as in experiment 000015, and now the
translation table descriptors are logged too:

```
$ grep -E "ADTF-LOG (SYSREG|XLAT-BASE)" /tmp/exp16.log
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
$ grep "ADTF-LOG XLAT " /tmp/exp16.log | head -3
NOTICE:  ADTF-LOG XLAT 0x204f1380 0x00000000204f2003
NOTICE:  ADTF-LOG XLAT 0x204f2810 0x00000000204f3003
NOTICE:  ADTF-LOG XLAT 0x204f3700 0x00000000204e07c3
$ grep "ADTF-LOG XLAT " /tmp/exp16.log | awk '{print $5}' \
    | python3 -c "import sys, collections; \
print(collections.Counter(int(l, 16) & 3 for l in sys.stdin))"
Counter({3: 3212, 1: 18})
$ grep "ADTF-LOG XLAT " /tmp/exp16.log | awk '{print $4}' | cut -c1-7 \
    | sort | uniq -c
      2 0x204f1
      1 0x204f2
     64 0x204f3
...
     48 0x204fd
$ grep -c "ADTF-LOG W32" /tmp/exp16.log
3842
$ grep -E "TRDC: DRAM" /tmp/exp16.log
NOTICE:  TRDC: DRAM regions: ADTF split (Linux, TF-A, shared)
```

3230 descriptors are logged: 3212 have type 3 (table descriptors at
levels 1 and 2, page descriptors at level 3) and 18 have type 1 (block
descriptors). All of them lie in the tables at `0x204f1000` to
`0x204fdfff` in OCRAM. The TRDC writes are the same 3842 as in
experiment 000015:

```
$ sed -n '/TRDC-BEGIN/,/TRDC-END/p' ~/board-logs/console-20261214-122115.log \
    | sed 's/^\[[^]]*\] //' | grep "W32" > /tmp/w15
$ sed -n '/TRDC-BEGIN/,/TRDC-END/p' /tmp/exp16.log | grep "W32" | cmp - \
    <(head -3842 /tmp/w15) && echo same
same
```

Linux booted to the login prompt as before.

## Outcome

TF-A now logs everything that a model of its EL3 MMU and its TRDC
configuration needs: the system registers, the 3230 non-zero
translation table descriptors, and the 3842 TRDC register writes in the
DRAM split configuration.
