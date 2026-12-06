# Boot stages, exception levels and MMU use on the FRDM i.MX93

Summary of how the image built by
[`building/building_imx93_images.md`](building/building_imx93_images.md)
boots on the Cortex-A55 cores: which exception level (EL) each stage runs
at, when the MMU is switched on and off, how complex the translation
tables are, which memory each stage uses, and whether it has a dynamic
memory allocator.

Written by an agent on 2026-12-06, from the sources and the build output of
experiment 000005. **None of this has been observed on the board yet**: the
image has not been booted (see
[experiment 000005](../experiments/000005-ram-disk-image.md)).

## Sources

| Part   | Repository                 | Commit      | Comes from         |
|--------|----------------------------|-------------|--------------------|
| U-Boot | `nxp-imx/uboot-imx`        | `bb41975ae` | `u-boot-imx` recipe |
| TF-A   | `nxp-imx/imx-atf`          | `af9eb2c17` | `imx-atf` submodule |
| Linux  | `nxp-imx/linux-imx`        | `6e694eda4` | `linux` submodule  |
| Layers | `Freescale/meta-freescale` | `89e6e24b5` | D5, D10            |

All links below are permalinks to these commits.

How the claims were checked:

- U-Boot is built with `imx93_11x11_frdm_defconfig`
  ([machine][mf-machine], [`UBOOT_CONFIG`][mf-ubootcfg]). Its build
  directory had been removed by `rm_work`, so the agent unpacked the pinned
  source from `DL_DIR` and generated `.config` from that defconfig.
- TF-A is built with `PLAT=imx93 DEBUG=0 bl31` (from `log.do_compile`).
  Addresses and sizes of symbols are from the built `bl31.elf` and
  `bl31.map`.
- Linux settings are from the `.config` in the `linux-imx` build directory.
- "Contains no write to `SCTLR`" means: no `msr sctlr_el*` instruction in
  `aarch64-linux-gnu-objdump -D -b binary -m aarch64` output of the
  deployed binary.
- OP-TEE is not in the image (D15,
  [`imx93-frdm.conf`](../meta-adtf/conf/fragments/board/imx93-frdm.conf)
  line 12), so the OP-TEE code paths in TF-A and U-Boot are not taken.

## Overview

| Stage         | EL        | MMU             | Memory      | Allocator        |
|---------------|-----------|-----------------|-------------|------------------|
| Boot ROM      | EL3       | unknown         | ROM, OCRAM  | unknown          |
| U-Boot SPL    | EL3       | never touched   | OCRAM, DRAM | simple, dlmalloc |
| TF-A BL31     | EL3       | off, on         | OCRAM       | none             |
| U-Boot proper | EL2 (NS)  | off, on, off    | DRAM        | simple, dlmalloc |
| Linux         | EL2, 1, 2 | off, on, on     | DRAM        | memblock, buddy  |

NS = non-secure. For each stage, the MMU and allocator columns list the
states in order. "simple" is U-Boot's pre-relocation `malloc_f` allocator
(`SYS_MALLOC_F_LEN`), which only hands out memory and never frees it.
SPL uses OCRAM, and DRAM too once the DDR is trained. Linux switches the
MMU on first at EL1 and then again at EL2 (see the timeline), and uses the
buddy page allocator with slab allocators on top after memblock.

Memory map entries used below:

| Name  | Address range                 | Size    |
|-------|-------------------------------|---------|
| ROM   | `0x0000_0000`–`0x000F_FFFF`   | 1 MiB   |
| OCRAM | `0x2048_0000`–`0x2051_FFFF`   | 640 KiB |
| DRAM  | `0x8000_0000`–`0xFFFF_FFFF`   | 2 GiB   |

## Timeline of EL and MMU changes (boot CPU)

Each step lists the EL and the state of the MMU of the translation regime
that the code runs in.

1. **Reset.** Core 0 starts in the boot ROM at EL3. `SCTLR_EL3.M` resets to
0, so the MMU is off.
2. *Within the boot ROM:* unknown.
3. **Boot ROM → SPL**, EL3. MMU: whatever the ROM left (presumably off).
SPL never changes it: `u-boot-spl.bin` contains no write to `SCTLR`.
4. **SPL → BL31**, EL3, a plain function call to the entry point
([`jump_to_image`][u-jump]). MMU unchanged.
5. *Within BL31:* the cold-boot entry code writes `SCTLR_EL3` with the MMU
bit clear ([`el3_common_macros.S`][a-sctlr-init], selected by
`_init_sctlr=1` in [`bl31_entrypoint.S`][a-entry-cold]), so from here the
MMU is definitely off. It is switched on at EL3 in
[`bl31_plat_arch_setup`][a-arch-setup] (`enable_mmu_el3(0)`).
6. **BL31 → U-Boot proper**, `eret` from EL3 to non-secure EL2.
`cm_prepare_el3_exit` sets `SCTLR_EL2` to its RES1 value, so the MMU is off
([`context_mgmt.c`][a-sctlr-el2]). BL31's own EL3 MMU stays on and is used
whenever BL31 runs later (SMCs, PSCI).
7. *Within U-Boot proper:* the MMU stays off through `board_init_f` and the
relocation. It is switched on at EL2 in [`initr_caches`][u-initr-caches]
→ [`enable_caches`][u-enable-caches] → [`dcache_enable`][u-dcache-enable].
Before Linux is started, [`cleanup_before_linux`][u-cleanup] →
[`dcache_disable`][u-dcache-disable] switches it off again.
8. **U-Boot → Linux**, EL2, MMU off. Because U-Boot already runs at EL2,
[`armv8_switch_to_el2`][u-switch-el2] only branches to the kernel
([`boot_jump_linux`][u-boot-jump]).
9. *Within Linux:*
    - [`init_kernel_el`][l-init-kernel-el] makes sure `SCTLR_EL2` has the
      MMU off, installs the hypervisor stub vectors at EL2 and does an
      `eret` to **EL1**, MMU still off.
    - [`__primary_switch`][l-primary-switch] calls
      [`__enable_mmu`][l-enable-mmu]: **MMU on at EL1** (TTBR0 = identity
      map, TTBR1 = empty `reserved_pg_dir`).
    - [`__primary_switched`][l-primary-switched] calls
      [`finalise_el2`][l-finalise-el2], which makes an `hvc` back to
      **EL2**. There, the EL2 regime still has its MMU off.
      [`__finalise_el2`][l-finalise-el2-stub] enables VHE and copies the
      EL1 translation settings to EL2; [`enter_vhe`][l-enter-vhe] switches
      the **EL2 MMU on** and the EL1 MMU off, and its `eret` returns to
      EL2 (the saved `SPSR` is changed to EL2h).
    - `start_kernel` and everything after run at EL2 with VHE. User space
      runs at EL0 under the EL2&0 regime. (If VHE were unavailable or
      disabled on the command line, the kernel would stay at EL1.)

## Boot ROM

- Runs on Cortex-A55 core 0, because `BOOT_MODE` is set to the Cortex-A
  core (D12). It loads the ELE firmware container (D1) and the SPL
  container. SPL ends up in OCRAM (`CONFIG_SPL_TEXT_BASE=0x2049A000`,
  [defconfig][u-defconfig-spl]).
- There is no source for the ROM, so its MMU use and memory use are unknown.

## U-Boot SPL

**EL and MMU.** Runs at EL3. It never configures the MMU: no code path in
SPL calls `enable_caches`, `dcache_enable` or `mmu_setup`
([`board_init_f`][u-spl-board-init-f]), and the binary contains no write to
`SCTLR`, `TCR`, `MAIR` or `TTBR`. Clock, power, TRDC (`trdc_init`), and DDR
setup and training all run with flat physical addresses.

**Memory.**

- OCRAM: code at `0x2049A000`, stack top at `CONFIG_SPL_STACK=0x20519dd0`,
  BSS at `0x2051A000` (8 KiB) ([defconfig][u-defconfig-spl]). The early
  global data and the `malloc_f` area are reserved just below the stack
  ([`crt0_64.S`][u-crt0-reserve]).
- DRAM, after [`spl_dram_init`][u-spl-dram-init]: the dlmalloc heap at
  `0x83200000` (512 KiB) ([defconfig][u-defconfig-spl-malloc]), and the
  staging buffer for images loaded through the ROM API at `0x88000000`
  ([defconfig][u-defconfig-romapi]).
- It loads BL31 to OCRAM (`0x204E0000`) and U-Boot proper to DRAM
  (`0x80200000`).

**Allocator.** Before DRAM is up, the `malloc_f` allocator (96 KiB,
`CONFIG_SPL_SYS_MALLOC_F_LEN=0x18000`, in OCRAM). From
[`board_init_r`][u-spl-malloc-init] on, dlmalloc with the 512 KiB heap in
DRAM.

**No relocation:** SPL runs where it is linked.

## TF-A BL31

**EL and MMU.** Runs at EL3. Built with `RESET_TO_BL31 := 1`
([`platform.mk`][a-platform-mk]).

- From the entry point through
  [`bl31_early_platform_setup2`][a-early-setup] (console, parsing what SPL
  handed over), the MMU is off.
- [`bl31_plat_arch_setup`][a-arch-setup] calls
  `setup_page_tables(bl_regions, imx_mmap)` and `enable_mmu_el3(0)`, then
  `trdc_config()`.
- It enters U-Boot at EL2 with the MMU off (step 6 above). The entry point
  is `PLAT_NS_IMAGE_OFFSET` = `0x80200000` ([`platform_def.h`][a-ns-image]).

**Translation tables.** Built with the xlat_tables_v2 library
([`platform.mk`][a-platform-mk]). Every region is mapped at its physical
address, the address space is 32 bits (4 GiB), the granule is 4 KiB, and no
regions are added at runtime.

- **Regions (16):**
  - BL31 as a whole (`0x204E0000`, 256 KiB, read-write, secure).
  - BL31's code (read-only).
  - 14 device regions: AIPS1–4, GIC, TRDC_A/W/M/N, DDRMIX, GPIO, S400 MU,
    NIC GPV, FSB ([`imx_mmap`][a-imx-mmap], [definitions][a-map-defs]).
  - AIPS2, AIPS3, AIPS4 and DDRMIX are mapped non-secure. The TRDC windows
    inside them are mapped secure on top.
- **Tables:** one 4-entry level-1 table (`tf_base_xlat_table`) plus a pool
  of 12 × 4 KiB tables (`tf_xlat_tables`).
- **Usage, worked out by the agent** from the library's mapping rules, not
  measured: 2 level-2 tables (0–1 GiB and 1–2 GiB) and 10 level-3 tables.
  The level-3 tables are one each for BL31, the TRDC windows in AIPS2,
  AIPS3, AIPS1 and AIPS4, the NIC GPV (2, because it crosses a 2 MiB
  boundary), FSB plus the S400 MU (2), and GPIO. So **12 of 12 tables and
  16 of 16 region slots are in use.**
- **Mapping size vs. image size:** `BL31_SIZE` (256 KiB) maps up to
  `0x20520000`, past `BL31_LIMIT` (`0x2051C000`), so the mapping also
  covers `SAVED_DRAM_TIMING_BASE` ([`platform_def.h`][a-bl31-base]).
- **DRAM is not mapped at EL3.** `DDRMIX_MAP` is the DDR controller's
  registers, not the memory.

**Where the limits come from.** `MAX_XLAT_TABLES` and `MAX_MMAP_REGIONS`
are constants in [`platform_def.h`][a-max-xlat] (12 and 16 without Trusty).
They size the static arrays that
[`REGISTER_XLAT_CONTEXT`][a-register-ctx] declares. The MMU itself has no
limit on the number of tables: these are a memory budget chosen by NXP
(raised from 8 to 12 tables in commit `ce5e614c3`).

**Exceeding the limits in this `DEBUG=0` build:**

- One region too many: [`mmap_add_region_ctx`][a-mmap-add] prints
  `ERROR: mmap_add_region_check() failed. error -12`, the `assert` is
  compiled out, and the region is simply left unmapped
  ([check][a-mmap-full]).
- One table too many: [`xlat_table_get_empty`][a-get-empty] only has an
  `assert`, so it silently returns tables past the end of the array.

**Memory.** OCRAM only, inside BL31's own area:

| What                       | Address range                 |
|----------------------------|-------------------------------|
| BL31 area (`BL31_BASE`…)   | `0x204E_0000`–`0x2051_BFFF`   |
| `tf_base_xlat_table`       | `0x204F_0340`–`0x204F_035F`   |
| `tf_xlat_tables` (12 × 4K) | `0x204F_1000`–`0x204F_CFFF`   |
| end of BL31 (`__BL31_END__`) | `0x204F_D000`               |

The tables are in the zero-initialised `.xlat_table` section, placed with
BL31's other uninitialised data ([`bl31.ld.S`][a-ld-xlat]). After the MMU
is on, they are covered by the BL31 mapping (cacheable, read-write,
secure). The only DRAM access is reading SPL's handover data, and that
happens before the MMU is on ([`imx_bl31_params_parse`][a-params-parse]).

**Allocator.** None. All of BL31's data, including the translation tables,
is allocated statically at build time.

**No relocation:** BL31 runs where it is linked.

## U-Boot proper

**EL and MMU.** Runs at non-secure EL2 (`CONFIG_ARMV8_SWITCH_TO_EL1` is not
set).

1. Starts at `CONFIG_TEXT_BASE=0x80200000` ([defconfig][u-defconfig-text])
with the MMU off.
2. `board_init_f` plans the final memory layout. From the top of DRAM
downwards it reserves: page tables ([`arm_reserve_mmu`][u-reserve-mmu]),
U-Boot itself, the 32 MiB malloc heap, global data, the FDT copy and the
stack ([init sequence][u-board-f-reserve]).
3. Relocation, MMU still off ([`crt0_64.S`][u-crt0-reloc],
[`relocate_code`][u-relocate-code]): U-Boot copies itself to the top of
DRAM and patches every `R_AARCH64_RELATIVE` entry in `.rela.dyn` by the
offset. It then continues in `board_init_r` at the new address
([`crt0_64.S`][u-crt0-board-init-r]).
4. `board_init_r` runs `initr_reloc`, then `initr_caches`
([init sequence][u-board-r-seq]). This switches the MMU on at EL2.
5. The MMU is switched off again before Linux (step 7 above).

**Translation tables.**

- Built by the generic armv8 code from [`imx93_mem_map`][u-mem-map]:
  - ROM, 1 MiB: normal memory.
  - TCM, 512 KiB: device memory.
  - Non-secure OCRAM, 384 KiB (`0x20480000`–`0x204DFFFF`): normal memory.
  - AIPS, 1 GiB: device memory.
  - FlexSPI, 128 MiB: device memory.
  - DRAM: normal memory.
- [`enable_caches`][u-enable-caches] rewrites the DRAM entry from
  [`dram_init_banksize`][u-dram-banksize]. With no OP-TEE, this is a single
  2 GiB bank at `0x8000_0000`.
- The highest address is 4 GiB, so [`get_tcr`][u-get-tcr] picks a 32-bit
  address space starting at level 1. Large blocks are used where possible:
  AIPS and DRAM as 1 GiB blocks, FlexSPI as 2 MiB blocks.
- That needs about 6 tables (worked out by the agent): one level 1, one
  level 2, and four level 3 (ROM, TCM twice because it crosses
  `0x20200000`, OCRAM).
- [`setup_all_pgtables`][u-setup-all-pgtables] builds two copies: the
  normal tables and the "emergency" tables.
- BL31's part of OCRAM (from `0x204E0000`) is not mapped.

**Memory.** DRAM:

- Before relocation: the area at `CFG_SYS_INIT_RAM_ADDR` = `0x80000000`
  (2 MiB) holds the stack, global data and `malloc_f`
  ([`imx93_frdm.h`][u-init-ram], [`SYS_INIT_SP_ADDR`][u-init-sp]).
- After relocation: the top of DRAM.

**Allocator.** Before relocation, `malloc_f` (96 KiB,
`CONFIG_SYS_MALLOC_F_LEN=0x18000`). After relocation, dlmalloc with a
32 MiB heap (`CONFIG_SYS_MALLOC_LEN=0x2000000`,
[defconfig][u-defconfig-text]).

**Booting Linux.** `bootcmd` is
`run sr_ir_v2_cmd;bootflow scan -lb; run bsp_bootcmd`
([defconfig][u-defconfig-bootcmd]). Both paths end in `booti`, which calls
[`boot_jump_linux`][u-boot-jump].

## Linux

**EL and MMU.** See step 9 of the timeline:

1. Entered at EL2 with the MMU off.
2. Drops to EL1 and switches the MMU on there.
3. Moves back to EL2 with VHE and switches the EL2 MMU on.

The kernel is built with `ARM64_4K_PAGES`, `ARM64_VA_BITS=48`,
`PGTABLE_LEVELS=4` and `KVM=y`. The kernel tables change twice early on
(identity map, then `init_pg_dir`, then `swapper_pg_dir`,
[`map_kernel.c`][l-map-kernel-swapper]) before `paging_init` builds the
full kernel layout.

**Memory.** DRAM. The kernel image, initramfs and FDT are loaded by U-Boot.
Whether drivers use parts of OCRAM was not checked.

**Allocator.** memblock during early boot, then the buddy page allocator
with slab allocators on top, plus vmalloc.

## Secondary CPUs (PSCI `CPU_ON`)

1. Linux makes an SMC to BL31. BL31 runs at EL3 with its MMU on.
2. The secondary core starts at BL31's warm-boot entry point at EL3 with
the MMU off. `PROGRAMMABLE_RESET_ADDRESS := 1` lets the entry skip the
mailbox ([`platform.mk`][a-platform-mk]).
3. [`bl31_plat_enable_mmu`][a-warm-mmu] switches the EL3 MMU on, using the
same tables as the boot CPU.
4. BL31 does an `eret` to the kernel's `secondary_entry` at EL2 with the
MMU off.
5. Linux runs `init_kernel_el` (→ EL1), then `__enable_mmu` with
`swapper_pg_dir` ([`secondary_startup`][l-secondary-startup]), then
`finalise_el2` (→ EL2, VHE).

## What this means for verification

- **SPL** uses no address translation at all.
- **BL31** has one small, static set of tables, fixed at build time and
  with no spare capacity.
- **Every handover resets the MMU.** BL31 → U-Boot and U-Boot → Linux both
  hand over with the MMU off, so each stage's translation setup can be
  analysed on its own. What connects the stages is physical addresses and
  the TRDC configuration, not shared page tables.
- **Who protects what.** U-Boot and Linux do not map BL31's part of OCRAM,
  but that is only a property of their own page tables. Keeping other bus
  masters (and later stages that map the range) out of it is up to the
  TRDC.

[mf-machine]: https://github.com/Freescale/meta-freescale/blob/89e6e24b57d513dced917e5aaadcf855a700ca7f/conf/machine/imx93-11x11-lpddr4x-frdm.conf#L12
[mf-ubootcfg]: https://github.com/Freescale/meta-freescale/blob/89e6e24b57d513dced917e5aaadcf855a700ca7f/conf/machine/include/imx93-evk.inc#L25-L26

[u-jump]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/mach-imx/spl.c#L298-L320
[u-spl-board-init-f]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/board/nxp/imx93_frdm/spl.c#L163-L208
[u-spl-dram-init]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/board/nxp/imx93_frdm/spl.c#L200
[u-spl-malloc-init]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/common/spl/spl.c#L707-L708
[u-defconfig-text]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/configs/imx93_11x11_frdm_defconfig#L3-L5
[u-defconfig-spl]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/configs/imx93_11x11_frdm_defconfig#L18-L22
[u-defconfig-romapi]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/configs/imx93_11x11_frdm_defconfig#L25
[u-defconfig-bootcmd]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/configs/imx93_11x11_frdm_defconfig#L35
[u-defconfig-spl-malloc]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/configs/imx93_11x11_frdm_defconfig#L50-L53
[u-init-ram]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/include/configs/imx93_frdm.h#L18-L23
[u-init-sp]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/include/system-constants.h#L19-L20
[u-crt0-reserve]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/crt0_64.S#L83-L98
[u-crt0-reloc]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/crt0_64.S#L100-L139
[u-crt0-board-init-r]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/crt0_64.S#L160-L173
[u-relocate-code]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/relocate_64.S#L22-L96
[u-reserve-mmu]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/cache.c#L141-L153
[u-board-f-reserve]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/common/board_f.c#L974-L1021
[u-board-r-seq]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/common/board_r.c#L653-L657
[u-initr-caches]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/common/board_r.c#L114-L119
[u-mem-map]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/mach-imx/imx9/soc.c#L319-L378
[u-enable-caches]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/mach-imx/imx9/soc.c#L391-L420
[u-dram-banksize]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/mach-imx/imx9/soc.c#L465-L515
[u-get-tcr]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/cache_v8.c#L109-L140
[u-setup-all-pgtables]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/cache_v8.c#L780-L799
[u-dcache-enable]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/cache_v8.c#L878-L892
[u-dcache-disable]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/cache_v8.c#L894-L918
[u-cleanup]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/cpu.c#L37-L72
[u-boot-jump]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/lib/bootm.c#L312-L350
[u-switch-el2]: https://github.com/nxp-imx/uboot-imx/blob/bb41975aeb4cbd153b49c9fd62da1d64cd65968d/arch/arm/cpu/armv8/transition.S#L19-L40

[a-platform-mk]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/platform.mk#L11-L62
[a-bl31-base]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/include/platform_def.h#L31-L38
[a-ns-image]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/include/platform_def.h#L40-L41
[a-max-xlat]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/include/platform_def.h#L49-L58
[a-map-defs]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/include/platform_def.h#L112-L125
[a-imx-mmap]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/imx93_bl31_setup.c#L29-L46
[a-early-setup]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/imx93_bl31_setup.c#L68-L110
[a-arch-setup]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/imx93/imx93_bl31_setup.c#L112-L151
[a-params-parse]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/plat/imx/common/imx_common.c#L22-L49
[a-entry-cold]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/bl31/aarch64/bl31_entrypoint.S#L111-L127
[a-warm-mmu]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/bl31/aarch64/bl31_entrypoint.S#L197-L263
[a-sctlr-init]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/include/arch/aarch64/el3_common_macros.S#L186-L193
[a-sctlr-el2]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/lib/el3_runtime/aarch64/context_mgmt.c#L1143-L1205
[a-register-ctx]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/lib/xlat_tables_v2/xlat_tables_context.c#L28-L29
[a-get-empty]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/lib/xlat_tables_v2/xlat_tables_core.c#L96-L102
[a-mmap-full]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/lib/xlat_tables_v2/xlat_tables_core.c#L716-L719
[a-mmap-add]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/lib/xlat_tables_v2/xlat_tables_core.c#L803-L808
[a-ld-xlat]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c1748ee3abc0ead7dc76e462f50c573036/bl31/bl31.ld.S#L210-L217

[l-init-kernel-el]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/head.S#L270-L330
[l-secondary-startup]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/head.S#L361-L376
[l-enable-mmu]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/head.S#L459-L470
[l-primary-switch]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/head.S#L508-L518
[l-primary-switched]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/head.S#L220-L246
[l-finalise-el2]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/hyp-stub.S#L241-L262
[l-finalise-el2-stub]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/hyp-stub.S#L78-L160
[l-enter-vhe]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/hyp-stub.S#L162-L186
[l-map-kernel-swapper]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40aabd6671fca82b5416dbd76beeebb9/arch/arm64/kernel/pi/map_kernel.c#L136-L138
