# Linux drivers and DMA memory on the FRDM i.MX93 board

Living document about which drivers our Linux image contains and how
they get memory that devices then access by DMA (direct memory access,
the device reading and writing RAM itself). Later answers about this
topic go here too. The background is that we want to protect kernel
memory with the TRDC (Trusted Resource Domain Controller), starting with
the cafe page of experiment 000010, without breaking devices that DMA
into RAM.

Unless stated otherwise, the facts were checked by an agent on
2026-12-09 for the image of experiment 000010: the `linux` submodule at
`8612ef362` (branch `adtf`), which is NXP's `6e694eda40`
(`lf-6.18.37-2.1.0`) plus our `drivers/misc/adtf_cafe.c`. Source links
point to `6e694eda40` in https://github.com/nxp-imx/linux-imx, where all
linked files are the same as in our branch. They were found in the build
directory (`.config`, `modules.builtin`), in the device tree
`imx93-11x11-frdm.dtb` from `DEPLOY_DIR_IMAGE` (decompiled with `dtc`),
and in the source. What actually runs on the board was checked in
experiment 000011 (section "On the running board").

## Drivers in the image

- The image contains **no kernel modules**: the rootfs manifest has no
  `kernel-module-*` package and the RAM disk has no `/lib/modules`. So
  only built-in drivers can run.
- The kernel configuration (NXP's `imx_v8_defconfig`, used unchanged)
  has 2578 options set to `y` and 517 set to `m`. `modules.builtin` lists
  1011 built-in parts that could also be modules. Most of them are for
  other boards and SoCs; they are linked in but find no matching device.
- What matters is which drivers match a device that the board's device
  tree enables. The device tree enables 113 nodes with a `compatible`
  property. An agent matched each against the `of_match_table`s in the
  source, and looked up the driver's Kconfig option in its `Makefile` and
  in `.config`.

### Devices that can do DMA, and their drivers

These devices read or write RAM themselves (they are bus masters), or
are the DMA engine that others use.

| Device (device tree node)            | Driver                         | Built   |
|--------------------------------------|--------------------------------|---------|
| eDMA3 `dma-controller@44000000`      | [`fsl-edma-main.c`][edma-main] | yes     |
| eDMA4 `dma-controller@42000000`      | [`fsl-edma-main.c`][edma-main] | yes     |
| ENET1 (FEC) `ethernet@42890000`      | [`fec_main.c`][fec]            | yes     |
| ENET2 (eQOS) `ethernet@428a0000`     | [`dwmac-imx.c`][dwmac-imx], [`stmmac_main.c`][stmmac] | yes |
| uSDHC1 eMMC `mmc@42850000`           | [`sdhci-esdhc-imx.c`][esdhc], [`sdhci.c`][sdhci] | yes |
| uSDHC2 SD `mmc@42860000`             | same                           | yes     |
| uSDHC3 Wi-Fi `mmc@428b0000`          | same                           | yes     |
| USB1, USB2 `usb@4c100000`, `usb@4c200000` | [ChipIdea][ci-imx]: host ([EHCI][ehci-mem]) and device ([udc][ci-udc]) | yes |
| ISI (camera input) `isi@4ae40000`    | [`imx8-isi`][isi]              | yes     |
| LCDIF (display) `lcd-controller@4ae30000` | `lcdifv3` with [`imx-drm-core.c`][imx-drm] | yes |
| PXP (2D engine) `epxp@4ae20000`      | `pxp_dma_v3.c`, [`pxp_device.c`][pxp] | yes |
| Ethos-U65 NPU `/ethosu`              | [`ethosu`][ethosu-buf] (staging) | yes   |
| Cortex-M33 `/remoteproc-cm33`        | [`imx_rproc.c`][rproc]         | yes     |
| EdgeLock Secure Enclave `/secure-enclave` | [`se_ctrl.c`][se] (`CONFIG_IMX_SEC_ENCLAVE`) | yes |
| SAI (audio) `sai@443b0000`, MQS      | `fsl_sai.c`, `fsl_mqs.c`       | module, not in image |
| FlexCAN2 `can@425b0000`              | `flexcan-core.c`               | module, not in image |

The LPUART, LPSPI and LPI2C controllers use the eDMA engines for larger
transfers; their drivers are built in: [`fsl_lpuart.c`][lpuart],
`spi-fsl-lpspi.c` (through the [SPI core][spi-map]) and
[`i2c-imx-lpi2c.c`][lpi2c].

The LVDS-to-HDMI bridge is handled by NXP's own driver
`drivers/gpu/drm/bridge/it6263.c` (`CONFIG_DRM_ITE_IT6263_NXP=y`), which
binds to it on the board (experiment 000011); the upstream
`ite-it6263.c` is not built. Whether the display works was not tried;
the boot log of experiment 000007 has "Failed to create device link"
messages for `imx93-ldb`.

### Other devices

Built in and matching an enabled device, without DMA of their own: the
Arm parts (GICv3, generic timer, PMU, PSCI), clocks (`clk-imx93.c`),
pin control, power domains (`imx93-pd.c`, `imx93-blk-ctrl.c`), GPIO
(`gpio-vf610.c`, `gpio-pca953x.c`), the PMIC (`pca9450-regulator.c`),
fixed regulators, watchdog (`imx7ulp_wdt.c`), PWM (`pwm-imx-tpm.c`),
RTC and power key (`rtc-nxp-bbnsm.c`, `nxp-bbnsm-pwrkey.c`), ADC
(`imx93_adc.c`), thermal (`qoriq_thermal.c`), messaging units
(`imx-mailbox.c`), OCOTP fuses (`imx-ocotp-ele.c`), the USB-C port
controller (`tcpci.c`), the `adp5585` I/O expander (it does not answer,
experiment 000007), MIPI CSI-2 receiver and D-PHY, the DDR performance
monitor, and `spidev`.

Configured as modules and so not in the image: audio (`fsl_sai`,
`fsl_mqs`, `fsl-asoc-card`), FlexCAN, the camera sensor `ap1302`, the
RTC `pcf2131` (`rtc-pcf2127`), Bluetooth over UART (`btnxpuart`), the
DDR EDAC (`layerscape_edac`). Not built at all: a driver for the Wi-Fi
module on uSDHC3 (`CONFIG_MWIFIEX` is not set; its firmware would be
proprietary, build doc D2).

[edma-main]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma/fsl-edma-main.c
[fec]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c
[dwmac-imx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/dwmac-imx.c
[stmmac]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c
[esdhc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/mmc/host/sdhci-esdhc-imx.c
[sdhci]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/mmc/host/sdhci.c
[ci-imx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/chipidea/ci_hdrc_imx.c
[ehci-mem]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/host/ehci-mem.c
[ci-udc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/chipidea/udc.c
[isi]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/media/platform/nxp/imx8-isi/imx8-isi-video.c
[imx-drm]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/gpu/drm/imx/imx-drm-core.c
[pxp]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma/pxp/pxp_device.c
[ethosu-buf]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/staging/ethosu/ethosu_buffer.c
[rproc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/remoteproc/imx_rproc.c
[se]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/firmware/imx/se_ctrl.c
[lpuart]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/tty/serial/fsl_lpuart.c
[spi-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/spi/spi.c#L1118-L1199
[lpi2c]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/i2c/busses/i2c-imx-lpi2c.c

## How memory gets to devices on this board

### The DMA layer on the i.MX93

- **No IOMMU.** The i.MX93 has no SMMU, and no device tree node has an
  `iommus` property, so every device uses the kernel's direct mapping
  (`kernel/dma/direct.c`). There is no `dma-ranges` either, so the
  address a device gets (`dma_addr_t`) is the physical address of the
  memory. (`CONFIG_ARM_SMMU` and `CONFIG_ARM_SMMU_V3` are built in, but
  have no device.)
- **Not cache-coherent.** No node has `dma-coherent`, so for every
  device the CPU caches must be cleaned before the device reads and
  invalidated before the CPU reads what the device wrote
  ([`arch_sync_dma_for_device`, `arch_sync_dma_for_cpu`][arm64-sync]).
- **Pages are 4 KiB** (`CONFIG_ARM64_4K_PAGES`).

### The four ways drivers get DMA memory

1. **Coherent allocations**, `dma_alloc_coherent()` and relatives, for
   memory that both CPU and device use for a long time (descriptor
   rings, command buffers). [`dma_alloc_attrs`][dma-alloc-attrs] first
   tries the device's own pool, if a `no-map` `shared-dma-pool` region is
   assigned to it ([`dma_alloc_from_dev_coherent`][dev-coherent]), and
   otherwise calls [`dma_direct_alloc`][direct-alloc]. That one gets the
   pages from [`__dma_direct_alloc_pages`][direct-pages]: from a CMA
   (contiguous memory allocator) area if
   [`dma_alloc_contiguous`][alloc-contig] gives one (the device's own
   CMA area, or, for more than one page, the default CMA area), and
   otherwise from the normal page allocator (`alloc_pages_node`). Because
   the device is not coherent, the pages are cleaned from the cache and
   mapped a second time, uncached, for the CPU
   ([`arch_dma_prep_coherent`, `dma_common_contiguous_remap`][direct-remap];
   `CONFIG_DMA_DIRECT_REMAP`). Callers that may not sleep get memory from
   the atomic pools instead ([`dma_direct_use_pool`][direct-pool]).
2. **DMA pools** (`dma_pool_create`, `dma_pool_alloc`) hand out small
   pieces of memory that they get with `dma_alloc_coherent`
   ([`pool_alloc_page`][dmapool]); used for USB and eDMA descriptors.
3. **Streaming mappings**, `dma_map_single()`, `dma_map_page()`,
   `dma_map_sg()`: the driver hands the device memory that came from
   anywhere: `kmalloc`, page cache pages from the block layer, network
   packet buffers. Mapping only does the cache maintenance and returns
   the address ([`dma_direct_map_phys`][direct-map]). A bounce buffer
   (SWIOTLB) is only used if the address is beyond what the device can
   reach, which does not happen with our 2 GiB of DRAM at `0x80000000`
   and devices that can address 32 bits or more. So with streaming
   mappings, **any page of RAM can become a DMA target**.
4. **Page pools** (`net/core/page_pool.c`), used by both Ethernet
   drivers for received packets: pages from the page allocator
   ([`__page_pool_alloc_page_order`][pp-alloc]), mapped once with
   `dma_map_page_attrs` when they enter the pool
   ([`page_pool_dma_map`][pp-map], flag `PP_FLAG_DMA_MAP`) and then
   reused.

Buffers that user space shares with devices (camera frames, display
frame buffers, NPU tensors) come from the same mechanisms through
frameworks: videobuf2's [`vb2_dc_alloc`][vb2-dc] and DRM's
[`drm_gem_dma_create`][drm-gem-dma] use `dma_alloc_attrs`, and the
dma-buf heaps allocate from CMA ([`cma_heap`][cma-heap]) or the page
allocator ([`system_heap`][system-heap]).

### Reserved memory on this board

From the device tree's `/reserved-memory`, as NXP has it; since
experiment 000013, our device tree changes this (section "The ADTF split
of the DRAM"). A `reusable`
`shared-dma-pool` becomes a CMA area ([`rmem_cma_setup`][rmem-cma]);
the kernel can lend its pages to movable allocations while no device
needs them. A `no-map` `shared-dma-pool` becomes a per-device coherent
pool ([`rmem_dma_setup`][rmem-dma]) that the kernel never uses
otherwise. A driver gets its region with
[`of_reserved_mem_device_init`][of-rmem].

| Region                    | Address and size          | Kind                | Used by |
|---------------------------|---------------------------|---------------------|---------|
| `linux,cma`               | anywhere in `0x80000000`-`0xbfffffff`, 256 MiB | default CMA (`linux,cma-default`) | everyone; at `0xb0000000` in experiment 000007 |
| `ethosu_region@C0000000`  | `0xc0000000`, 256 MiB     | CMA, reusable       | Ethos-U NPU |
| `vdevbuffer@a4020000`     | `0xa4020000`, 1 MiB       | coherent pool, `no-map` | Cortex-M33 remoteproc (virtio) |
| `vdev0vring0` … `vdev1vring1` | `0xa4000000`, 4 × 32 KiB | `no-map`        | Cortex-M33 remoteproc (vrings) |
| `rsc-table@2021e000`      | `0x2021e000`, 4 KiB       | `no-map`            | Cortex-M33 remoteproc |
| `ele-reserved@a4120000`   | `0xa4120000`, 1 MiB       | coherent pool, `no-map` | EdgeLock Secure Enclave |

The device tree's 256 MiB for `linux,cma` replace `CONFIG_CMA_SIZE_MBYTES`
(32). The kernel log of experiment 000007 shows both CMA areas being
created ("created CMA memory pool at 0x00000000b0000000, size 256 MiB",
and at `0xc0000000`).

[arm64-sync]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/arch/arm64/mm/dma-mapping.c#L15-L39
[dma-alloc-attrs]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/mapping.c#L628-L660
[dev-coherent]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/coherent.c#L187
[direct-alloc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/direct.c#L203-L300
[direct-pages]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/direct.c#L119-L150
[alloc-contig]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/contiguous.c#L363-L400
[direct-remap]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/direct.c#L267-L280
[direct-pool]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/direct.c#L162-L180
[dmapool]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/mm/dmapool.c#L337-L350
[direct-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/direct.h#L83-L122
[pp-alloc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/net/core/page_pool.c#L565-L571
[pp-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/net/core/page_pool.c#L526-L540
[vb2-dc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/media/common/videobuf2/videobuf2-dma-contig.c#L195
[drm-gem-dma]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/gpu/drm/drm_gem_dma_helper.c#L134-L152
[cma-heap]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma-buf/heaps/cma_heap.c#L331
[system-heap]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma-buf/heaps/system_heap.c#L303-L315
[rmem-cma]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/contiguous.c#L469-L502
[rmem-dma]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/kernel/dma/coherent.c#L370-L410
[of-rmem]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/of/of_reserved_mem.c#L636

## Per driver

**ENET1, FEC** (`fec_main.c`)
- Descriptor rings for all queues: one coherent allocation
  ([`fec_enet_init`][fec-bd], through [`fec_dma_alloc`][fec-dma-alloc],
  which is `dma_alloc_coherent` except on ColdFire).
- TSO headers per transmit queue: coherent ([`fec_enet_alloc_queue`][fec-tso]).
- Receive buffers: a page pool per queue with `PP_FLAG_DMA_MAP`
  ([`fec_enet_create_page_pool`][fec-pp]), filled at start
  ([`fec_alloc_rxq_buffers_pp`][fec-rx]) and refilled for each received
  frame ([`fec_enet_update_cbd`][fec-refill]).
- Transmit: the packet's own memory, streaming-mapped
  ([`fec_enet_txq_submit_skb`][fec-tx], fragments in
  [`fec_enet_txq_submit_frag_skb`][fec-tx-frag]).

**ENET2, eQOS** (`dwmac-imx.c` on top of `stmmac`)
- Receive and transmit descriptor rings: coherent
  ([receive][stmmac-rx-desc], [transmit][stmmac-tx-desc]).
- Receive buffers: page pool with `PP_FLAG_DMA_MAP`
  ([`__alloc_dma_rx_desc_resources`][stmmac-pp]), filled in
  [`stmmac_init_rx_buffers`][stmmac-rx].
- Transmit: streaming mappings of the packet ([`stmmac_xmit`][stmmac-tx]).

**uSDHC 1 to 3** (`sdhci-esdhc-imx.c` on top of `sdhci.c`)
- ADMA2 descriptor table and alignment buffer: one coherent allocation
  per controller ([`sdhci_setup_host`][sdhci-adma]).
- Data: the block layer's pages (page cache, user buffers), mapped with
  `dma_map_sg` ([`sdhci_pre_dma_transfer`][sdhci-map]). A bounce buffer
  ([`kmalloc` plus `dma_map_single`][sdhci-bounce]) is only used by
  controllers that can do just one segment, which is not the case with
  ADMA2.

**USB 1 and 2** (ChipIdea, `ci_hdrc_imx.c`)
- As host (EHCI): DMA pools for queue heads and transfer descriptors,
  and a coherent periodic frame list ([`ehci_mem_init`][ehci-pools]).
  Data: the USB core maps each URB's buffer with streaming mappings
  ([`usb_hcd_map_urb_for_dma`][hcd-map]).
- As device: DMA pools for queue heads and transfer descriptors
  ([`udc_start`][udc-pools], [`add_td_to_list`][udc-td]); request
  buffers streaming-mapped ([`_hardware_enqueue`][udc-map] through
  [`usb_gadget_map_request_by_dev`][gadget-map]).

**eDMA3, eDMA4** (`fsl-edma-*.c`)
- Transfer control descriptors (TCDs): one DMA pool per channel
  ([`fsl_edma_alloc_chan_resources`][edma-pool]), allocated per transfer
  ([`fsl_edma_alloc_desc`][edma-tcd]).
- The data buffers belong to the client drivers, which map them:
  - LPUART: receive ring from `kzalloc` ([`lpuart_start_rx_dma`][lpuart-rx]),
    transmit from the UART's circular buffer
    ([`lpuart_dma_tx`][lpuart-tx]), both with `dma_map_sg`.
  - LPSPI: the SPI core maps each transfer's buffers
    ([`__spi_map_msg`][spi-msg]).
  - LPI2C: a DMA-safe copy of the message buffer if needed
    ([`i2c_get_dma_safe_msg_buf`][lpi2c-buf]), then `dma_map_single`
    ([transmit][lpi2c-tx], [receive][lpi2c-rx]).

**ISI** (camera input, `imx8-isi`)
- Frame buffers: videobuf2 with `vb2_dma_contig_memops`
  ([`mxc_isi_video_register`][isi-vb2]), i.e. `dma_alloc_attrs`, which
  takes them from the default CMA area.
- A coherent "discard" buffer per pipeline for frames without a buffer
  ([`mxc_isi_video_alloc_discard_buffers`][isi-discard]).

**LCDIF** (display, `imx-drm-core.c` with `lcdifv3`)
- Frame buffers: DRM GEM DMA objects ([driver ops][imx-drm-ops]), i.e.
  `dma_alloc_wc` ([`drm_gem_dma_create`][drm-gem-dma]), so from CMA.

**PXP** (`pxp_device.c`)
- Buffers that user space requests: coherent
  ([`pxp_alloc_dma_buffer`][pxp-alloc]).

**Ethos-U65 NPU** (`drivers/staging/ethosu`)
- The device gets the `ethosu_region` CMA area at probe
  ([`ethosu_dev_init`][ethosu-rmem]); its buffers are then coherent
  allocations from that area ([`ethosu_buffer_create`][ethosu-alloc]).
  The device tree links the NPU to the Cortex-M33 (`fsl,cm33-proc`).

**Cortex-M33** (`imx_rproc.c`)
- The vrings, resource table and `vdevbuffer` are reserved regions
  ([`imx_rproc_prepare`][rproc-carveout]), mapped write-combined for the
  CPU ([`imx_rproc_mem_alloc`][rproc-map]). The virtio devices' buffers
  come from `vdevbuffer` as a per-device coherent pool
  ([`rproc_add_virtio_dev`][rproc-vdev]).

**EdgeLock Secure Enclave** (`se_ctrl.c`)
- Gets `ele-reserved` as its coherent pool at probe
  ([`se_if_probe`][se-rmem]), and makes coherent allocations from it for
  shared buffers ([`init_se_shared_mem`][se-shared]), firmware images
  ([`se_load_firmware`][se-fw], [probe][se-imem]).

[fec-bd]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L4992-L4996
[fec-dma-alloc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L401-L406
[fec-tso]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L4006-L4008
[fec-pp]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L471-L488
[fec-rx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L4061-L4070
[fec-refill]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L1757
[fec-tx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L647
[fec-tx-frag]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/freescale/fec_main.c#L570
[stmmac-rx-desc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c#L2083-L2098
[stmmac-tx-desc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c#L2183-L2184
[stmmac-pp]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c#L2056-L2070
[stmmac-rx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c#L1473
[stmmac-tx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/net/ethernet/stmicro/stmmac/stmmac_main.c#L4676-L4677
[sdhci-adma]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/mmc/host/sdhci.c#L4392-L4394
[sdhci-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/mmc/host/sdhci.c#L694-L696
[sdhci-bounce]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/mmc/host/sdhci.c#L4217-L4233
[ehci-pools]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/host/ehci-mem.c#L143-L190
[hcd-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/core/hcd.c#L1388-L1508
[udc-pools]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/chipidea/udc.c#L2296-L2306
[udc-td]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/chipidea/udc.c#L369
[udc-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/chipidea/udc.c#L697
[gadget-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/usb/gadget/udc/core.c#L903-L947
[edma-pool]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma/fsl-edma-common.c#L1070
[edma-tcd]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma/fsl-edma-common.c#L599
[lpuart-rx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/tty/serial/fsl_lpuart.c#L1372-L1378
[lpuart-tx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/tty/serial/fsl_lpuart.c#L494
[spi-msg]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/spi/spi.c#L1251-L1262
[lpi2c-buf]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/i2c/busses/i2c-imx-lpi2c.c#L1074
[lpi2c-tx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/i2c/busses/i2c-imx-lpi2c.c#L836
[lpi2c-rx]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/i2c/busses/i2c-imx-lpi2c.c#L891
[isi-vb2]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/media/platform/nxp/imx8-isi/imx8-isi-video.c#L1509
[isi-discard]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/media/platform/nxp/imx8-isi/imx8-isi-video.c#L768
[imx-drm-ops]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/gpu/drm/imx/imx-drm-core.c#L85
[pxp-alloc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/dma/pxp/pxp_device.c#L221
[ethosu-rmem]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/staging/ethosu/ethosu_device.c#L354
[ethosu-alloc]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/staging/ethosu/ethosu_buffer.c#L242
[rproc-carveout]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/remoteproc/imx_rproc.c#L706
[rproc-map]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/remoteproc/imx_rproc.c#L608
[rproc-vdev]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/remoteproc/remoteproc_virtio.c#L393-L410
[se-rmem]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/firmware/imx/se_ctrl.c#L2606
[se-shared]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/firmware/imx/se_ctrl.c#L1291
[se-fw]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/firmware/imx/se_ctrl.c#L1080
[se-imem]: https://github.com/nxp-imx/linux-imx/blob/6e694eda40/drivers/firmware/imx/se_ctrl.c#L2660

## What this means for protecting the cafe page

- Most DMA memory is not in a fixed place: coherent allocations come
  from CMA areas or the page allocator, and streaming mappings and page
  pools hand devices ordinary pages from anywhere in RAM. Only the
  `no-map` regions (M33 and Secure Enclave) and the `ethosu_region` are
  fixed.
- The cafe page comes from the page allocator too (`alloc_pages`, order
  9, at `0x85c00000` in experiment 000010), but our code never maps it
  for a device. So a TRDC rule that lets no DMA master write it should
  not break any driver, as long as the page stays allocated.
- The DMA masters have TRDC domains of their own, separate from the
  Cortex-A55 (DID3), and each of them may access all 2 GiB of DRAM
  (section "TRDC domains of the DMA masters").

[trdc-table]: https://github.com/nxp-imx/imx-atf/blob/af9eb2c17/plat/imx/imx93/trdc_config.h#L391-L405

## On the running board

Checked in experiment 000011 on the image of experiment 000010, which
has the full output (resolves Q1).

- 72 platform devices have a driver. All devices with DMA in the table
  above are bound: both eDMA engines (`fsl-edma`), both Ethernets
  (`fec` as `eth0`, `imx-dwmac` as `eth1`), all three uSDHC
  (`sdhci-esdhc-imx`), both USB controllers (`imx_usb`, `ci_hdrc`), ISI
  (`mxc-isi`), PXP (`imx-pxp-v3`), LCDIF (`imx-lcdifv3`, `imx-drm`),
  Ethos-U (`ethosu`), the M33 (`imx-rproc`) and the Secure Enclave
  (`fsl-se`). Also bound: LPUART, LPSPI and LPI2C, which use the eDMA
  engines.
- Without a driver: the SAI, MQS and FlexCAN (modules, not in the
  image), OP-TEE (`firmware:optee`, not built), buses and syscons, and
  four regulators whose probe is deferred because their supplier, the
  `adp5585` I/O expander at I2C `2-0034`, does not answer. The Wi-Fi
  module on uSDHC3 (`mmc2:0001`) has no driver.
- USB1 runs as a USB device (the ChipIdea device controller's DMA pools
  have 16 queue heads in use) and USB2 as an EHCI host (EHCI's pools).
  Each eDMA engine has four TCD pools, one per channel a client has
  requested, all empty at that moment.
- 1656 KiB of the 512 MiB in the two CMA areas were in use (`CmaFree` in
  `/proc/meminfo`). The use per area is not visible, because
  `CONFIG_CMA_DEBUGFS` is not set.
- SWIOTLB has 2 MiB, and one slot had been used once since boot
  (`io_tlb_used_hiwater` 1, Q3).
- The Secure Enclave and the Ethos-U got their reserved regions ("assigned
  reserved memory node" in the kernel log). The M33's `vdevbuffer` was not
  assigned, because the M33 was not started, so no virtio device exists.

## TRDC domains of the DMA masters

A bus master's accesses get a domain ID (DID) from a domain assignment
controller (MDAC) in front of it, set by the master domain assignment
(MDA) register of that MDAC in a TRDC. Resolves Q2, with the gaps in Q4
and Q5.

- Which master is behind which MDAC: "Table 104. TRDC MDAC
  Configuration" of the i.MX93 Reference Manual, as transcribed in
  [`specs/nxp/imx93/src/system.soc`][sockeye-table] of the `sockeye`
  submodule. Which TRDC each MDAC belongs to:
  [`interconnect.soc`][sockeye-mgr] there.
- The DIDs: the MDA registers in
  [`dumps/configs/default.csv`][sockeye-dump], a dump of all TRDC
  registers taken on an FRDM-IMX93 running NXP's Linux BSP 6.12.49 with
  OP-TEE (`dumps/README.md`). This is not our software, but in our TF-A,
  `trdc_config()` only writes the MDA registers of the M33 (DID2) and
  the MTR (DID1), which match the dump. The others are not written by
  TF-A at all; who sets them is not known (Q5). Field layout: DID in bits
  3:0; `SA` and `PA` in bits 7:6 and 5:4 (`1x` keeps the master's own
  security or privilege, `00` forces secure or user, `01` forces
  non-secure or privileged, as modelled in
  [`trdc_dac.soc`][sockeye-dac]).

| Master        | MDAC  | TRDC (base)              | MDA value  | DID | Security        |
|---------------|-------|--------------------------|------------|-----|-----------------|
| Cortex-M33    | a1    | AONMIX `0x44270000`      | `80008002` | 2   | see DFMT0       |
| eDMA3         | a2    | AONMIX                   | `a0000067` | 7   | forced non-secure |
| MTR (FBX, main) | a3, a4 | AONMIX                | `a00000a1` | 1   | master's own    |
| DAP (AHB-AP)  | w2    | WAKEUPMIX `0x42460000`   | `a00000a9` | 9   | master's own    |
| CoreSight ETR | w3    | WAKEUPMIX                | `a00000a8` | 8   | master's own    |
| eDMA4         | w4    | WAKEUPMIX                | `a0000067` | 7   | forced non-secure |
| uSDHC1        | m0    | MEGAMIX `0x42810000`     | `a0000065` | 5   | forced non-secure |
| uSDHC2        | m1    | MEGAMIX                  | `a0000066` | 6   | forced non-secure |
| Test port     | m2    | MEGAMIX                  | `a00000a8` | 8   | master's own    |
| uSDHC3        | m3    | MEGAMIX                  | `a000006a` | 10  | forced non-secure |
| ENET1 (FEC), 2 ports | m4, m5 | MEGAMIX          | `a000006a` | 10  | forced non-secure |
| ENET2 (eQOS)  | m6    | MEGAMIX                  | `a000006a` | 10  | forced non-secure |
| Cortex-A55 (read, write) | n0 | NICMIX `0x49010000` | `80008003` | 3 | see DFMT0       |
| Ethos-U65 (2 ports) | n1, n2 | NICMIX            | `a000006a` | 10  | forced non-secure |
| USB1          | h0    | HSIOMIX `0x4c030000`     | `a000006b` | 11  | forced non-secure |
| USB2          | h1    | HSIOMIX                  | `a000006a` | 10  | forced non-secure |
| ISI, PXP, LCDIF | c0 to c3 | MEDIAMIX            | not dumped | ?   | ?               |

- This matches the comments in TF-A's [DRAM region table][trdc-table]
  (uSDHC1 DID5, uSDHC2 DID6, eDMA DID7, CoreSight and test port DID8,
  DAP DID9, "SoC masters" DID10, USB DID11), and tells what "SoC masters"
  are: uSDHC3, both Ethernets, the NPU and USB2. USB1 alone has DID11.
- The MEDIAMIX TRDC could not be read in the dump ("accessing the
  MEDIAMIX ... still results in an abort", `dumps/README.md`), so the
  DIDs of ISI, PXP and LCDIF are not known (Q4).
- So the DRAM accesses of almost all DMA masters are checked by the
  NICMIX TRDC's MRC0 under DIDs 5, 6, 7, 10 and 11, and each of these
  DIDs has one region with all DRAM (experiment 000010 printed only the
  A55's region, DID3).

[sockeye-table]: https://gitlab.inf.ethz.ch/project-opensockeye/sockeye/-/blob/1944db4a/specs/nxp/imx93/src/system.soc#L112-L153
[sockeye-mgr]: https://gitlab.inf.ethz.ch/project-opensockeye/sockeye/-/blob/1944db4a/specs/nxp/imx93/src/interconnect.soc
[sockeye-dump]: https://gitlab.inf.ethz.ch/project-opensockeye/sockeye/-/blob/1944db4a/specs/nxp/imx93/dumps/configs/default.csv#L40-L42
[sockeye-dac]: https://gitlab.inf.ethz.ch/project-opensockeye/sockeye/-/blob/1944db4a/specs/nxp/imx93/src/trdc_dac.soc#L82-L96

## The ADTF split of the DRAM

Since experiments 000013 and 000014 (imx-atf `bf07c750f`, linux
`1cd45b3b1`), TF-A can split the DRAM in the NICMIX TRDC, and Linux gives
all DMA of the main DMA masters to one pool inside the region that the
devices may access.

| Range                     | A55 (DID3)  | DMA masters (DID5, 6, 7, 10, 11) | Used for |
|---------------------------|-------------|----------------------------------|----------|
| `0x80000000-0x95ffffff`   | yes         | no                               | Linux    |
| `0x96000000-0x97ffffff`   | secure only | no                               | TF-A, `no-map` in Linux |
| `0x98000000-0xbfffffff`   | yes         | no                               | Linux    |
| `0xc0000000-0xffffffff`   | yes         | yes                              | Ethos-U CMA area (`0xc0000000`), default CMA area (moved to `0xd0000000`), restricted DMA pool (`0xe0000000`, 512 MiB), and U-Boot during boot |

- TF-A: `ADTF_TRDC_DRAM_SPLIT` (1 = split, 0 = NXP's original table) in
  `plat/imx/imx93/platform.mk`, set by `meta-adtf`'s `imx93-frdm`
  fragment; the table is in `plat/imx/imx93/trdc_config.h`. Domains 0, 1,
  2, 8 and 9 (Secure Enclave, MTR, M33, CoreSight and test port, DAP) keep
  all of the DRAM. Accesses that hit no region are denied (Reference
  Manual, TRDC chapter, "Memory region access evaluation").
- Linux: `CONFIG_DMA_RESTRICTED_POOL=y`, and in
  `imx93-11x11-frdm.dts` a `restricted-dma-pool` that `usdhc1` to
  `usdhc3`, `fec`, `eqos`, `usbotg1`, `usbotg2`, `edma1` and `edma2`
  refer to with `memory-region`. For these devices, the DMA core takes
  coherent allocations from the pool
  ([`__dma_direct_alloc_pages`][direct-pages] calls
  `dma_direct_alloc_swiotlb`, and [`dma_direct_use_pool`][direct-pool]
  skips the atomic pools) and bounces every streaming mapping through it
  (SWIOTLB), whatever memory the driver passes. So no driver had to be
  changed for this: the SD card driver's buffers, for example, are
  copied in and out of the pool (`0xe5ce0000` and `0xeb7b1000` in the
  experiments). The cost is one copy per transfer; reading 64 MiB from
  the SD card took 1.6 s either way.
- The cafe page comes from the page allocator, which never hands out
  pool or CMA memory for it (the pool is reserved, CMA only serves
  movable allocations), so it ends up in a Linux-only range
  (`0x88a00000`, `0x88200000`).
- Test switch: `adtf_buggy` in `sdhci-esdhc-imx`
  (`/sys/module/sdhci_esdhc_imx/parameters/adtf_buggy`) sends the DMA of
  reads to the cafe page. With the original table, the SD controller
  overwrote it (experiment 000013); with the split, each such DMA ended
  in an ADMA error and the page stayed unchanged (experiment 000014).
  `adtf-sd-test` in the image runs these tests.

Not covered: the MEDIAMIX masters (ISI, PXP, LCDIF), whose DIDs are not
known (Q4), have no restricted pool; if they use one of the restricted
DIDs, their DMA outside the shared region fails. The NPU (DID10) uses its
own CMA area, which is in the shared region.

## Open questions

Q3. What used a SWIOTLB bounce buffer (experiment 000011)? None of our
devices should need one with 2 GiB of DRAM below 4 GiB.

Q4. Which DIDs do ISI, PXP and LCDIF (MEDIAMIX MDACs c0 to c3) get? The
MEDIAMIX TRDC could not be read in the sockeye dump.

Q5. Who writes the MDA registers that our TF-A does not write (MEGAMIX,
HSIOMIX, the eDMAs), and do they have the dumped values on our board
too? TF-A could print them, like the TRDC summary of experiment 000010.

Q6. Do the MEDIAMIX masters (Q4) and the Ethernets still work with the
split? Not tested: they were idle in experiment 000014 (no camera, no
display, no Ethernet cable; `eth0` came up without carrier).
