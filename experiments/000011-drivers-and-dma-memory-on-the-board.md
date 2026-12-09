# Experiment 000011: Which drivers bind, and DMA memory in use, on the board

Commit: e955336

No build and no reboot: the board was still running the image of
experiment 000010 (kernel `6.18.37-2.1.0-g8612ef3626bc`, up 1 h 16 min,
root logged in). The agent started `tools/frdm-imx93/console_log.py`
(log `~/board-logs/console-20261209-171513.log`) and typed shell
commands with `console_send.py`, each output preceded by an
`echo ===name===` marker. Purpose: answer Q1 of
`doc/linux-dma-page-alloc.md`.

## Platform devices with a driver (72)

`for d in /sys/bus/platform/devices/*; do [ -L $d/driver ] && ...`
(device, driver):

```
B 42000000.dma-controller fsl-edma
B 42440000.mailbox imx_mu
B 42490000.watchdog imx7ulp-wdt
B 424e0000.pwm imx7ulp-tpm-pwm
B 424f0000.pwm imx7ulp-tpm-pwm
B 42530000.i2c imx-lpi2c
B 42550000.spi fsl_lpspi
B 42590000.serial fsl-lpuart
B 42850000.mmc sdhci-esdhc-imx
B 42860000.mmc sdhci-esdhc-imx
B 42890000.ethernet fec
B 428a0000.ethernet imx-dwmac
B 428b0000.mmc sdhci-esdhc-imx
B 43810000.gpio gpio-vf610
B 43820000.gpio gpio-vf610
B 43830000.gpio gpio-vf610
B 44000000.dma-controller fsl-edma
B 44230000.mailbox imx_mu
B 44340000.i2c imx-lpi2c
B 44350000.i2c imx-lpi2c
B 44380000.serial fsl-lpuart
B 443c0000.pinctrl imx93-pinctrl
B 44440000.bbnsm:pwrkey bbnsm_pwrkey
B 44440000.bbnsm:rtc bbnsm_rtc
B 44450000.clock-controller imx93-ccm
B 44460000.system-controller imx93_src
B 44461800.power-domain imx93_power_domain
B 44462400.power-domain imx93_power_domain
B 44482000.tmu qoriq_thermal
B 44530000.adc imx93-adc
B 47400000.gpio gpio-vf610
B 47510000.efuse imx_ele_ocotp
B 47520000.mailbox imx_mu
B 4ac10000.system-controller imx93-blk-ctrl
B 4ac10000.system-controller:dphy-rx dw-dphy-rx
B 4ae00000.csi dwc-mipi-csi2
B 4ae20000.epxp imx-pxp-v3
B 4ae30000.lcd-controller imx-lcdifv3
B 4ae40000.isi mxc-isi
B 4c100000.usb imx_usb
B 4c100200.usbmisc usbmisc_imx
B 4c200000.usb imx_usb
B 4c200200.usbmisc usbmisc_imx
B 4e300dc0.ddr-pmu imx9-ddr-pmu
B alarmtimer.0.auto alarmtimer
B ci_hdrc.0 ci_hdrc
B ci_hdrc.1 ci_hdrc
B display-subsystem imx-drm
B ethosu ethosu
B imx-lcdifv3-crtc.0 imx-lcdifv3-crtc
B imx9-soc imx9-soc
B imx93-lpm imx93-lpm
B ldb-display-controller imx93-ldb
B ldb-phy imx8mp-lvds-phy
B pmu armv8-pmu
B psci psci-cpuidle-domain
B regulator-adc-vref reg-fixed-voltage
...  (7 more fixed regulators, all reg-fixed-voltage)
B remoteproc-cm33 imx-rproc
B reset-gpio.0 reset-gpio
B secure-enclave fsl-se
B serial8250 serial8250
B sw-keys gpio-keys
B usbphynop1 usb_phy_generic
B usbphynop2 usb_phy_generic
B usdhc3_pwrseq pwrseq_simple
```

## Platform devices without a driver, and deferred probes

```
U 42000000.bus
U 42420000.syscon
U 425b0000.can
U 42800000.bus
U 44000000.bus
U 44210000.syscon
U 44290000.timer
U 443b0000.sai
U 44440000.bbnsm
U 44480000.clock-controller
U 4e010000.blk-ctrl
U 4e300000.memory-controller
U firmware:optee
U mqs1
U regulator-avdd
U regulator-dvdd
U regulator-hmisc-vddio
U regulator-vddo
U soc@0
U sound-mqs
U timer
```

`/sys/kernel/debug/devices_deferred`:

```
regulator-hmisc-vddio	platform: supplier 2-0034 not ready
regulator-dvdd	platform: supplier 2-0034 not ready
regulator-vddo	platform: supplier 2-0034 not ready
regulator-avdd	platform: supplier 2-0034 not ready
```

(`2-0034` is the `adp5585` I/O expander, which does not answer.)

## Other buses and network interfaces

```
i2c 0-0020 pca953x
i2c 0-0033 dummy
i2c 0-004c it6263-nxp
i2c 1-0022 pca953x
i2c 1-0025 nxp-pca9450
i2c 2-0034 -
i2c 2-003c -
i2c 2-0050 tcpci
i2c 2-0053 -
spi spi2.0 spidev
mmc mmc0:0001 mmcblk
mmc mmc1:0001 mmcblk
mmc mmc2:0001 -
sdio mmc2:0001:1 -
usb 1-0:1.0 hub
usb usb1 usb
eth0  eth1  lo
/sys/class/net/eth0 fec
/sys/class/net/eth1 imx-dwmac
```

`0-004c`, the LVDS-to-HDMI bridge, is bound to NXP's own driver
`drivers/gpu/drm/bridge/it6263.c` (`CONFIG_DRM_ITE_IT6263_NXP=y`), not
the upstream `ite-it6263.c`. `mmc0` and `mmc1` are the eMMC and an SD
card; `mmc2`, the Wi-Fi module on uSDHC3, has no driver.

## DMA memory in use

```
CmaTotal:         524288 kB
CmaFree:          522632 kB
```

So 1656 KiB of the two CMA areas (`linux,cma` and `ethosu_region`, 256
MiB each) were in use. `/sys/kernel/debug/cma/` does not exist
(`CONFIG_CMA_DEBUGFS` is not set), so the use per area is not known.

DMA pools (`/sys/bus/platform/devices/*/pools`; columns: name, blocks in
use, blocks in total, block size, pages):

```
42000000.dma-controller: tcd_pool 0 0 32 0   (4 pools)
44000000.dma-controller: tcd_pool 0 0 32 0   (4 pools)
4c100000.usb: ci_hw_td    0    0   64  0
4c100000.usb: ci_hw_qh   16   64   64  1
4c200000.usb: ehci_sitd   0    0   96  0
4c200000.usb: ehci_itd    0    0  192  0
4c200000.usb: ehci_qh     1   42   96  1
4c200000.usb: ehci_qtd    1   42   96  1
4c200000.usb: buffer-2048 0    0 2048  0
4c200000.usb: buffer-512  0    0  512  0
4c200000.usb: buffer-128  0    0  128  0
```

So USB1 (`4c100000`) runs as a USB device (ChipIdea device controller
pools) and USB2 (`4c200000`) as an EHCI host. Each eDMA engine has four
TCD pools (one per channel that a client has requested), all empty.

SWIOTLB (`/sys/kernel/debug/swiotlb/`): `io_tlb_nslabs` 1024 (2 MiB,
"SWIOTLB bounce buffer size adjusted to 2MB" in the kernel log),
`io_tlb_used` 0, `io_tlb_used_hiwater` 1. So something used a bounce
buffer slot at least once since boot.

Kernel log (`dmesg | grep -i -E "cma|swiotlb|..."`), shortened:

```
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000b0000000, size 256 MiB
[    0.000000] Reserved memory: created CMA memory pool at 0x00000000c0000000, size 256 MiB
[    0.000000] Reserved memory: created DMA memory pool at 0x00000000a4020000, size 1 MiB
[    0.000000] Reserved memory: created DMA memory pool at 0x00000000a4120000, size 1 MiB
[    0.000000] software IO TLB: SWIOTLB bounce buffer size adjusted to 2MB
[    0.179051] Memory: 1482924K/2097152K available (22528K kernel code, 1694K rwdata, 8308K rodata, 2112K init, 687K bss, 86292K reserved, 524288K cma-reserved)
[    0.267568] DMA: preallocated 256 KiB GFP_KERNEL|GFP_DMA pool for atomic allocations
[    1.548411] fsl-se secure-enclave: assigned reserved memory node ele-reserved@a4120000
[    1.602419] ethosu ethosu: assigned reserved memory node ethosu_region@C0000000
```

`/proc/iomem` (RAM part):

```
80000000-a3ffffff : System RAM
  80400000-8223ffff : Kernel code
  82240000-8244ffff : reserved
  82450000-826bffff : Kernel data
  83800000-83dc9fff : reserved
  8ffee000-8fffdfff : reserved
a4000000-a421ffff : reserved
a4220000-ffffffff : System RAM
  b0000000-bfffffff : reserved
  c0000000-cfffffff : reserved
  fd600000-ff9fffff : reserved
  ...  (more small reserved ranges up to ffffffff)
```

`83800000-83dc9fff` is the RAM disk and `8ffee000-8fffdfff` the device
tree, where U-Boot put them (experiment 000007).

Two commands failed and were rerun or dropped: `head -30` (BusyBox's
`head` only takes `-n 30`), and reading `/sys/kernel/debug/cma/*`
(missing, because `CONFIG_CMA_DEBUGFS` is not set).
