# Experiment 000004: First successful build

Commit: c878dc3

Ran steps 4 and 8 of the "Build procedure" in
`doc/building/building_imx93_images.md`, with the log written to
`$BUILDDIR/build-core-image-minimal-000004.log`. It succeeded after 30s,
because everything but the image's license tasks came from the sstate
cache of experiment 000003.

The two `license-exception` QA issues of experiment 000003 are now
warnings:

```
Sstate summary: Wanted 161 Local 160 Mirrors 0 Missed 1 Current 1910 (99% match, 99% complete)
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible license(s) Proprietary into the image, because it has been allowed by exception list. [license-exception]
WARNING: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible license(s) Proprietary into the image, because it has been allowed by exception list. [license-exception]
NOTE: Tasks Summary: Attempted 4097 tasks of which 4092 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
```

Results in `tmp/deploy/images/imx93-11x11-lpddr4x-frdm/`:

- `core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs.wic.gz` (23 MB) and
  its `.wic.bmap`. Both were written by experiment 000003 (rootfs
  timestamp `20261202164240`) and reused from sstate here. Note that the
  image is `.wic.gz`, not `.wic.zst` as the build procedure says.
- `imx-boot` -> `imx-boot-imx93-11x11-lpddr4x-frdm-sd.bin-flash_singleboot`
  (1.6 MB).

Step 9 (license review) lists only the two allowed packages:

```
RECIPE NAME: firmware-ele-imx
VERSION: 2.0.7
LICENSE: Proprietary
--

RECIPE NAME: imx-boot-firmware-files
VERSION: 8.33
LICENSE: Proprietary
```
