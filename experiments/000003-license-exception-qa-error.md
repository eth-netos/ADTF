# Experiment 000003: Packaging works, but the image fails the license-exception QA check

Commit: 86dcf9b

Ran steps 4 and 8 of the "Build procedure" in
`doc/building/building_imx93_images.md`, with the log written to
`$BUILDDIR/build-core-image-minimal-000003.log`. It failed after 18min.

`do_package` of `imx-boot-firmware-files` and `firmware-ele-imx` now
succeeds (no more `-src` package). The image was assembled
(`core-image-minimal-...rootfs-20261202164240.wic.gz` and `imx-boot-...`
are in `tmp/deploy/images/imx93-11x11-lpddr4x-frdm/`), but
`do_populate_lic_deploy` of the image failed: the `license-exception` QA
check, which is in OE-core's default `ERROR_QA`, reports every package that
gets into the image only through `INCOMPATIBLE_LICENSE_EXCEPTIONS`.

Output of `grep -e 'ERROR' -C3 build-core-image-minimal-000003.log`
(shortened):

```
NOTE: recipe core-image-minimal-1.0-r0: task do_populate_lic_deploy: Started
ERROR: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including firmware-ele-imx with incompatible license(s) Proprietary into the image, because it has been allowed by exception list. [license-exception]
ERROR: core-image-minimal-1.0-r0 do_populate_lic_deploy: QA Issue: Including imx-boot-firmware-files with incompatible license(s) Proprietary into the image, because it has been allowed by exception list. [license-exception]
ERROR: core-image-minimal-1.0-r0 do_populate_lic_deploy: Fatal QA errors were found, failing task.
...
NOTE: Tasks Summary: Attempted 4093 tasks of which 3551 didn't need to be rerun and 1 failed.

Summary: 1 task failed:
  /home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-core/images/core-image-minimal.bb:do_populate_lic_deploy
Summary: There were 3 ERROR messages, returning a non-zero exit code.
```

There were no warnings.
