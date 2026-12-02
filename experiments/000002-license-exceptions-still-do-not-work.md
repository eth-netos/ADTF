# Experiment 000002: License exceptions still don't work

Commit: b55b985226

Manually re-ran step 8 of the "Build procedure" in `doc/building/building_imx93_images.md`. It failed after 7min.

Output of `grep -e 'ERROR' -C5 build-core-image-minimal-000002.log > ~/repos/ADTF-feat1/experiments/000002-license-exceptions-still-do-not-work.md`:

```
NOTE: Running task 2775 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-devtools/expect/expect_5.45.4.bb:do_compile_ptest_base)
NOTE: recipe busybox-1.37.0-r0: task do_install_ptest_base: Succeeded
NOTE: Running task 2776 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-core/busybox/busybox_1.37.0.bb:do_package)
NOTE: recipe bc-1.08.2-r0: task do_compile: Started
NOTE: recipe expect-5.45.4-r0: task do_compile_ptest_base: Started
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-src from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
NOTE: recipe expect-5.45.4-r0: task do_compile_ptest_base: Succeeded
NOTE: Running task 2777 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-core/busybox/busybox_1.37.0.bb:do_populate_sysroot)
ERROR: imx-boot-firmware-files-8.33-r0 do_package: Fatal QA errors were found, failing task.
ERROR: Logfile of failure stored in: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/imx-boot-firmware-files/8.33/temp/log.do_package.1970568
NOTE: recipe imx-boot-firmware-files-8.33-r0: task do_package: Failed
ERROR: Task (/home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/imx-boot-firmware-files_8.33.bb:do_package) failed with exit code '1'
NOTE: Running task 2778 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-devtools/expect/expect_5.45.4.bb:do_install)
NOTE: recipe busybox-1.37.0-r0: task do_package: Started
NOTE: recipe expect-5.45.4-r0: task do_install: Started
NOTE: recipe busybox-1.37.0-r0: task do_populate_sysroot: Started
NOTE: recipe expect-5.45.4-r0: task do_install: Succeeded
--
NOTE: Tasks Summary: Attempted 2778 tasks of which 2641 didn't need to be rerun and 1 failed.

Summary: 1 task failed:
  /home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/imx-boot-firmware-files_8.33.bb:do_package
    log: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/imx-boot-firmware-files/8.33/temp/log.do_package.1970568
Summary: There were 2 ERROR messages, returning a non-zero exit code.
```
