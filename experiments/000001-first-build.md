# Experiment 000001: First build attempt

Commit: 2496e5f08c

Manually ran steps 1-7 of the "Build procedure" in `doc/building/building_imx93_images.md`. They all completed fairly quickly.

Then ran step 8 (the actual build). It failed after 51min. The issue seems to be that the license exceptions for the two proprietary packages that we accept (`imx-boot-firmware-files` and `firmware-ele-imx`) are not picked up.

Output of `grep -e 'ERROR' -C5 build-core-image-minimal.log`:

```
NOTE: Running task 3415 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/openembedded-core/meta/recipes-support/bash-completion/bash-completion_2.17.0.bb:do_create_package_spdx)
NOTE: recipe xz-5.8.2-r0: task do_create_package_spdx: Started
NOTE: recipe bash-completion-2.17.0-r0: task do_create_package_spdx: Started
NOTE: recipe bash-completion-2.17.0-r0: task do_create_package_spdx: Succeeded
NOTE: Running task 3416 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/u-boot/u-boot-imx_2026.04.bb:do_create_package_spdx)
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-src from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-dbg from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-staticdev from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-dev from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-doc from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: QA Issue: Excluding imx-boot-firmware-files-locale from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: imx-boot-firmware-files-8.33-r0 do_package: Fatal QA errors were found, failing task.
ERROR: Logfile of failure stored in: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/imx-boot-firmware-files/8.33/temp/log.do_package.1699761
NOTE: recipe imx-boot-firmware-files-8.33-r0: task do_package: Failed
ERROR: Task (/home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/imx-boot-firmware-files_8.33.bb:do_package) failed with exit code '1'
NOTE: Running task 3417 of 4097 (/home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/firmware-ele-imx_2.0.7.bb:do_package)
NOTE: recipe u-boot-imx-2026.04-r0: task do_create_package_spdx: Started
NOTE: recipe xz-5.8.2-r0: task do_create_package_spdx: Succeeded
NOTE: recipe libpcre2-10.47-r0: task do_package: Succeeded
NOTE: recipe u-boot-imx-2026.04-r0: task do_create_package_spdx: Succeeded
NOTE: recipe firmware-ele-imx-2.0.7-r0: task do_package: Started
NOTE: recipe sed-4.10-r0: task do_package: Succeeded
NOTE: recipe openssl-3.5.7-r0: task do_create_spdx: Succeeded
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-src from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-dbg from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-staticdev from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-dev from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-doc from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: QA Issue: Excluding firmware-ele-imx-locale from packaging as it has incompatible license(s): ['Proprietary'] [incompatible-license]
ERROR: firmware-ele-imx-2.0.7-r0 do_package: Fatal QA errors were found, failing task.
ERROR: Logfile of failure stored in: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/firmware-ele-imx/2.0.7/temp/log.do_package.1707963
NOTE: recipe firmware-ele-imx-2.0.7-r0: task do_package: Failed
ERROR: Task (/home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/firmware-ele-imx_2.0.7.bb:do_package) failed with exit code '1'
NOTE: recipe tcl8-8.6.17-r0: task do_package: Succeeded
NOTE: recipe util-linux-2.41.3-r0: task do_package: Succeeded
NOTE: recipe coreutils-9.10-r0: task do_package: Succeeded
NOTE: recipe perl-5.42.0-r0: task do_compile: Succeeded
NOTE: recipe glibc-locale-2.43+git-r0: task do_package: Succeeded
--
  /home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/imx-boot-firmware-files_8.33.bb:do_package
    log: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/imx-boot-firmware-files/8.33/temp/log.do_package.1699761
  /home/ubuntu/yocto-builds/imx93-frdm/layers/meta-freescale/recipes-bsp/firmware-imx/firmware-ele-imx_2.0.7.bb:do_package
    log: /home/ubuntu/yocto-builds/imx93-frdm/build/tmp/work/imx93_11x11_lpddr4x_frdm-poky-linux/firmware-ele-imx/2.0.7/temp/log.do_package.1707963
Summary: There was 1 WARNING message.
Summary: There were 14 ERROR messages, returning a non-zero exit code.
```
