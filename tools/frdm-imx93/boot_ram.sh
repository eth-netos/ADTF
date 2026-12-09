#!/bin/bash
# Boots a built image from RAM on the FRDM i.MX93 board over USB (P2) with
# uuu: the boot container (SPL, TF-A, U-Boot) through the boot ROM's
# serial downloader, then the kernel, device tree and RAM disk through
# U-Boot's fastboot. The board must be waiting in the serial downloader
# (SW1 = 0001, freshly powered on). See D2 in
# doc/running-images-on-imx93-frdm-board.md.
#
# Usage: boot_ram.sh [--dry-run] [DEPLOY_DIR_IMAGE]
# --dry-run prints the uuu script instead of running it.
# UUU_TIMEOUT (seconds, default 30) is how long uuu waits for the board.

set -euo pipefail

dry_run=false
if [[ "${1:-}" == "--dry-run" ]]; then
    dry_run=true
    shift
fi
default_deploy="$HOME/yocto-builds/imx93-frdm/build/tmp/deploy/images"
default_deploy+="/imx93-11x11-lpddr4x-frdm"
deploy="${1:-$default_deploy}"
deploy="$(realpath "$deploy")"

boot="$deploy/imx-boot"
kernel="$deploy/Image"
dtb="$deploy/imx93-11x11-frdm.dtb"
ramdisk="$deploy/core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs"
ramdisk+=".cpio.gz.u-boot"

for f in "$boot" "$kernel" "$dtb" "$ramdisk"; do
    if [[ ! -e "$f" ]]; then
        echo "boot_ram.sh: missing $f" >&2
        exit 1
    fi
done

# ${loadaddr}, ${fdt_addr} and ${initrd_addr} are expanded by U-Boot, from
# its default environment (0x80400000, 0x83000000, 0x83800000).
script="$(cat <<EOF
uuu_version 1.5.0
SDPS: boot -f $boot
FB: ucmd setenv fastboot_buffer \${loadaddr}
FB: download -f $kernel
FB: ucmd setenv fastboot_buffer \${fdt_addr}
FB: download -f $dtb
FB: ucmd setenv fastboot_buffer \${initrd_addr}
FB: download -f $ramdisk
FB: ucmd setenv bootargs console=ttyLP0,115200 earlycon rdinit=/sbin/init
FB: acmd booti \${loadaddr} \${initrd_addr} \${fdt_addr}
EOF
)"

if $dry_run; then
    echo "$script"
    exit 0
fi

script_file="$(mktemp --suffix=.uuu)"
trap 'rm -f "$script_file"' EXIT
echo "$script" > "$script_file"
uuu -t "${UUU_TIMEOUT:-30}" "$script_file"
