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

# uuu looks up the files of a script relative to the script's directory,
# and refuses file names without an extension (such as imx-boot and
# Image). So the script goes into a directory of its own, next to links
# with extensions that point to the files.
# ${loadaddr}, ${fdt_addr} and ${initrd_addr} are expanded by U-Boot, from
# its default environment (0x80400000, 0x83000000, 0x83800000).
script='uuu_version 1.5.0
SDPS: boot -f imx-boot.bin
FB: ucmd setenv fastboot_buffer ${loadaddr}
FB: download -f Image.bin
FB: ucmd setenv fastboot_buffer ${fdt_addr}
FB: download -f board.dtb
FB: ucmd setenv fastboot_buffer ${initrd_addr}
FB: download -f rootfs.cpio.gz.u-boot
FB: ucmd setenv bootargs console=ttyLP0,115200 earlycon rdinit=/sbin/init
FB: acmd booti ${loadaddr} ${initrd_addr} ${fdt_addr}'

if $dry_run; then
    echo "$script"
    echo "# imx-boot.bin -> $boot"
    echo "# Image.bin -> $kernel"
    echo "# board.dtb -> $dtb"
    echo "# rootfs.cpio.gz.u-boot -> $ramdisk"
    exit 0
fi

work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT
ln -s "$boot" "$work_dir/imx-boot.bin"
ln -s "$kernel" "$work_dir/Image.bin"
ln -s "$dtb" "$work_dir/board.dtb"
ln -s "$ramdisk" "$work_dir/rootfs.cpio.gz.u-boot"
echo "$script" > "$work_dir/boot.uuu"
uuu -t "${UUU_TIMEOUT:-30}" "$work_dir/boot.uuu"
