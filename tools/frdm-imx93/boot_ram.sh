#!/bin/bash
# Boots a built image from RAM on the FRDM i.MX93 board over USB (P2) with
# uuu, in two stages: the boot container (SPL, TF-A, U-Boot) through the
# boot ROM's serial downloader, then the kernel, device tree and RAM disk
# through U-Boot's fastboot. The board must be waiting in the serial
# downloader (SW1 = 0001, freshly powered on), or already in U-Boot's
# fastboot, in which case the first stage is skipped. See D2 in
# doc/running-images-on-imx93-frdm-board.md.
#
# Exits with 0 once U-Boot has left USB to start the kernel and, if the
# console is being logged (console_log.py), the log shows
# "Starting kernel".
#
# Usage: boot_ram.sh [--dry-run] [DEPLOY_DIR_IMAGE]
# --dry-run prints the uuu scripts instead of running them.
# UUU_TIMEOUT (seconds, default 30) is how long to wait for the board in
# each stage, and for "Starting kernel" in the console log.
# CONSOLE_LOG (default ~/board-logs/latest.log) is the console log.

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
timeout="${UUU_TIMEOUT:-30}"
console_log="${CONSOLE_LOG:-$HOME/board-logs/latest.log}"
# Each stage takes a few seconds (experiment 000007); this is only a guard
# against a stage that never ends.
stage_limit=300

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
# Image). So the scripts go into a directory of their own, next to links
# with extensions that point to the files.
sdp_script='uuu_version 1.5.0
SDPS: boot -f imx-boot.bin'
# ${loadaddr}, ${fdt_addr} and ${initrd_addr} are expanded by U-Boot, from
# its default environment (0x80400000, 0x83000000, 0x83800000).
fastboot_script='uuu_version 1.5.0
FB: ucmd setenv fastboot_buffer ${loadaddr}
FB: download -f Image.bin
FB: ucmd setenv fastboot_buffer ${fdt_addr}
FB: download -f board.dtb
FB: ucmd setenv fastboot_buffer ${initrd_addr}
FB: download -f rootfs.cpio.gz.u-boot
FB: ucmd setenv bootargs console=ttyLP0,115200 earlycon rdinit=/sbin/init
FB: acmd booti ${loadaddr} ${initrd_addr} ${fdt_addr}'

if $dry_run; then
    echo "# Stage 1 (serial downloader):"
    echo "$sdp_script"
    echo "# Stage 2 (U-Boot fastboot):"
    echo "$fastboot_script"
    echo "# imx-boot.bin -> $boot"
    echo "# Image.bin -> $kernel"
    echo "# board.dtb -> $dtb"
    echo "# rootfs.cpio.gz.u-boot -> $ramdisk"
    exit 0
fi

# Prints the protocol ("SDPS:" or "FB:") of the board's USB device as uuu
# sees it, or nothing.
board_protocol() {
    uuu -lsusb 2>/dev/null | grep -o -E '(SDPS|FB):' | head -n 1 || true
}

# Waits until the board shows up with the given protocol.
wait_for() {
    local protocol="$1"
    local deadline=$((SECONDS + timeout))
    until [[ "$(board_protocol)" == "$protocol" ]]; do
        if ((SECONDS >= deadline)); then
            echo "boot_ram.sh: board not in $protocol after ${timeout}s" >&2
            exit 1
        fi
        sleep 0.5
    done
}

# Succeeds if a USB device with the given vendor and product ID is on the
# bus. Reads sysfs instead of asking uuu, so that it does not talk to the
# device while uuu is using it.
usb_present() {
    local vid="$1" pid="$2" dev
    for dev in /sys/bus/usb/devices/*; do
        if [[ "$(cat "$dev/idVendor" 2>/dev/null)" == "$vid" &&
              "$(cat "$dev/idProduct" 2>/dev/null)" == "$pid" ]]; then
            return 0
        fi
    done
    return 1
}

# Runs a uuu script that ends with the board leaving USB, and returns once
# the board's USB device (vendor and product ID) has been gone for two
# seconds. uuu itself does not return then (experiment 000007 and
# 000009): after its last command it waits to see the device disconnect,
# which it apparently never learns about in this container.
run_stage() {
    local name="$1" script="$2" vid="$3" pid="$4"
    local uuu_pid gone_polls=0 uuu_status=0
    local deadline=$((SECONDS + stage_limit))
    uuu "$script" &
    uuu_pid=$!
    while kill -0 "$uuu_pid" 2>/dev/null; do
        if usb_present "$vid" "$pid"; then
            gone_polls=0
        else
            gone_polls=$((gone_polls + 1))
        fi
        if ((gone_polls >= 4)); then
            kill "$uuu_pid" 2>/dev/null || true
            wait "$uuu_pid" 2>/dev/null || true
            echo "boot_ram.sh: $name done, board has left $vid:$pid"
            return 0
        fi
        if ((SECONDS >= deadline)); then
            kill "$uuu_pid" 2>/dev/null || true
            echo "boot_ram.sh: $name not done after ${stage_limit}s" >&2
            exit 1
        fi
        sleep 0.5
    done
    wait "$uuu_pid" || uuu_status=$?
    if ((uuu_status != 0)); then
        echo "boot_ram.sh: uuu failed in $name ($uuu_status)" >&2
        exit 1
    fi
}

work_dir="$(mktemp -d)"
trap 'rm -rf "$work_dir"' EXIT
ln -s "$boot" "$work_dir/imx-boot.bin"
ln -s "$kernel" "$work_dir/Image.bin"
ln -s "$dtb" "$work_dir/board.dtb"
ln -s "$ramdisk" "$work_dir/rootfs.cpio.gz.u-boot"
echo "$sdp_script" > "$work_dir/sdp.uuu"
echo "$fastboot_script" > "$work_dir/fastboot.uuu"

# Each stage is a uuu process of its own, started once the board's USB
# device for that stage is there: a running uuu in this container does not
# notice USB devices that appear later, probably because libusb learns
# about them through kernel events that do not reach the container.
if [[ "$(board_protocol)" == "FB:" ]]; then
    echo "boot_ram.sh: board already in fastboot, skipping stage 1"
else
    echo "boot_ram.sh: stage 1, serial downloader"
    wait_for "SDPS:"
    # The boot ROM's device leaves USB when SPL starts.
    run_stage "stage 1" "$work_dir/sdp.uuu" 1fc9 014e
fi
echo "boot_ram.sh: stage 2, fastboot"
wait_for "FB:"

# Only the part of the console log written from now on counts.
if [[ -f "$console_log" ]]; then
    log_offset=$(($(stat -L -c %s "$console_log") + 1))
else
    log_offset=""
fi

# U-Boot's fastboot device leaves USB when U-Boot starts the kernel.
run_stage "stage 2" "$work_dir/fastboot.uuu" 1fc9 0152

if [[ -z "$log_offset" ]]; then
    echo "boot_ram.sh: no console log at $console_log, so whether the" \
        "kernel started is not checked" >&2
    exit 0
fi
deadline=$((SECONDS + timeout))
until tail -c "+$log_offset" "$console_log" | grep -q "Starting kernel"; do
    if ((SECONDS >= deadline)); then
        echo "boot_ram.sh: no \"Starting kernel\" in $console_log" >&2
        exit 1
    fi
    sleep 0.5
done
echo "boot_ram.sh: kernel started (see $console_log)"
