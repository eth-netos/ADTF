# Experiment 000006: Connecting the FRDM i.MX93 board

Manual steps:

Set `BOOT_MODE[3:0]` switches to `0001`, i.e. to "up-down-down-down" when looking at the "1234" numbers on the switch.

Plugged in 3 USB-C to USB-A cables:
- P2 to the left front USB port of the desktop machine
- P16 to the left front USB port of the desktop machine
- P1 (power) to the bottom-right USB port in the back of the desktop machine

See Figure 3 in UM12181 FRDM-IMX93 Board User Manual Rev. 3.0 (23 January 2026) for the names of the connectors.

This made two new devices pop up:

```
Bus 003 Device 005: ID 1a86:55d2 QinHeng Electronics USB Dual_Serial
Bus 003 Device 006: ID 1fc9:014e NXP Semiconductors OO Blank 93
```

On the host, pasted the following into `/etc/udev/rules.d/70-adtf-frdm-imx93.rules` (requries `sudo`):

```
# FRDM i.MX93 board, for the ADTF container (see
# doc/running-images-on-imx93-frdm-board.md in the ADTF repository).

# i.MX93 boot ROM in serial download mode.
SUBSYSTEM=="usb", ATTR{idVendor}=="1fc9", ATTR{idProduct}=="014e", \
  GROUP="plugdev", MODE="0660"
# Our U-Boot in fastboot mode.
SUBSYSTEM=="usb", ATTR{idVendor}=="1fc9", ATTR{idProduct}=="0152", \
  GROUP="plugdev", MODE="0660"

# CH342F dual UART on P16: first port Cortex-A55, second Cortex-M33.
SUBSYSTEM=="tty", ATTRS{idVendor}=="1a86", ATTRS{idProduct}=="55d2", \
  ATTRS{bInterfaceNumber}=="00", GROUP="plugdev", MODE="0660", \
  SYMLINK+="adtf/frdm-a55"
SUBSYSTEM=="tty", ATTRS{idVendor}=="1a86", ATTRS{idProduct}=="55d2", \
  ATTRS{bInterfaceNumber}=="02", GROUP="plugdev", MODE="0660", \
  SYMLINK+="adtf/frdm-m33"
```

And then `sudo udevadm control --reload-rules` and `sudo udevadm trigger`.

`getent group plugdev` returns `plugdev:x:46:` on the host, as expected.

Still on the host:

```
docker stop "$(whoami)-adtf3-sandbox"
docker rm "$(whoami)-adtf3-sandbox"
docker run -dit --init --name "$(whoami)-adtf3-sandbox" \
  --cap-drop ALL --security-opt no-new-privileges \
  --pids-limit 4096 --memory 24g \
  --read-only \
  -p 127.0.0.1::8100 \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/home/ubuntu,volume-subpath=home-ubuntu \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/tmp,volume-subpath=tmp \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/var/tmp,volume-subpath=var-tmp \
  --device-cgroup-rule='c 189:* rmw' \
  --device-cgroup-rule='c 166:* rmw' \
  -v /dev/bus/usb:/dev/bus/usb \
  -v /dev:/host-dev:ro \
  "$(whoami)-adtf3-image"
```

Output of `uuu -lsusb` inside the container:

```
uuu (Universal Update Utility) for nxp imx chips -- libuuu_1.5.243-0-g230f1b1

Connected Known USB Devices
        Path     Chip    Pro     Vid     Pid     BcdVersion      Serial_no
        ====================================================================
        3:2      MX93    SDPS:   0x1FC9 0x014E   0x0001  6B52BE048AC24662
```

```
ubuntu@e4e2e7fb684f:~$ picocom -b 115200 /host-dev/adtf/frdm-a55
picocom v3.1

port is        : /host-dev/adtf/frdm-a55
flowcontrol    : none
baudrate is    : 115200
parity is      : none
databits are   : 8
stopbits are   : 1
escape is      : C-a
local echo is  : no
noinit is      : no
noreset is     : no
hangup is      : no
nolock is      : no
send_cmd is    : sz -vv
receive_cmd is : rz -vv -E
imap is        :
omap is        :
emap is        : crcrlf,delbs,
logfile is     : none
initstring     : none
exit_after is  : not set
exit is        : no


FATAL: cannot open /host-dev/adtf/frdm-a55: No such file or directory
```

`ls /host-dev/` in the container shows no `adtf`. Not surprising because we never created one, where should that instruction go?

```
$ ls /host-dev/
autofs           fuse       initctl       psaux     system  tty28  tty49      ttyS0   ttyS3        vcsa
block            hidraw0    input         ptmx      tty     tty29  tty5       ttyS1   ttyS30       vcsa1
bsg              hidraw1    kmsg          ptp0      tty0    tty3   tty50      ttyS10  ttyS31       vcsa2
btrfs-control    hidraw2    log           pts       tty1    tty30  tty51      ttyS11  ttyS4        vcsa3
bus              hidraw3    loop0         random    tty10   tty31  tty52      ttyS12  ttyS5        vcsa4
cdrom            hpet       loop1         rfkill    tty11   tty32  tty53      ttyS13  ttyS6        vcsa5
char             hugepages  loop2         rtc       tty12   tty33  tty54      ttyS14  ttyS7        vcsa6
console          hwrng      loop3         rtc0      tty13   tty34  tty55      ttyS15  ttyS8        vcsu
core             i2c-0      loop4         sda       tty14   tty35  tty56      ttyS16  ttyS9        vcsu1
cpu              i2c-1      loop5         sda1      tty15   tty36  tty57      ttyS17  udmabuf      vcsu2
cpu_dma_latency  i2c-10     loop6         sda2      tty16   tty37  tty58      ttyS18  uhid         vcsu3
cuse             i2c-11     loop7         sda3      tty17   tty38  tty59      ttyS19  uinput       vcsu4
disk             i2c-12     loop-control  sda4      tty18   tty39  tty6       ttyS2   urandom      vcsu5
dm-0             i2c-13     mapper        serial    tty19   tty4   tty60      ttyS20  usb          vcsu6
dm-1             i2c-14     mcelog        sg0       tty2    tty40  tty61      ttyS21  userfaultfd  vfio
dma_heap         i2c-2      mei0          sg1       tty20   tty41  tty62      ttyS22  userio       vga_arbiter
dri              i2c-3      mem           shm       tty21   tty42  tty63      ttyS23  vcs          vhci
drm_dp_aux0      i2c-4      mqueue        snapshot  tty22   tty43  tty7       ttyS24  vcs1         vhost-net
drm_dp_aux1      i2c-5      net           snd       tty23   tty44  tty8       ttyS25  vcs2         vhost-vsock
ecryptfs         i2c-6      null          sr0       tty24   tty45  tty9       ttyS26  vcs3         zero
fb0              i2c-7      nvram         stderr    tty25   tty46  ttyACM0    ttyS27  vcs4         zfs
fd               i2c-8      port          stdin     tty26   tty47  ttyACM1    ttyS28  vcs5
full             i2c-9      ppp           stdout    tty27   tty48  ttyprintk  ttyS29  vcs6
```


`ls /dev` on the host shows the exact same output.



Command output on the host before plugging in:

```
sgruette@g211-test:~$ lsusb
Bus 001 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 001 Device 002: ID 8087:800a Intel Corp. Hub
Bus 002 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 002 Device 002: ID 8087:8002 Intel Corp. 8 channel internal hub
Bus 003 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 003 Device 002: ID 413c:2113 Dell Computer Corp. KB216 Wired Keyboard
Bus 003 Device 003: ID 045e:076c Microsoft Corp. Comfort Mouse 4500
Bus 003 Device 004: ID 174c:2074 ASMedia Technology Inc. ASM1074 High-Speed hub
Bus 004 Device 001: ID 1d6b:0003 Linux Foundation 3.0 root hub
Bus 004 Device 002: ID 174c:3074 ASMedia Technology Inc. ASM1074 SuperSpeed hub
Bus 005 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 006 Device 001: ID 1d6b:0003 Linux Foundation 3.0 root hub
sgruette@g211-test:~$ sudo uhubctl
Current status for hub 2-1 [8087:8002, USB 2.00, 8 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
  Port 5: 0100 power
  Port 6: 0100 power
  Port 7: 0100 power
  Port 8: 0100 power
Current status for hub 1-1 [8087:800a, USB 2.00, 6 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
  Port 5: 0100 power
  Port 6: 0100 power
Current status for hub 4-6 [174c:3074 ASUS TEK. ASM107x, USB 3.00, 4 ports, ppps]
  Port 1: 02a0 power 5gbps Rx.Detect
  Port 2: 02a0 power 5gbps Rx.Detect
  Port 3: 02a0 power 5gbps Rx.Detect
  Port 4: 02a0 power 5gbps Rx.Detect
Current status for hub 3-10 [174c:2074 ASUS TEK. ASM107x, USB 2.10, 4 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
```

Same commands after plugging in:

```
sgruette@g211-test:~$ lsusb
Bus 001 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 001 Device 002: ID 8087:800a Intel Corp. Hub
Bus 002 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 002 Device 002: ID 8087:8002 Intel Corp. 8 channel internal hub
Bus 003 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 003 Device 002: ID 413c:2113 Dell Computer Corp. KB216 Wired Keyboard
Bus 003 Device 003: ID 045e:076c Microsoft Corp. Comfort Mouse 4500
Bus 003 Device 004: ID 174c:2074 ASMedia Technology Inc. ASM1074 High-Speed hub
Bus 003 Device 005: ID 1a86:55d2 QinHeng Electronics USB Dual_Serial
Bus 003 Device 006: ID 1fc9:014e NXP Semiconductors OO Blank 93
Bus 004 Device 001: ID 1d6b:0003 Linux Foundation 3.0 root hub
Bus 004 Device 002: ID 174c:3074 ASMedia Technology Inc. ASM1074 SuperSpeed hub
Bus 005 Device 001: ID 1d6b:0002 Linux Foundation 2.0 root hub
Bus 006 Device 001: ID 1d6b:0003 Linux Foundation 3.0 root hub
sgruette@g211-test:~$ sudo uhubctl
Current status for hub 2-1 [8087:8002, USB 2.00, 8 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
  Port 5: 0100 power
  Port 6: 0100 power
  Port 7: 0100 power
  Port 8: 0100 power
Current status for hub 1-1 [8087:800a, USB 2.00, 6 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
  Port 5: 0100 power
  Port 6: 0100 power
Current status for hub 4-6 [174c:3074 ASUS TEK. ASM107x, USB 3.00, 4 ports, ppps]
  Port 1: 02a0 power 5gbps Rx.Detect
  Port 2: 02a0 power 5gbps Rx.Detect
  Port 3: 02a0 power 5gbps Rx.Detect
  Port 4: 02a0 power 5gbps Rx.Detect
Current status for hub 3-10 [174c:2074 ASUS TEK. ASM107x, USB 2.10, 4 ports, ppps]
  Port 1: 0100 power
  Port 2: 0100 power
  Port 3: 0100 power
  Port 4: 0100 power
```
