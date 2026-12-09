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
