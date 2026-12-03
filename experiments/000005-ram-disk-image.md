# Experiment 000005: Build with a RAM disk image and passwordless root login

Commit: 652437a

Ran steps 4 and 8 of the "Build procedure" in
`doc/building/building_imx93_images.md`, with the log written to
`$BUILDDIR/build-core-image-minimal-000005.log`. It succeeded after about
1min, with the same two expected `license-exception` warnings as
experiment 000004:

```
Sstate summary: Wanted 109 Local 97 Mirrors 0 Missed 12 Current 1969 (88% match, 99% complete)
NOTE: Tasks Summary: Attempted 4113 tasks of which 4080 didn't need to be rerun and all succeeded.
Summary: There were 2 WARNING messages.
```

New in `tmp/deploy/images/imx93-11x11-lpddr4x-frdm/`:
`core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs.cpio.gz.u-boot`
(link to the timestamped file, 5.8 MB). `mkimage -l` on it:

```
Image Name:   core-image-minimal-imx93-11x11-l
Image Type:   AArch64 Linux RAMDisk Image (uncompressed)
Data Size:    6067184 Bytes = 5924.98 KiB = 5.79 MiB
Load Address: 00000000
Entry Point:  00000000
```

Contents of the RAM disk (checked with `cpio` after skipping the 64-byte
U-Boot header):

- 699 entries. `init -> /sbin/init`, `sbin/init -> /sbin/init.sysvinit`.
- `etc/passwd`: `root::0:0:root:/home/root:/bin/sh` (empty password, no
  `etc/shadow`).
- `etc/inittab`:
  `LP0:12345:respawn:/usr/sbin/ttyrun ttyLP0 /bin/start_getty 115200 ttyLP0 vt102`.

Not tried on the board yet.
