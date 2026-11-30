# Building Linux images for the FRDM i.MX93 board

Living planning document: decisions, verified facts, the build procedure,
and open questions. Nothing has been built yet.

Status as of 2026-11-30: planning; `meta-adtf` has its `layer.conf`,
fragment, `bitbake-setup` configuration and the `.bbappend` files for
TF-A and Linux. Steps 3 and 7 of the build procedure have been tested in
the older adtf2 container (step 7 with a workaround), and TF-A and Linux
fetch and unpack from their submodules. Builds will run in the new adtf3
container (D22), which has not been built yet; no build started.

Decisions (D…) and open questions (Q…) keep their numbers. A resolved
question is removed from "Open questions" and becomes a decision that names
it, so gaps in the question numbering are expected.

## Decisions

D1. **The NXP firmware binaries are never modified.** The boot firmware
    (EdgeLock Secure Enclave container `mx93a1-ahab-container.img`, from
    `firmware-ele-imx`) and the LPDDR4 training firmware
    (`lpddr4_{i,d}mem_{1,2}d_v202201.bin`, from `firmware-imx`) are only
    available under the NXP Software License Agreement (LA_OPT_NXP v64.2).
    The human project owner accepts using them unmodified. Neither the human
    nor any agent may modify these files. (See also D11 about packaging.)

D2. **No other software under the NXP Software License Agreement** (or any
    other proprietary license) goes into the image or the build, apart from
    the two firmware packages of D1.

D3. **`meta-imx` is not used.** Its release is distributed under the NXP
    Software License Agreement (`LICENSE.txt` and
    `SCR-6.18.37-2.1.0.txt` in `meta-imx` tag `rel_imx_6.18.37_2.1.0`).
    `meta-freescale` (MIT metadata) is used instead.

D4. **Submodules**: See D7.

D5. **We use `meta-freescale`'s `wrynose` branch**

D6. **The NXP EULA is never accepted in this repository** (resolves Q1).
    Each person who builds reads `meta-freescale/EULA` and decides for
    themselves. If they accept, they enable the `meta-freescale` fragment
    `freescale-layer/eula/accept-fsl-eula` in their own build directory
    (step 6 of the build procedure). Nothing committed to this
    repo may set `ACCEPT_FSL_EULA`, enable that fragment, or record anyone's
    acceptance. Agents never enable the fragment.
    Enabling the fragment only changes `$BUILDDIR/conf/toolcfg.conf`
    (step 6 of the build procedure). The build
    directory is outside this repo (`~/yocto-builds/imx93-frdm/build`,
    D10), and `.gitignore` excludes `bitbake-builds/`, where
    `bitbake-setup` would put it if run from the repo root without the
    top-directory settings, so the acceptance cannot be committed by
    accident. `bitbake-setup update` regenerates `conf/` when the
    configuration changed (keeping the old one as `conf-backup-<time>`),
    so the fragment may have to be enabled again after an update.
    Two consequences of how `meta-freescale/classes/fsl-eula-unpack.bbclass`
    checks `ACCEPT_FSL_EULA`: the check is in `do_unpack`, so the NXP
    archives are already *downloaded* (`do_fetch`) before acceptance is
    checked. And the `firmware-imx` archive holds many other blobs (VPU,
    SDMA, HDMI, EPDC, …) that get unpacked under the same EULA, even though
    only the DDR files are installed.

D7. **Only code we modify becomes a submodule** (resolves Q3; revised on
2026-11-27, when the human project owner decided against submodules for
unmodified code).
Removal of unused git submodules is only done by the human project owner.
Addition of git submodules can be done by the agent if the human project
owner asks for it explicitly.

- **Source code we modify:** submodule, built through an override in
  `meta-adtf` (D8): `imx-atf`, `linux`.
- **Our own layer:** committed directly in this repo: `meta-adtf` (D8).
- **Layers and BitBake, unmodified:** not submodules. A layer setup tool
  puts them on disk at pinned versions (`bitbake-setup`, D10):
  `bitbake`, `openembedded-core`, `meta-yocto` (for poky, D21),
  `meta-freescale`.
- **Recipe sources we don't modify:** downloaded by BitBake: U-Boot,
  `imx-mkimage`, the firmware, GCC, BusyBox and so on.

Layers have to be on disk because BitBake reads them from local
directories and never downloads them. `imx-manifest` is not read by BitBake
at all; we only use it as a reference for which versions go together,
which is recorded in this document (`imx-6.18.37-2.1.0.xml`, commit
`66a5b81`). The `linux` submodule is marked `shallow = true` and
`update = none` in `.gitmodules` (see "Shallow submodules" for why).

D8. **Our own layer `meta-adtf/`** at the repo root holds everything we
change about the build, so that `meta-freescale` and the other layers
stay unmodified:

```
meta-adtf/
  conf/layer.conf                        # declares the layer
  conf/fragments/board/imx93-frdm.conf   # committed build config
  bitbake-setup/imx93-frdm.conf.json     # layer setup (D10)
  recipes-bsp/imx-atf/imx-atf_%.bbappend         # D18
  recipes-kernel/linux/linux-imx_%.bbappend       # D9
```

- `.bbappend` files point recipes at our submodules.
- The fragment `adtf/board/imx93-frdm` holds the build configuration
  that everyone shares: `MACHINE`, `DISTRO`, the license policy
  (`INCOMPATIBLE_LICENSE` and its two exceptions from D1), and removing
  the Wi-Fi machine features and `optee` (D15).
- Only per-person settings live outside the repo: thread counts in
  `~/yocto-builds/site.conf` (D10), and the person's own EULA acceptance
  in `$BUILDDIR/conf/toolcfg.conf` (D6).
- Fragments are parsed after `local.conf` (`bitbake.conf` line 822 vs.
  817), so plain `=` assignments in the fragment win over `local.conf`.
  Settings people may want to tune use `?=` in the fragment.
- `meta-adtf/conf/layer.conf` sets `ADTF_REPO_ROOT` to the repo root,
  computed from the layer's own location, so nothing committed contains
  an absolute path.

D9. **Linux is built from committed changes in the `linux` submodule,** in
the same way as TF-A (D18; revised on 2026-11-30, before it used
`externalsrc`, which builds uncommitted changes too). The file
`meta-adtf/recipes-kernel/linux/linux-imx_%.bbappend` sets
`LINUX_IMX_SRC` to `git://${ADTF_REPO_ROOT}/linux;protocol=file;…`,
`SRCBRANCH` and `SRCREV = "${AUTOREV}"`, so BitBake builds the newest
commit on `SRCBRANCH` in the submodule. Patches in the recipe's `SRC_URI`
would still be applied (there are none at the pinned `meta-freescale`).
BitBake copies the submodule into `DL_DIR`, which is accepted.
`SRCBRANCH` is `lf-6.18.y` for now; before the first commit of our own in
the submodule, we pick a new branch name and set it there.

The submodule is https://github.com/nxp-imx/linux-imx, branch `lf-6.18.y`,
at `6e694eda4` (Linux 6.18.37, tag `lf-6.18.37-2.1.0`, the commit the
`linux-imx` recipe pins; D19). The human project owner added it on
2026-11-30 (commit `53e1053`, replacing an earlier `linux` submodule of
Freescale/linux-fslc):

```
git submodule add --depth 1 https://github.com/nxp-imx/linux-imx.git linux
git config -f .gitmodules submodule.linux.branch lf-6.18.y
git config -f .gitmodules submodule.linux.shallow true
git config -f .gitmodules submodule.linux.update none
```

`--depth 1` without `-b` works because `lf-6.18.y` is the repository's
default branch. (With `-b`, `git submodule add --depth 1` fails for a
non-default branch, because its shallow clone only fetches the default
branch.)

Tested on 2026-11-30: `bitbake -c unpack linux-imx` took 45 s, fetched
from the shallow submodule, put a 277 MB copy into `DL_DIR`
(`git2/<path of the submodule>`) and unpacked `6e694eda4`.

D10. **Layers are set up with `bitbake-setup`** (resolves Q14), from our
own configuration file committed at
`meta-adtf/bitbake-setup/imx93-frdm.conf.json`, with the top directory
`~/yocto-builds` outside this repo.
We do not use Google's `repo` tool, even though some NXP setups do that,
we use `bitbake-setup` instead to download the right repos.

- The configuration pins every source to an exact commit (the
  `yocto-6.0.2` commits for `bitbake`, `openembedded-core` and
  `meta-yocto`; `meta-freescale` `wrynose` at `89e6e24b5`, D5). Moving to
  newer commits is a deliberate edit of this file.
- `meta-adtf` is added with `bb-layers-file-relative: [".."]`, which
  `bitbake-setup` resolves relative to the configuration file, so nothing
  committed contains an absolute path. This only works when the
  configuration is given as a local file (not from a registry or URL).
- The setup directory is `~/yocto-builds/imx93-frdm`, with `layers/`,
  `build/` and `config/`. Layer clones, recipe downloads and sstate are
  shared under `~/yocto-builds` (`.bitbake-setup-downloads`,
  `.sstate-cache`, written into `~/yocto-builds/site.conf`).
- Layers: `bitbake`, `openembedded-core`, `meta-yocto` (D21),
  `meta-freescale` and `meta-adtf`; no `meta-imx`, `meta-nxp-*`,
  `meta-qt6` and so on. `meta-openembedded` and `meta-arm` are not needed
  for a minimal image (the dependency graph resolves without them).
- Per-person settings that should survive `bitbake-setup update` go into
  `~/yocto-builds/site.conf` (created once, never overwritten) rather
  than `$BUILDDIR/conf/local.conf`.
- `bitbake-setup` itself runs from `~/tools/bitbake` (D16). The build then
  uses the copy that `bitbake-setup` clones into
  `~/yocto-builds/imx93-frdm/layers/bitbake`, at the same commit.
- Tested on 2026-11-27 (`bitbake-setup init`, step 3 of the build
  procedure): `init` took
  33 s and fetched 335 MB into `~/yocto-builds/.bitbake-setup-downloads`
  (62 MB of checkouts in `layers/`). `bblayers.conf` lists `meta-adtf` as
  `<repo>/meta-adtf/bitbake-setup/..`, and `ADTF_REPO_ROOT` resolves to
  the repo root.

D11. **Packaging the firmware into the boot image is not modification**
(resolves Q6). `imx-mkimage` pads and concatenates the DDR firmware files
and embeds the ELE container into `flash.bin`; the files' contents stay
unchanged, so this is allowed under D1.

D12. **Board setup** (resolves Q7): we assume `meta-freescale`'s default
silicon revision (`IMX_SOC_REV = "A1"`, so `mx93a1-ahab-container.img`).
The human project owner sets the DIP switch SW1 (`BOOT_MODE`) to `0001`:
the boot core is the Cortex-A core (not the Cortex-M), and the boot device
is the serial downloader (USB). How images get onto the board is out of
scope for now.

D13. **BitBake tasks are not cut off from the network** (resolves Q10).
Unprivileged user namespaces do not work in the container (`unshare -Urn`
returns EPERM, because of `--cap-drop ALL`, Docker's seccomp profile, and
the host's `apparmor_restrict_unprivileged_userns=1`). OE's `check_userns`
sanity check still passes, because `unshare` fails cleanly. The effect is
that tasks other than `do_fetch` can reach the network. We accept this
reproducibility risk and do not change the container setup for it.

D14. **The image is `core-image-minimal`** (resolves Q11): BusyBox, serial
console on `ttyLP0` at 115200, no SSH server.

D15. **No OP-TEE** (resolves Q12, option a): the `optee` machine feature is
removed in the `meta-adtf` fragment, so the five OP-TEE `.inc` files that
`meta-freescale` copied from `meta-imx` are not used, and the boot chain is
simpler.

D16. **BitBake tools come from `~/tools/bitbake`, never from
`/opt/bitbake`.** `~/tools/bitbake` is a full clone of
https://github.com/openembedded/bitbake, checked out at `yocto-6.0.2`
(`acfe02fa3`, BitBake 2.18.0), installed by the adtf3 Dockerfile and
first on `PATH` there (D22). Being in the home directory, it is
writable: BitBake writes `pyshtables.py` into its own installation
directory (checked: `lib/bb/pysh/pyshtables.py`, ignored by BitBake's git,
nothing written to the current directory), and the version can be
switched with `git checkout` without a new container. Step 1 of the
build procedure checks it.

D17. **We use the NXP BSP** (resolves Q5): `meta-freescale`'s `wrynose`
branch only sets up the NXP BSP for this board (`IMX_DEFAULT_BSP = "nxp"`,
see "What the build pulls in"), and it uses `imx-atf` and the same two
firmware packages as the mainline BSP would.

D18. **TF-A is built from committed changes in the `imx-atf` submodule**
(resolves Q13), with `meta-freescale`'s recipe patch still applied. The
file `meta-adtf/recipes-bsp/imx-atf/imx-atf_%.bbappend` sets
`ATF_SRC = "git://${ADTF_REPO_ROOT}/imx-atf;protocol=file"`,
`SRCBRANCH` and `SRCREV = "${AUTOREV}"`, so BitBake builds the newest
commit on `SRCBRANCH` in the submodule, and the branch name is the only
setting. Uncommitted changes are not built. `SRCBRANCH` is `lf_v2.14`
for now; before the first commit of our own in the submodule, we pick a
new branch name and set it there.

- Tested on 2026-11-27: `bitbake -c unpack imx-atf` (17 s) cloned the
  submodule into `DL_DIR` (`git2/<path of the submodule>`) and unpacked
  `af9eb2c17`.

D19. **The kernel is `linux-imx`** (resolves Q15, option a), the recipe the
FRDM machine configuration selects on `wrynose`
(`PREFERRED_PROVIDER_virtual/kernel ?= "linux-imx"`): NXP's kernel of the
`lf-6.18.37-2.1.0` release, from https://github.com/nxp-imx/linux-imx
(`GPL-2.0-only`). The `linux` submodule holds this repository (D9).

D20. **Build output is kept for sources we might modify** and deleted for
sources we use unmodified. The fragment
`meta-adtf/conf/fragments/board/imx93-frdm.conf` sets
`RM_WORK_EXCLUDE += "linux-imx imx-atf"`, the recipes with a `.bbappend`
in `meta-adtf` (D9, D18); `rm_work` removes the work directories of all
other recipes. Checked with `bitbake-getvar` on 2026-11-30.
(`rm_work.bbclass` also never removes the output of kernel recipes on its
own, line 167, so the `linux-imx` entry only makes the policy explicit.)
When `meta-adtf` gets a `.bbappend` for another recipe, add it here.
`rm_work` (`openembedded-core/meta/classes/rm_work.bbclass`, enabled in
the fragment) deletes a recipe's work directory (unpacked sources and
build objects, but not its `temp/` logs) once the recipe is built, which
saves tens of GB.

D21. **The distro is `poky`** (resolves Q4), the Yocto Project's
reference distro from `meta-yocto/meta-poky` (MIT), set in the
`meta-adtf` fragment. In our setup it gives `sysvinit` as the init system
(`nodistro` would default to `systemd`), `glibc`, `rpm` as the build's
internal package format, and hash equivalence (`OEEquivHash`), which
helps reuse cached results after small changes. Checked with
`bitbake-getvar` on 2026-11-30.

D22. **Builds run in the adtf3 container**
(`setup/adtf3-sandbox/docker/Dockerfile`, resolves Q16). Its Dockerfile:

- installs `g++-14`, a complete GCC 14 next to the default GCC 13. In the
  older adtf2 container, `emacs-nox` pulled in `libgcc-14-dev` (through
  `libgccjit0`) without `libstdc++-14-dev`, so clang picked an incomplete
  GCC 14 and OE's sanity check failed ("libgcc-14-dev is installed and not
  libstdc++-14-dev which will break clang native compiles");
- installs CBMC 6.8.0 from its upstream `.deb` instead of Ubuntu's
  outdated package (checked: no package dependencies, only the standard
  C/C++ runtime libraries, `cbmc --version` prints 6.8.0);
- installs all non-apt software as the `ubuntu` user into `/home/ubuntu`:
  Rust (`~/.cargo`, `~/.rustup`), Elan (`~/.elan`), Rosette (Racket user
  scope), `uuu` and the VS Code CLI (`~/.local/bin`), and BitBake
  (`~/tools/bitbake`, D16), and sets `bitbake-setup`'s top directory to
  `~/yocto-builds`.

At runtime `/home/ubuntu` is a volume. Docker copies the image's
`/home/ubuntu` into it only when the container is created with an empty
home volume (seen in the adtf2 container: its `~/.bashrc` and `~/.profile`
carry the image's timestamps). Rebuilding the image does not update an
existing home volume.

## Verified facts

Checked by an agent on 2026-11-26. Facts about `meta-freescale` refer to
`wrynose` `89e6e24b5` unless stated otherwise.

### Licenses

- `imx-atf`: `docs/license.rst` says BSD-3-Clause, with bundled third-party
  code under permissive licenses (BSD-2-Clause, NCSA, Zlib, MIT,
  Apache-2.0). All 261 `SPDX-License-Identifier` tags under `plat/imx` are
  BSD-3-Clause.
- `meta-freescale`: metadata is MIT (`COPYING.MIT`). Its recipes fetch
  software under many licenses. `LICENSE` lists them, including
  proprietary ones (firmware, ISP, Wi-Fi firmware), labelled
  `LICENSE = "Proprietary"` on `wrynose` (on `master`,
  `LicenseRef-Proprietary`). Recipes under the NXP EULA use
  `fsl-eula=true` and only build if `ACCEPT_FSL_EULA = "1"` is set.
- `imx-manifest`: `LICENSE.txt` is MIT. **But** the manifest XML files list
  `meta-imx`, `meta-nxp-connectivity` and `meta-nxp-demo-experience`, so
  `repo sync` with an unmodified manifest would download NXP-EULA layers.
  The manifest is therefore used only as a reference for which revisions of
  the other layers work together.
- Not everything under https://github.com/nxp-imx is under the NXP license.
  `linux-imx` (GPL-2.0), `uboot-imx` (GPL-2.0), `imx-mkimage` (GPL-2.0-only)
  and `imx-atf` (BSD-3-Clause) are open source. The NXP license covers
  `meta-imx` and the binary firmware/driver packages.

### What the build pulls in for `imx93-11x11-lpddr4x-frdm`

`meta-freescale` has the machine
`conf/machine/imx93-11x11-lpddr4x-frdm.conf`. On `wrynose`, all i.MX93
machines use the NXP BSP: `imx93-evk.inc` sets `IMX_DEFAULT_BSP = "nxp"`
with a hard assignment, and the FRDM machine has no mainline U-Boot
settings. (On `master`, `fe15edb0a`, the same file uses `?=`, and the FRDM
machine also supports a mainline BSP with `u-boot-fslc` 2026.10, U-Boot
binman instead of `imx-mkimage`, and `linux-fslc` 7.2.)

| Part      | Recipe                         | Source               | License  |
|-----------|--------------------------------|----------------------|----------|
| TF-A      | `imx-atf` 2.14 `af9eb2c17`     | nxp-imx/imx-atf      | BSD-3    |
| U-Boot    | `u-boot-imx` 2026.04           | nxp-imx/uboot-imx    | GPL-2.0+ |
| Container | `imx-boot` (`imx-mkimage`)     | nxp-imx/imx-mkimage  | GPL-2.0  |
| Kernel    | `linux-imx` 6.18.37            | nxp-imx/linux-imx    | GPL-2.0  |
| ELE fw    | `firmware-ele-imx` 2.0.7       | NXP mirror           | NXP EULA |
| DDR fw    | `imx-boot-firmware-files` 8.33 | NXP mirror           | NXP EULA |
| OP-TEE    | `optee-os` 4.10.0.imx          | nxp-imx/imx-optee-os | BSD-2    |

Source repos are on GitHub. OP-TEE is included by default because `optee`
is in the NXP BSP's `MACHINE_FEATURES`; we remove it (D15).

Notes:
- The `imx-atf` recipe in `meta-freescale` fetches the same commit as our
  submodule (`af9eb2c17`), but then applies
  `0001-feat-imx952-support-full-system-power-control-option.patch` on
  top. Judging by its name it targets the i.MX952, but the TF-A that gets
  built is not exactly the submodule's contents. The patch only adds 3
  lines to `plat/imx/imx9/imx952/platform.mk`, so it does not affect the
  i.MX93 build, and it applies cleanly to the submodule (`git apply
  --check`, 2026-11-27). We keep applying it (D18).
- The kernel: `imx93-11x11-lpddr4x-frdm.conf` on `wrynose` sets
  `PREFERRED_PROVIDER_virtual/kernel ?= "linux-imx"` (checked with
  `bitbake-getvar` on 2026-11-27). `linux-imx_6.18.bb` builds
  https://github.com/nxp-imx/linux-imx, branch `lf-6.18.y`, commit
  `6e694eda4` (Linux 6.18.37, `GPL-2.0-only`). The other candidate,
  `linux-fslc-imx_6.18.bb` (Freescale/linux-fslc, `6.18-2.1.x-imx`,
  6.18.65), is only the default for other i.MX machines (D19).
- Source URLs: `linux-imx`, TF-A, U-Boot, `imx-mkimage` and OP-TEE set
  theirs with `?=` (`LINUX_IMX_SRC`, `ATF_SRC`, `UBOOT_SRC`,
  `IMX_MKIMAGE_SRC`, `OPTEE_OS_SRC`), so they can be replaced without
  editing `meta-freescale`. `linux-fslc-imx` sets `SRC_URI` directly.
- With the NXP BSP, `MACHINE_FEATURES` also includes `nxpiw612-sdio` and
  `nxpwifi-all-sdio`, which bring in `firmware-nxp-wifi`
  (`Proprietary`). This is not covered by D1 and must be kept
  out; the `meta-adtf` fragment removes these features (D8).
- Both firmware archives can be downloaded from the NXP mirror
  (HTTP 200 on 2026-11-26).

### Dependencies, and references to `meta-imx`

- `imx-atf` refers to neither `meta-freescale`, `imx-manifest` nor
  `meta-imx`. It is a standalone source tree.
- `meta-freescale` depends on `imx-atf`: its `imx-atf_2.14.bb` recipe
  fetches https://github.com/nxp-imx/imx-atf at `af9eb2c17` (the
  submodule's commit, but fetched separately, not from the submodule). It
  only refers to `imx-manifest` in comments and in an NXP SCR text file.
  The only layer it needs is OE-core (`LAYERDEPENDS = "core"`). It does not
  need `meta-imx`, including for `IMX_DEFAULT_BSP = "nxp"`: `linux-imx`
  and `u-boot-imx` are its own recipes.
- `imx-manifest` depends on `meta-freescale`. Each release manifest pins it
  (`imx-6.18.37-2.1.0.xml`: branch `wrynose`, `ca31f33c5`). It refers to
  `imx-atf` only indirectly, through the layers.
- References to `meta-imx`:
  - `imx-manifest`: the release manifests list `meta-imx` (and, in the
    `_orangebox` variants, `meta-imx-orangebox`) as projects to download,
    and `README.md` mentions it. This is the problematic reference: an
    unmodified `repo sync` downloads it.
  - `meta-freescale`, `conf/fragments/bsp/nxp.conf`: an opt-in
    configuration fragment that says it "Requires a layer providing
    linux-imx and u-boot-imx (e.g. meta-imx)". It only takes effect if
    explicitly enabled. We will not enable it.
  - `meta-freescale`, `recipes-security/optee-imx/*-fslc-imx.inc` (5 files
    used by the `*.imx` OP-TEE recipes): their headers say they were
    "Copied from meta-imx/meta-imx-bsp/recipes-security/optee/...". All
    `meta-imx` release tags checked (`rel_imx_5.4.70_2.3.0` to
    `rel_imx_6.18.37_2.1.0`) have an NXP license file (`EULA.txt`, later
    `LICENSE.txt`) at the top level and no separate license for the
    metadata, so the license of this copied metadata is unclear. The NXP
    BSP for i.MX93 uses these files when `optee` is in `MACHINE_FEATURES`
    (the default), which is why we remove it (D15).
  - `meta-freescale`, comments only (not used by the i.MX93 build): a patch
    in `recipes-graphics/devil` "Taken from meta-imx", a note on a
    `imx-seco-libs` patch, a comment in `imx-base.inc`, and the NXP SCR
    text file `SCR/SCR-6.6.3-1.0.0.txt`.

### Parse and dependency graph (adtf2 container)

Tested on 2026-11-27 in the older adtf2 container, with the sanity checks
disabled because of its GCC 14 package conflict (D22)
(`bitbake -R <file with INHERIT:remove = "sanity">`): `bitbake -p` took
36 s (1136 recipe files, 159 skipped, 0 errors), and
`bitbake -g core-image-minimal` took 9 s and listed 238 recipes. The
license policy works: `firmware-ele-imx` and `imx-boot-firmware-files`
are kept, `firmware-nxp-wifi` and the full `firmware-imx` are skipped,
OP-TEE is gone, and the boot chain is `imx-atf`, `u-boot-imx`,
`imx-boot` and `linux-imx`. Listing the `LICENSE` of all 238 recipes
found no other proprietary one.

### Shallow submodules

Tested by an agent on 2026-11-27 with a throwaway parent repo and the
`bitbake` (GitHub) and `meta-yocto` (git.yoctoproject.org) repos, pinned to
`yocto-6.0.2`, which is not the tip of their branches:

- `git submodule add --depth 1 -b <branch> …` fails ("'origin/2.18' is not
  a commit"). Cloning with `git clone --depth 1 --branch <tag>` first and
  then running `git submodule add <url> <path>` on the existing clone
  works.
- With `shallow = true` in `.gitmodules`:
  - `git clone --recurse-submodules` and
    `git submodule update --init --depth 1` give 1-commit clones.
  - A plain `git submodule update --init` makes a depth-1 clone of the
    remote's *default branch* and then fetches the pinned commit *with its
    full history* if it is not part of that clone (`bitbake`: 9533
    commits).
- `.gitmodules` has no setting that makes a plain `git submodule init` /
  `update` shallow in that case: the `branch` setting is ignored for the
  initial clone (tested again with the pin at the tip of a non-default
  branch, like `linux`: 9555 commits).
- `update = none` in `.gitmodules` makes a plain `git submodule update`
  and `git clone --recurse-submodules` skip the submodule ("Skipping
  submodule"). An explicit
  `git submodule update --init --depth 1 --checkout <path>` still works and
  gives a 1-commit clone. Without `--depth 1`, that command would fetch
  the full history (same mechanism as above; not tested separately).
- Both servers allow fetching a commit by its hash with `--depth 1`.

Getting the `linux` submodule on a fresh clone of this repo with
`git submodule update --init --depth 1 --checkout linux` (2026-11-30):
one commit at `6e694eda4`, 94 s, 286 MB of git data.

This matters for `linux`. Right now its pinned commit is the tip of
`lf-6.18.y`, the default branch of nxp-imx/linux-imx, so even a plain
`git submodule update --init` would give a shallow clone. As soon as NXP
pushes to `lf-6.18.y`, or our own branch is pinned, a plain update would
download the full kernel history (several GB). Hence `update = none` for
`linux` (D7).

## Build procedure

Run the commands from the root of this repo, inside the adtf3 container
(D22), unless a step says otherwise.

1. **Check the prerequisites.**

   ```
   which bitbake
   which bitbake-setup
   bitbake --version
   bitbake-setup settings list | grep top-dir
   ```

   Expect `~/tools/bitbake/bin/...` for both tools, BitBake 2.18.0, and
   `top-dir-prefix /home/ubuntu` and `top-dir-name yocto-builds`. The
   adtf3 Dockerfile sets these up (D16, D22); `bitbake-setup` in step 3
   depends on them.

2. **Get the TF-A and Linux sources.**

   ```
   git submodule update --init imx-atf
   git submodule update --init --depth 1 --checkout linux
   ```

   The build compiles TF-A and Linux from these submodules (D9, D18).
   `linux` needs its own command: a plain `git submodule update` skips it,
   so that nobody downloads the full kernel history by accident
   ("Shallow submodules").

3. **Set up the layers and the build directory** (once).

   ```
   bitbake-setup init --non-interactive --no-init-vscode \
       meta-adtf/bitbake-setup/imx93-frdm.conf.json
   ```

   Clones the pinned layers into `~/yocto-builds/imx93-frdm/layers`,
   creates the build directory `~/yocto-builds/imx93-frdm/build` with
   `meta-adtf` in its `bblayers.conf`, and enables the fragment
   `adtf/board/imx93-frdm` (D8, D10). `--no-init-vscode` stops it from
   generating a VS Code workspace, which it otherwise does because the
   container has the `code` command.

4. **Enter the build environment** (in every new shell).

   ```
   source ~/yocto-builds/imx93-frdm/build/init-build-env
   ```

   Exports `BUILDDIR=~/yocto-builds/imx93-frdm/build` and sets `BBPATH`
   to it, puts the setup's own copy of BitBake first on `PATH`, and
   changes into `$BUILDDIR`. All later steps need this.

5. **Set the build's parallelism** (once).

   ```
   printf 'BB_NUMBER_THREADS = "12"\nPARALLEL_MAKE = "-j 12"\n' \
       >> ~/yocto-builds/site.conf
   ```

   Limits BitBake to 12 parallel tasks and 12 compiler jobs each, so that
   the build fits in the container's 24 GiB of RAM. `site.conf` is
   per-person and survives `bitbake-setup update` (D10).

6. **Accept the NXP EULA**, only if you have read
   `~/yocto-builds/imx93-frdm/layers/meta-freescale/EULA` and accept it
   yourself (D6).

   ```
   bitbake-config-build enable-fragment freescale-layer/eula/accept-fsl-eula
   ```

   The name is not a path: `freescale-layer` is `meta-freescale`'s layer
   name, and `eula/accept-fsl-eula` means the file
   `layers/meta-freescale/conf/fragments/eula/accept-fsl-eula.conf`.
   Adds the fragment to `$BUILDDIR/conf/toolcfg.conf` (found through
   `BBPATH`, so step 4 must have been run in this shell), which makes
   every later BitBake run set `ACCEPT_FSL_EULA = "1"`. Without it, the
   build stops when it unpacks the ELE and DDR firmware. Nothing else
   changes; `bitbake-config-build disable-fragment` with the same name
   undoes it.

7. **Check the configuration before the long build.**

   ```
   bitbake -p && bitbake -g core-image-minimal
   ```

   Parses all recipes and computes the image's dependency graph, writing
   `pn-buildlist` and `task-depends.dot` into the current directory. It
   fails within a minute if the configuration is broken, or if the image
   needs a recipe that the license policy skips (D2, D8).

8. **Build the image** (in `tmux` or with `nohup`; it takes hours).

   ```
   bitbake core-image-minimal 2>&1 | tee build-core-image-minimal.log
   ```

   Builds `core-image-minimal` (D14) and puts the results into
   `$BUILDDIR/tmp/deploy/images/imx93-11x11-lpddr4x-frdm/`
   (`openembedded-core`'s default `DEPLOY_DIR_IMAGE`): the SD card image
   `core-image-minimal-*.wic.zst` with its `.bmap`, and the boot image
   `imx-boot`/`flash.bin`. Getting them onto the board is out of scope
   for now (D12).

9. **Review the licenses of the result.**

   ```
   L=$BUILDDIR/tmp/deploy/licenses/imx93_11x11_lpddr4x_frdm
   grep -h -B3 '^LICENSE: .*Proprietary' \
       $L/core-image-minimal-imx93-11x11-lpddr4x-frdm.rootfs/*.manifest
   ```

   Lists every package with a proprietary license in the root filesystem
   (`license.manifest`) and among the files deployed for the image
   (`image_license.manifest`). Expect only `firmware-ele-imx` and
   `imx-boot-firmware-files` (D1, D2).

## Open questions

None at the moment.
