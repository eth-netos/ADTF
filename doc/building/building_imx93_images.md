# Building Linux images for the FRDM i.MX93 board

Living planning document: decisions, verified facts, the build procedure,
and open questions. Nothing has been built yet.

Status as of 2026-11-30: planning; BitBake is downloaded to
`~/tools/bitbake` (D16); `meta-adtf` has its `layer.conf`, fragment,
`bitbake-setup` configuration and the `.bbappend` files for TF-A and
Linux; steps 1, 3 and 6 of the build procedure have been tested (with a
workaround for Q16), and TF-A and Linux fetch and unpack from their
submodules; no build started.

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
    (step 5 of the build procedure). Nothing committed to this
    repo may set `ACCEPT_FSL_EULA`, enable that fragment, or record anyone's
    acceptance. Agents never enable the fragment.
    Enabling the fragment only changes `$BUILDDIR/conf/toolcfg.conf`
    (step 5 of the build procedure). The build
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
  the Wi-Fi machine features and `optee` (D15). See step 4 of the build
  procedure.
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
- Per-person settings that should survive `bitbake-setup update` go into
  `~/yocto-builds/site.conf` (created once, never overwritten) rather
  than `$BUILDDIR/conf/local.conf`.
- `bitbake-setup` itself runs from `~/tools/bitbake` (D16). The build then
  uses the copy that `bitbake-setup` clones into
  `~/yocto-builds/imx93-frdm/layers/bitbake`, at the same commit.
- Tested on 2026-11-27 (step 3 of the build procedure): `init` took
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
(`acfe02fa3`, BitBake 2.18.0), and goes first on `PATH` (step 1 of the
build procedure). This works the same in a future container without
`/opt/bitbake`, lets BitBake write `pyshtables.py` into its own
installation directory (checked: `lib/bb/pysh/pyshtables.py`, ignored by
BitBake's git, nothing written to the current directory), and allows
switching versions with `git checkout` without a new container.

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

D21. **The distro is `poky`** (resolves Q4), the Yocto Project's
reference distro from `meta-yocto/meta-poky` (MIT), set in the
`meta-adtf` fragment. In our setup it gives `sysvinit` as the init system
(`nodistro` would default to `systemd`), `glibc`, `rpm` as the build's
internal package format, and hash equivalence (`OEEquivHash`), which
helps reuse cached results after small changes. Checked with
`bitbake-getvar` on 2026-11-30.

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
  out (see step 4 of the build procedure).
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

This matters for `linux`. Right now its pinned commit is the tip of
`lf-6.18.y`, the default branch of nxp-imx/linux-imx, so even a plain
`git submodule update --init` would give a shallow clone. As soon as NXP
pushes to `lf-6.18.y`, or our own branch is pinned, a plain update would
download the full kernel history (several GB). Hence `update = none` for
`linux` (D7).

## Build procedure

Incomplete: step 6 currently needs a workaround (Q16). Steps 1, 3 and 6
have been tested. Commands run from the root of this repo unless stated
otherwise.

**Layer set:** `bitbake` and `openembedded-core` at tag `yocto-6.0.2`
("wrynose", the revisions `imx-6.18.37-2.1.0.xml` pins), `meta-yocto` at
`yocto-6.0.2` for the `poky` distro (MIT, D21),
`meta-freescale` on `wrynose` (D5), and `meta-adtf` (D8). No `meta-imx`,
`meta-nxp-*`, `meta-qt6`, `meta-browser` and so on. `meta-openembedded`
and `meta-arm` are not needed for a minimal image; they are only added if
parsing shows they are required.

**Linux source** (D9): after cloning this repo, get the `linux` submodule
with exactly this command (a plain `git submodule update --init` or
`git clone --recurse-submodules` skips it, see "Shallow submodules"):

```
git submodule update --init --depth 1 --checkout linux
```

Tested on a fresh clone of this repo on 2026-11-30: one commit at
`6e694eda4`, 94 s, 286 MB of git data.

**Directory layout** (D10): top directory `~/yocto-builds`, setup
directory `~/yocto-builds/imx93-frdm` with `layers/`, `build/` and
`config/`; downloads in `~/yocto-builds/.bitbake-setup-downloads` and
sstate in `~/yocto-builds/.sstate-cache`, shared by all setups.

1. **Get BitBake** (once per home directory, D16; done on 2026-11-27):

   ```
   mkdir -p ~/tools
   git clone https://github.com/openembedded/bitbake.git ~/tools/bitbake
   git -C ~/tools/bitbake checkout yocto-6.0.2
   ```

   In every new shell (or in `~/.bashrc`), put it first on `PATH`, then
   check that it is the one found and that it has the right version:

   ```
   export PATH="$HOME/tools/bitbake/bin:$PATH"
   which bitbake bitbake-setup  # expect ~/tools/bitbake/bin/... for both
   bitbake --version            # expect: BitBake Build Tool Core version 2.18.0
   git -C ~/tools/bitbake describe --tags   # expect: yocto-6.0.2
   ```

2. **Tell `bitbake-setup` where the top directory is** (once per person,
   stored in `~/.config/bitbake-setup/settings.conf`):

   ```
   bitbake-setup settings set --global default top-dir-prefix "$HOME"
   bitbake-setup settings set --global default top-dir-name yocto-builds
   ```

3. **Set up the layers and the build directory** (once), using the
   configuration `meta-adtf/bitbake-setup/imx93-frdm.conf.json` (D10):

   ```
   bitbake-setup init --non-interactive --no-init-vscode \
       meta-adtf/bitbake-setup/imx93-frdm.conf.json
   ```

   `--no-init-vscode` stops it from generating a VS Code workspace, which
   it otherwise does whenever the `code` command exists (the container
   has the VS Code CLI).

   This clones the layers into `~/yocto-builds/imx93-frdm/layers`, writes
   `bblayers.conf`, and enables the fragment `adtf/board/imx93-frdm`.
   Then, in every new shell:

   ```
   source ~/yocto-builds/imx93-frdm/build/init-build-env
   which bitbake  # expect ~/yocto-builds/imx93-frdm/layers/bitbake/bin/bitbake
   ```

   This exports `BUILDDIR=~/yocto-builds/imx93-frdm/build` (and sets
   `BBPATH` to the same directory, `scripts/oe-buildenv-internal` in
   `openembedded-core`), puts the setup's own BitBake copy (same commit as
   `~/tools/bitbake`) first on `PATH`, and changes into `$BUILDDIR`. The
   later steps refer to `$BUILDDIR`.

4. **Configuration.** The shared configuration is committed in the
   fragment `meta-adtf/conf/fragments/board/imx93-frdm.conf` (D8), which
   step 3 enables.

   `rm_work` (`openembedded-core/meta/classes/rm_work.bbclass`) deletes
   each recipe's work directory (unpacked sources and build objects, but
   not its `temp/` logs) once the recipe is built. It saves tens of GB.
   Recipes listed in `RM_WORK_EXCLUDE` keep theirs; the fragment lists
   `linux-imx` and `imx-atf` (D20).

   Per person, in `~/yocto-builds/site.conf`, below the `DL_DIR` and
   `SSTATE_DIR` lines that `bitbake-setup` writes there:

   ```
   BB_NUMBER_THREADS = "12"
   PARALLEL_MAKE = "-j 12"
   ```

5. **Accept the NXP EULA** for this build directory, only if you have read
   `~/yocto-builds/imx93-frdm/layers/meta-freescale/EULA` and accept it
   yourself (D6):

   ```
   bitbake-config-build enable-fragment freescale-layer/eula/accept-fsl-eula
   ```

   This changes only one file, `$BUILDDIR/conf/toolcfg.conf`, which is
   `~/yocto-builds/imx93-frdm/build/conf/toolcfg.conf`. The file is chosen
   by the environment, not by the current directory: the default
   `--confpath` of `bitbake-config-build` is `$BBPATH/conf/toolcfg.conf`,
   and step 3's `init-build-env` set `BBPATH` to `$BUILDDIR`. So run it in
   a shell where that `init-build-env` was sourced. It adds the
   fragment's name to the `OE_FRAGMENTS += "…"` line, next to
   `adtf/board/imx93-frdm` from step 3. Nothing is downloaded or built.
   From then on, every BitBake run in this build directory parses
   `meta-freescale/conf/fragments/eula/accept-fsl-eula.conf`, which sets
   `ACCEPT_FSL_EULA = "1"` (`openembedded-core/meta/conf/bitbake.conf`
   includes `conf/toolcfg.conf` and then applies `addfragments`). To check
   and to undo:

   ```
   bitbake-getvar ACCEPT_FSL_EULA
   bitbake-config-build disable-fragment freescale-layer/eula/accept-fsl-eula
   ```

6. **Check before the long build**: parse, and compute the dependency
   graph:

   ```
   bitbake -p
   bitbake -g core-image-minimal
   ```

   `-g` writes `pn-buildlist` and `task-depends.dot` into the current
   directory. Tested on 2026-11-27, with the sanity checks disabled for
   Q16 (`bitbake -R <file with INHERIT:remove = "sanity">`): parsing took
   36 s (1136 recipe files, 159 skipped, 0 errors), and `-g` took 9 s and
   listed 238 recipes. The license policy works: `firmware-ele-imx` and
   `imx-boot-firmware-files` are kept, `firmware-nxp-wifi` and the full
   `firmware-imx` are skipped, OP-TEE is gone, and the boot chain is
   `imx-atf`, `u-boot-imx`, `imx-boot` and `linux-imx`. A recipe whose
   license is incompatible is skipped, and the graph would fail if the
   image needed one, so the two exceptions are the only proprietary
   recipes in the build.

7. **Build** (D14), in `tmux` or with `nohup`, because it takes hours:

   ```
   bitbake core-image-minimal 2>&1 | tee build-core-image-minimal.log
   ```

8. **Review licenses after the build**: the rootfs's

   ```
   ~/yocto-builds/imx93-frdm/build/tmp/deploy/licenses/<image>/license.manifest
   ```

   and the recipes that went into `imx-boot`/`flash.bin`.

**Output:**

```
~/yocto-builds/imx93-frdm/build/tmp/deploy/images/imx93-11x11-lpddr4x-frdm/
```

containing `core-image-minimal-*.wic.zst` (+ `.bmap`) and the boot image
`imx-boot` / `flash.bin`. The path is `openembedded-core`'s default:
`TMPDIR ?= "${TOPDIR}/tmp"` (`TOPDIR` is the build directory),
`DEPLOY_DIR ?= "${TMPDIR}/deploy"` and
`DEPLOY_DIR_IMAGE ?= "${DEPLOY_DIR}/images/${MACHINE}"`
(`meta/conf/bitbake.conf`); neither `poky` nor our configuration changes
it. Getting the images onto the board is out of scope for now (D12).

## Open questions

Q16. **Host package conflict in the container:** OE's sanity check fails
     with "libgcc-14-dev is installed and not libstdc++-14-dev which will
     break clang native compiles". `emacs-nox` in
     `setup/adtf2-sandbox/docker/Dockerfile` pulls in `libgccjit0`, which
     depends on `libgcc-14-dev`, while the compiler is GCC 13. clang uses
     the newest GCC installation it finds, so it picks the incomplete
     GCC 14 and lacks C++ headers; this also affects the container's own
     `clang`, not only Yocto. It cannot be fixed inside the container
     (read-only root filesystem, no root). Options for the Dockerfile
     (Ubuntu 24.04 has no `build-essential`-like metapackage for GCC 14;
     sizes from the noble package index, 2026-11-30):
     (a) add `g++-14`, a complete GCC 14 C/C++ toolchain next to the
     default GCC 13 (pulls in `gcc-14`, `cpp-14` and `libstdc++-14-dev`,
     about 160 MB); (b) add only `libstdc++-14-dev` (21 MB); (c) drop
     `emacs-nox`. Then rebuild the image and container. Proposal: (a).
     Disabling the sanity checks is only a workaround for testing.
