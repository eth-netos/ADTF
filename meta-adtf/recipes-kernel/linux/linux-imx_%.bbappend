# Build the kernel from the linux submodule instead of GitHub: the newest
# commit on SRCBRANCH in the submodule. Uncommitted changes are not built.
# Patches in the recipe's SRC_URI would still be applied on top (there are
# none at the pinned meta-freescale revision).
LINUX_IMX_SRC = "git://${ADTF_REPO_ROOT}/linux;protocol=file;\
branch=${SRCBRANCH}"
SRCBRANCH = "lf-6.18.y"
SRCREV = "${AUTOREV}"
