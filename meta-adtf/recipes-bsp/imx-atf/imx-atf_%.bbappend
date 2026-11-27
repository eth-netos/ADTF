# Build TF-A from the imx-atf submodule instead of GitHub: the newest
# commit on SRCBRANCH in the submodule. Uncommitted changes are not built.
# The recipe's own patches are still applied on top.
ATF_SRC = "git://${ADTF_REPO_ROOT}/imx-atf;protocol=file"
SRCBRANCH = "lf_v2.14"
SRCREV = "${AUTOREV}"
