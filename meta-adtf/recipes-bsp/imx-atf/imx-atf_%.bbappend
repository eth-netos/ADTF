# Build TF-A from the imx-atf submodule instead of GitHub: the newest
# commit on SRCBRANCH in the submodule. Uncommitted changes are not built.
# The recipe's own patches are still applied on top.
ATF_SRC = "git://${ADTF_REPO_ROOT}/imx-atf;protocol=file"
SRCBRANCH = "adtf"
SRCREV = "${AUTOREV}"

# 1: the ADTF split of the DRAM into TRDC regions for Linux, TF-A and DMA;
# 0: NXP's original TRDC configuration (plat/imx/imx93/trdc_config.h). Set
# in the imx93-frdm fragment.
ADTF_TRDC_DRAM_SPLIT ??= "1"
EXTRA_OEMAKE += "ADTF_TRDC_DRAM_SPLIT=${ADTF_TRDC_DRAM_SPLIT}"

# 1: TF-A logs the EL3 page tables and every TRDC register write, for the
# Sockeye model in sockeye/specs/nxp/imx93 (plat/imx/imx93/adtf_log.c).
ADTF_TRDC_LOG ??= "0"
EXTRA_OEMAKE += "ADTF_TRDC_LOG=${ADTF_TRDC_LOG}"
