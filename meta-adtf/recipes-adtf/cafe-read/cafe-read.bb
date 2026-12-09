SUMMARY = "Reads the first bytes of the ADTF cafe page"
DESCRIPTION = "cafe-read prints the start of /proc/adtf_cafe, the 2 MiB \
block of kernel memory that drivers/misc/adtf_cafe.c in the ADTF linux \
submodule allocates and marks with 0xCAFE."
LICENSE = "MIT"
LIC_FILES_CHKSUM = "file://${COMMON_LICENSE_DIR}/MIT;\
md5=0835ade698e0bcf8506ecda2f7b4f302"

SRC_URI = "file://cafe-read"
S = "${UNPACKDIR}"

inherit allarch

do_install() {
    install -d ${D}${bindir}
    install -m 0755 ${S}/cafe-read ${D}${bindir}/cafe-read
}
