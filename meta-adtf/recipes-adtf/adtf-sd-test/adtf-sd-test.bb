SUMMARY = "Tests the microSD card for the ADTF TRDC split of the DRAM"
DESCRIPTION = "adtf-sd-test reads and writes the microSD card, and makes \
the SD driver send a read to the cafe page (adtf_buggy), to check what \
the TRDC lets the SD controller do."
LICENSE = "MIT"
LIC_FILES_CHKSUM = "file://${COMMON_LICENSE_DIR}/MIT;\
md5=0835ade698e0bcf8506ecda2f7b4f302"

SRC_URI = "file://adtf-sd-test"
S = "${UNPACKDIR}"

inherit allarch

RDEPENDS:${PN} = "cafe-read"

do_install() {
    install -d ${D}${bindir}
    install -m 0755 ${S}/adtf-sd-test ${D}${bindir}/adtf-sd-test
}
