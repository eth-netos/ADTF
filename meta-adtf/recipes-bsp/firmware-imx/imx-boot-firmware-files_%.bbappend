# Only the main package is allowed by INCOMPATIBLE_LICENSE_EXCEPTIONS, and
# all files go into it. The default -dbg, -dev, ... packages would be
# empty, and excluding them for their "Proprietary" license is a fatal QA
# error (incompatible-license), so the recipe does not create them.
PACKAGES = "${PN}"
# With the default "debug-with-srcpkg", do_package adds ${PN}-src to
# PACKAGES on its own, which would hit the same QA error.
PACKAGE_DEBUG_SPLIT_STYLE = "debug-without-src"
