# Only the main package is allowed by INCOMPATIBLE_LICENSE_EXCEPTIONS, and
# all files go into it. The default -src, -dbg, -dev, ... packages would be
# empty, and excluding them for their "Proprietary" license is a fatal QA
# error (incompatible-license), so the recipe does not create them.
PACKAGES = "${PN}"
