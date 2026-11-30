FROM ubuntu:24.04

ARG DEBIAN_FRONTEND=noninteractive

# ---- system, Yocto, i.MX93 build, and devboard packages ----
# g++-14 completes the partial GCC 14 that emacs-nox pulls in (through
# libgccjit0 and libgcc-14-dev). Without it, clang picks GCC 14, finds no
# C++ headers for it, and OpenEmbedded's sanity check fails.
# CBMC comes from its upstream release, because Ubuntu's is outdated.
RUN apt-get update \
 && apt-get install --no-install-recommends -y \
      cloc poppler-utils racket z3 \
      less nano emacs-nox time tree \
      libgmp-dev opam pkg-config cmake clang g++-14 \
      build-essential chrpath cpio debianutils diffstat file gawk gcc git \
      iputils-ping libacl1 locales python3 python3-git python3-jinja2 \
      python3-pexpect python3-pip python3-subunit repo socat texinfo \
      unzip wget xz-utils zstd lz4 \
      bc bison bmap-tools ca-certificates crossbuild-essential-arm64 curl \
      device-tree-compiler flex gnupg libcrypt-dev libssl-dev libusb-1.0-0 \
      minicom picocom python3-cryptography python3-dev python3-pyelftools \
      python3-serial python3-setuptools rsync swig u-boot-tools \
 && curl -fsSLo /tmp/cbmc.deb \
      "https://github.com/diffblue/cbmc/releases/download/cbmc-6.8.0/ubuntu-24.04-cbmc-6.8.0-Linux.deb" \
 && apt-get install -y /tmp/cbmc.deb \
 && rm /tmp/cbmc.deb \
 && locale-gen en_US.UTF-8 \
 && rm -rf /var/lib/apt/lists/* \
 && raco setup --fail-fast --no-docs

# ---- runtime environment for all users and shells ----
ENV LANG=en_US.UTF-8 \
    LC_ALL=en_US.UTF-8 \
    PATH=/home/ubuntu/.local/bin:/home/ubuntu/.cargo/bin:/home/ubuntu/.elan/bin:/home/ubuntu/tools/bitbake/bin:${PATH}

RUN echo "export PATH=\"$PATH\"" > /etc/profile.d/docker-path.sh

USER ubuntu
WORKDIR /home/ubuntu

# ---- non-apt software, installed by and for the ubuntu user ----
# Everything below lives in /home/ubuntu, so the ubuntu user can update or
# modify it. At runtime, /home/ubuntu is a volume: Docker copies these files
# into it only when the container is created with an empty home volume.
# Rust, Elan/Lake (no toolchain), Rosette, uuu and the VS Code CLI:
RUN curl --proto '=https' --tlsv1.2 -fsSL https://sh.rustup.rs \
      | sh -s -- -y --no-modify-path --default-toolchain stable \
          --component rustfmt --target aarch64-unknown-linux-gnu \
 && curl --proto '=https' --tlsv1.2 -fsSL https://elan.lean-lang.org/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none \
 && raco pkg install --scope user --fail-fast --auto --no-docs rosette \
 && mkdir -p /home/ubuntu/.local/bin \
 && curl -fsSLo /home/ubuntu/.local/bin/uuu \
      "https://github.com/nxp-imx/mfgtools/releases/latest/download/uuu" \
 && chmod +x /home/ubuntu/.local/bin/uuu \
 && curl -fsSL \
      "https://code.visualstudio.com/sha/download?build=stable&os=cli-alpine-x64" \
      | tar -xz -C /home/ubuntu/.local/bin code

# BitBake and the bitbake-setup top directory, as described in
# doc/building/building_imx93_images.md (decisions D10 and D16).
RUN git clone https://github.com/openembedded/bitbake.git \
      /home/ubuntu/tools/bitbake \
 && git -C /home/ubuntu/tools/bitbake -c advice.detachedHead=false \
      checkout yocto-6.0.2 \
 && bitbake-setup settings set --global default top-dir-prefix /home/ubuntu \
 && bitbake-setup settings set --global default top-dir-name yocto-builds
