FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04

# System dependencies for Lean 4 / Lake / Mathlib cache
RUN apt-get update \
    && export DEBIAN_FRONTEND=noninteractive \
    && apt-get install -y --no-install-recommends \
        build-essential \
        ca-certificates \
        curl \
        git \
        libgmp-dev \
        python3 \
        zstd \
    && apt-get clean \
    && rm -rf /var/lib/apt/lists/*

USER vscode

ENV ELAN_HOME=/home/vscode/.elan
ENV PATH=${ELAN_HOME}/bin:${PATH}

RUN mkdir -p ${ELAN_HOME}/toolchains

# Install elan (the Lean version manager). Toolchains are installed on demand,
# so the project's `lean-toolchain` file decides which Lean version is used.
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none