# syntax=docker/dockerfile:1
FROM --platform=linux/amd64 ubuntu:24.04@sha256:541f4bc68ba6724c7bbf055e3f8e9fd1be134f690a5521a22e7904249ed82f09

# Install dependencies
RUN apt-get update && \
    DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    bubblewrap ca-certificates curl gawk git xz-utils zstd && \
    rm -rf /var/lib/apt/lists/*

# Download oven
ADD --checksum=sha256:99198a9a7d49a1a439b7a59111c75a50bd64272eb0a371f1e16bd2e1f83cedfc --chmod=755 \
    https://gitlab.com/AOkDac/cakeOS/-/releases/v0.8.9/downloads/oven-v0.8.9-x86_64-linux-musl \
    /usr/local/bin/oven

# Copy guide files
COPY rebuild.sh packages.sha256 tools.cake.toml check.sh /guide/

# Create user and work directory
RUN useradd -m -d /home/checker checker && \
    mkdir -p /work && \
    chown -R checker:checker /work

USER checker
WORKDIR /work
ENTRYPOINT ["bash","/guide/check.sh"]
