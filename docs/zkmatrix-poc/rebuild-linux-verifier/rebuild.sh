#!/bin/bash
# rebuild.sh: Rebuild the verifier from public sources and verify the hash.
# Usage: bash rebuild.sh NEW_FOLDER

set -euo pipefail
umask 022

CURRENT_STEP=""

print_step() {
    CURRENT_STEP="$1"
    echo "$CURRENT_STEP"
}

trap 'echo "Error at step: $CURRENT_STEP" >&2; exit 1' ERR

# --- Argument Handling ---

# Handle clean environment restart logic
# --clean-environment is only for the restart below; typed by hand it skips the cleaning
if [[ $# -eq 2 && "$1" == "--clean-environment" ]]; then
    NEW_FOLDER="$2"
elif [[ $# -ne 1 || "$1" == "--clean-environment" ]]; then
    echo "Usage: $0 NEW_FOLDER" >&2
    exit 2
else
    NEW_FOLDER="$1"
    
    # Resolve script path for exec
    unset CDPATH
    SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
    SCRIPT_PATH="$SCRIPT_DIR/$(basename "${BASH_SOURCE[0]}")"
    
    # Build environment array for clean start
    CLEAN_ENV=()
    CLEAN_ENV+=("PATH=$PATH")
    CLEAN_ENV+=("HOME=${HOME:-/}")
    if [[ -n "${TMPDIR:-}" ]]; then
        CLEAN_ENV+=("TMPDIR=$TMPDIR")
    fi
    CLEAN_ENV+=("LANG=C")
    
    # git reads its certificate file only from its own variable
    if [[ -z "${GIT_SSL_CAINFO:-}" ]]; then
        if [[ -n "${CURL_CA_BUNDLE:-}" ]]; then
            GIT_SSL_CAINFO="$CURL_CA_BUNDLE"
        elif [[ -n "${SSL_CERT_FILE:-}" ]]; then
            GIT_SSL_CAINFO="$SSL_CERT_FILE"
        fi
    fi

    # Add proxy and SSL vars if set
    for var in https_proxy HTTPS_PROXY http_proxy HTTP_PROXY all_proxy ALL_PROXY no_proxy NO_PROXY SSL_CERT_FILE SSL_CERT_DIR CURL_CA_BUNDLE GIT_SSL_CAINFO; do
        if [[ -n "${!var:-}" ]]; then
            CLEAN_ENV+=("$var=${!var}")
        fi
    done
    
    # Restart with clean environment
    exec env -i "${CLEAN_ENV[@]}" "$BASH" --noprofile --norc "$SCRIPT_PATH" --clean-environment "$NEW_FOLDER"
fi

print_step "Checking the folder name"

# Check for spaces in path (refuse)
if [[ "$NEW_FOLDER" == *" "* ]]; then
    echo "Error: Path must not contain spaces." >&2
    exit 2
fi

# Validate path characters: letters, digits, /, ., _, -
if ! [[ "$NEW_FOLDER" =~ ^[a-zA-Z0-9/._-]+$ ]]; then
    echo "Error: Path contains invalid characters. Only letters, digits, /, ., _ and - are allowed." >&2
    exit 2
fi

# Resolve to absolute path without links
if [[ "$NEW_FOLDER" != /* ]]; then
    NEW_FOLDER="$(pwd)/$NEW_FOLDER"
fi

PARENT_DIR="$(dirname "$NEW_FOLDER")"

# Check if parent folder exists
if [[ ! -d "$PARENT_DIR" ]]; then
    echo "Error: Parent folder $PARENT_DIR does not exist." >&2
    exit 2
fi

REAL_PARENT="$(cd -- "$PARENT_DIR" && pwd -P)"
NEW_FOLDER="${REAL_PARENT}/$(basename "$NEW_FOLDER")"

# Check the full path too: the current folder or a link may have added other characters
if ! [[ "$NEW_FOLDER" =~ ^[a-zA-Z0-9/._-]+$ ]]; then
    echo "Error: Full path $NEW_FOLDER contains invalid characters. Only letters, digits, /, ., _ and - are allowed." >&2
    exit 2
fi

if [[ -e "$NEW_FOLDER" ]]; then
    echo "Error: $NEW_FOLDER already exists. Refusing to proceed." >&2
    exit 1
fi

# --- Environment Checks ---
print_step "Environment checks"

if ! uname -m | grep -q 'x86_64'; then
    echo "Error: Machine is not x86_64." >&2
    exit 1
fi

if ! uname -s | grep -q 'Linux'; then
    echo "Error: Machine is not Linux." >&2
    exit 1
fi

MISSING_CMDS=()
for cmd in bwrap curl git tar xz zstd sha256sum awk; do
    if ! command -v "$cmd" &>/dev/null; then
        MISSING_CMDS+=("$cmd")
    fi
done

if [[ ${#MISSING_CMDS[@]} -gt 0 ]]; then
    echo "Error: Missing commands: ${MISSING_CMDS[*]}" >&2
    exit 1
fi

# Make sure that these programs start in the clean environment
for prog in git curl tar bwrap xz zstd sha256sum awk; do
    if [[ "$prog" == "awk" ]]; then
        if ! "$prog" 'BEGIN{}' &>/dev/null; then
            echo "Error: $prog does not start in a clean environment." >&2
            echo "If it is a wrapper that needs its own variables, put the real program first in PATH." >&2
            exit 1
        fi
    else
        if ! "$prog" --version &>/dev/null; then
            echo "Error: $prog does not start in a clean environment." >&2
            echo "If it is a wrapper that needs its own variables, put the real program first in PATH." >&2
            exit 1
        fi
    fi
done

# Check bwrap version
BWRAP_HELP=$(bwrap --help 2>&1 || true)
if [[ "$BWRAP_HELP" != *"--clearenv"* ]]; then
    echo "Error: A newer bubblewrap (0.5 or newer) is needed." >&2
    exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
PACKAGES_SHA="$SCRIPT_DIR/packages.sha256"

if [[ ! -f "$PACKAGES_SHA" ]]; then
    echo "Error: packages.sha256 not found beside the script." >&2
    exit 1
fi

# Validate filenames in packages.sha256
PKG_FILES=()
VALID_LINE_PATTERN='^[0-9a-f]{64}  (.+)$'
while IFS= read -r line; do
    if [[ -z "$line" ]]; then
        echo "Error: Empty line in packages.sha256." >&2
        exit 1
    fi
    
    # Check format using variable for pattern
    if ! [[ "$line" =~ $VALID_LINE_PATTERN ]]; then
        echo "Error: Invalid line in packages.sha256: $line" >&2
        exit 1
    fi
    
    fname="${BASH_REMATCH[1]}"
    
    # Check for dots or dashes at start
    if [[ "$fname" == .* || "$fname" == -* ]]; then
        echo "Error: Invalid filename in packages.sha256: $fname" >&2
        exit 1
    fi
    
    # Check allowed characters: letters, digits, . + _ : -
    if ! [[ "$fname" =~ ^[a-zA-Z0-9._:+-]+$ ]]; then
        echo "Error: Invalid filename in packages.sha256: $fname" >&2
        exit 1
    fi
    
    PKG_FILES+=("$fname")
done < "$PACKAGES_SHA"

if [[ ${#PKG_FILES[@]} -eq 0 ]]; then
    echo "Error: Empty list of packages." >&2
    exit 1
fi

# --- Create Folder and Env ---
print_step "Creating folder"
mkdir -- "$NEW_FOLDER"
REAL_NEW_FOLDER="$(cd -- "$NEW_FOLDER" && pwd -P)"
NEW_FOLDER="$REAL_NEW_FOLDER"

mkdir -p -- "$NEW_FOLDER/out/home" "$NEW_FOLDER/.home" "$NEW_FOLDER/cargo" "$NEW_FOLDER/rust" "$NEW_FOLDER/downloads"

export HOME="$NEW_FOLDER/out/home"
export TMPDIR="$NEW_FOLDER/out/tmp-build"
mkdir -p -- "$TMPDIR"

# --- Step 4: Download Arch Packages ---
print_step "Downloading Arch packages"
DOWNLOADS_DIR="$NEW_FOLDER/downloads"
CURL_CONFIG="$NEW_FOLDER/downloads.curl"

encode_url() {
    local s="$1"
    s="${s//+/%2B}"
    s="${s//:/%3A}"
    echo "$s"
}

# Write curl config file
> "$CURL_CONFIG"
for fname in "${PKG_FILES[@]}"; do
    l="${fname:0:1}"
    
    # Extract NAME: FILE without last three dash-separated parts
    # Remove shortest ending that begins with a dash, three times
    local_name="$fname"
    if [[ "$local_name" == *-* ]]; then
        local_name="${local_name%-*}"
    else
        echo "Error: Cannot parse package name from $fname (no dash)" >&2
        exit 1
    fi
    if [[ "$local_name" == *-* ]]; then
        local_name="${local_name%-*}"
    else
        echo "Error: Cannot parse package name from $fname (only one dash)" >&2
        exit 1
    fi
    if [[ "$local_name" == *-* ]]; then
        local_name="${local_name%-*}"
    else
        echo "Error: Cannot parse package name from $fname (only two dashes)" >&2
        exit 1
    fi
    
    enc_name=$(encode_url "$local_name")
    enc_fname=$(encode_url "$fname")
    
    url="https://archive.archlinux.org/packages/$l/$enc_name/$enc_fname"
    dest="$DOWNLOADS_DIR/$fname"
    
    echo "url = \"$url\"" >> "$CURL_CONFIG"
    echo "output = \"$dest\"" >> "$CURL_CONFIG"
done

# Download all packages in one call
curl -q \
    --config "$CURL_CONFIG" \
    --parallel \
    --parallel-max 8 \
    --fail \
    --fail-early \
    --location \
    --silent \
    --show-error \
    --retry 5 \
    --retry-delay 3 \
    --proto "=https" \
    --tlsv1.2 \
    --connect-timeout 30 \
    --speed-limit 1000 \
    --speed-time 60

rm -f "$CURL_CONFIG"

print_step "Verifying package hashes"
if ! (cd -- "$DOWNLOADS_DIR" && sha256sum --check --strict --quiet "$PACKAGES_SHA"); then
    echo "Error: Hash verification failed for packages." >&2
    exit 1
fi

# --- Step 5: Download Rust ---
print_step "Downloading Rust"
RUST_URL="https://static.rust-lang.org/dist/rust-1.96.0-x86_64-unknown-linux-gnu.tar.xz"
RUST_FILE="rust-1.96.0-x86_64-unknown-linux-gnu.tar.xz"
RUST_SHA="c295047583a56238ea06b43f849f4b877fa12bfd4c7103f8d9a74c94c9c4e108"
RUST_DEST="$DOWNLOADS_DIR/$RUST_FILE"

# Use -q as first arg to ignore user config
curl -q -fsSL --retry 3 --retry-delay 5 --proto '=https' --tlsv1.2 \
   --connect-timeout 30 \
   --speed-limit 1000 \
   --speed-time 60 \
   -o "$RUST_DEST" "$RUST_URL"

print_step "Verifying Rust hash"
CURRENT_RUST_SHA=$(sha256sum "$RUST_DEST" | awk '{print $1}')
if [[ "$CURRENT_RUST_SHA" != "$RUST_SHA" ]]; then
    echo "Error: Rust hash mismatch." >&2
    exit 1
fi

# --- Step 6: Fetch Source (Sparse Checkout) ---
print_step "Fetching Git source"
SOURCE_DIR="$NEW_FOLDER/out/source"
mkdir -p -- "$SOURCE_DIR"

GIT_TEMP="$NEW_FOLDER/.git-temp"
rm -rf -- "$GIT_TEMP"
mkdir -p -- "$GIT_TEMP"

cd -- "$GIT_TEMP"
# Disable global/system config and password prompts BEFORE git init
export GIT_CONFIG_SYSTEM=/dev/null
export GIT_CONFIG_GLOBAL=/dev/null
export GIT_TERMINAL_PROMPT=0
export GIT_ATTR_NOSYSTEM=1
export GIT_HTTP_LOW_SPEED_LIMIT=1000
export GIT_HTTP_LOW_SPEED_TIME=60

git init -q -b main
git config core.attributesFile /dev/null
git config core.hooksPath /dev/null
git remote add origin https://github.com/VictorRielly/IntelligenceRegulation.git
git fetch --depth 1 --filter=blob:none origin 2cf21334f0ab1243c196661edd4d1d35d3377616

FETCHED_COMMIT=$(git rev-parse FETCH_HEAD)

if [[ "$FETCHED_COMMIT" != "2cf21334f0ab1243c196661edd4d1d35d3377616" ]]; then
    echo "Error: Fetched commit ID mismatch." >&2
    exit 1
fi

git sparse-checkout init --cone
git sparse-checkout set --no-cone /ops/zkp-mvp/gpu-metal/
git checkout -q FETCH_HEAD

GIT_STATUS_OUTPUT=$(git status --porcelain)
if [[ -n "$GIT_STATUS_OUTPUT" ]]; then
    echo "Error: Working tree not clean after sparse checkout." >&2
    exit 1
fi

# Move the folder ops from the temporary git folder into NEW_FOLDER/out/source
mv -- "$GIT_TEMP/ops" "$SOURCE_DIR/"

cd -- "$NEW_FOLDER"
rm -rf -- "$GIT_TEMP"

# --- Step 7: Unpack Arch Packages ---
print_step "Unpacking Arch packages"
SYSTEM_DIR="$NEW_FOLDER/system"
mkdir -p -- "$SYSTEM_DIR"

for fname in "${PKG_FILES[@]}"; do
    tar --zstd -xf "$DOWNLOADS_DIR/$fname" \
        --no-same-owner \
        --exclude='.PKGINFO' \
        --exclude='.BUILDINFO' \
        --exclude='.MTREE' \
        --exclude='.INSTALL' \
        --exclude='.CHANGELOG' \
        -C "$SYSTEM_DIR"
done

# Check links
for link in bin lib lib64 sbin; do
    if [[ ! -L "$SYSTEM_DIR/$link" ]]; then
        echo "Error: Missing link $link in system dir." >&2
        exit 1
    fi
done

# Create empty folders if missing
for dir in proc dev tmp home; do
    mkdir -p -- "$SYSTEM_DIR/$dir"
done

# Create the mount point folder (same absolute path as NEW_FOLDER) inside SYSTEM_DIR
MOUNT_POINT_PATH="$NEW_FOLDER"
if [[ ! -d "$SYSTEM_DIR$MOUNT_POINT_PATH" ]]; then
    mkdir -p -- "$SYSTEM_DIR$MOUNT_POINT_PATH"
fi

# Create out, rust, cargo below the mount point because system is read-only
mkdir -p -- "$SYSTEM_DIR$MOUNT_POINT_PATH/out" \
           "$SYSTEM_DIR$MOUNT_POINT_PATH/rust" \
           "$SYSTEM_DIR$MOUNT_POINT_PATH/cargo"

# --- Step 8: Install Rust ---
print_step "Installing Rust"
RUST_INSTALL_DIR="$NEW_FOLDER/rust"

RUST_UNPACK="$NEW_FOLDER/.rust-unpack"
rm -rf -- "$RUST_UNPACK"
mkdir -p -- "$RUST_UNPACK"
tar -xJf "$RUST_DEST" -C "$RUST_UNPACK"

env -i \
    PATH="$PATH" \
    HOME="$NEW_FOLDER/.home" \
    TMPDIR="$TMPDIR" \
    LANG=C \
    "$RUST_UNPACK"/rust-1.96.0-x86_64-unknown-linux-gnu/install.sh \
    --prefix="$RUST_INSTALL_DIR" \
    --components=rustc,cargo,rust-std-x86_64-unknown-linux-gnu \
    --disable-ldconfig

rm -rf -- "$RUST_UNPACK"

# --- Step 9: Prepare Workspace and Fetch Cargo Deps ---
print_step "Preparing workspace and fetching dependencies"
OUT_DIR="$NEW_FOLDER/out"
mkdir -p -- "$OUT_DIR"

SOURCE_ROOT="$OUT_DIR/source"
MANIFEST="$SOURCE_ROOT/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml"

if [[ ! -f "$MANIFEST" ]]; then
    echo "Error: Source manifest not found at $MANIFEST" >&2
    exit 1
fi

WORKSPACE_CARGO="$OUT_DIR/Cargo.toml"
cat > "$WORKSPACE_CARGO" <<'TOML'
[workspace]
members = ["source/ops/zkp-mvp/gpu-metal/hashline"]
resolver = "2"
exclude = [
    "source/ops/zkp-mvp/gpu-metal/zkp-core",
    "source/ops/zkp-mvp/gpu-metal/wide/native",
    "source/ops/zkp-mvp/gpu-metal/multiproof",
    "source/ops/zkp-mvp/gpu-metal/private-block-kernel",
    "source/ops/zkp-mvp/gpu-metal/private-block-kernel-shaped",
]
TOML

awk '
    /^\[/ { release = ($0 == "[profile.release]") }
    release { print }
' "$MANIFEST" >> "$WORKSPACE_CARGO"

cp -- "$(dirname "$MANIFEST")/Cargo.lock" "$OUT_DIR/Cargo.lock"

CARGO_HOME="$NEW_FOLDER/cargo"
mkdir -p -- "$CARGO_HOME"

export CARGO_HOME
export PATH="$RUST_INSTALL_DIR/bin:$PATH"

# Prepare env array for cargo fetch
FETCH_ENV_ARGS=()
FETCH_ENV_ARGS+=("PATH=$PATH")
FETCH_ENV_ARGS+=("HOME=$NEW_FOLDER/.home")
FETCH_ENV_ARGS+=("TMPDIR=$TMPDIR")
FETCH_ENV_ARGS+=("CARGO_HOME=$CARGO_HOME")
FETCH_ENV_ARGS+=("LANG=C")

# Add proxy and SSL vars if set
for var in https_proxy HTTPS_PROXY http_proxy HTTP_PROXY all_proxy ALL_PROXY no_proxy NO_PROXY SSL_CERT_FILE SSL_CERT_DIR; do
    if [[ -n "${!var:-}" ]]; then
        FETCH_ENV_ARGS+=("$var=${!var}")
    fi
done

if [[ -n "${GIT_SSL_CAINFO:-}" ]]; then
    FETCH_ENV_ARGS+=("CARGO_HTTP_CAINFO=$GIT_SSL_CAINFO")
fi

# Run cargo fetch from / so that no settings of parent folders are read
(
    cd /
    env -i "${FETCH_ENV_ARGS[@]}" cargo fetch --locked --target x86_64-unknown-linux-gnu --manifest-path "$WORKSPACE_CARGO"
)

# --- Step 10/11: Build inside bwrap ---
print_step "Building verifier in sandbox"

# Check for old program artifacts
if [[ -e "$OUT_DIR/bin" || -L "$OUT_DIR/bin" || -e "$OUT_DIR/.binaries" || -L "$OUT_DIR/.binaries" || -e "$OUT_DIR/target" || -L "$OUT_DIR/target" ]]; then
    echo "Error: out/bin, out/.binaries, or out/target already exists. Refusing to proceed." >&2
    exit 1
fi

HOME_DIR="$OUT_DIR/home"
mkdir -p -- "$HOME_DIR"

INNER_SCRIPT="$OUT_DIR/build_inner.sh"
cat > "$INNER_SCRIPT" <<'INNER_EOF'
#!/bin/bash
set -e

NEW_FOLDER="$1"
export SOURCE_DATE_EPOCH=1798133294
export ZERO_AR_DATE=1
export CARGO_INCREMENTAL=0
export CARGO_TARGET_DIR="$NEW_FOLDER/out/target"
export CARGO_HOME="$NEW_FOLDER/cargo"
export HOME="$NEW_FOLDER/out/home"

rust_sysroot=$(rustc --print sysroot)

CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037%s\037%s\037%s\037%s' \
    "--remap-path-prefix=$CARGO_TARGET_DIR=/target" \
    "--remap-path-prefix=$NEW_FOLDER/out=/zk60-build" \
    "--remap-path-prefix=$HOME=/build-user" \
    "--remap-path-prefix=${CARGO_HOME}=/cargo" \
    "--remap-path-prefix=$rust_sysroot=/rust")

export CARGO_ENCODED_RUSTFLAGS
export RUSTC_WRAPPER=
export RUSTC_WORKSPACE_WRAPPER=

cd -- "$NEW_FOLDER/out"

MANIFEST="$NEW_FOLDER/out/source/ops/zkp-mvp/gpu-metal/hashline/Cargo.toml"

cargo build \
    --manifest-path "$MANIFEST" \
    --release \
    --locked \
    --offline \
    --example zk60_classify \
    --jobs 4 \
    --no-default-features

STAGED="$NEW_FOLDER/out/.binaries"
mkdir -p -- "$STAGED"
cp -- "$CARGO_TARGET_DIR/release/examples/zk60_classify" "$STAGED/verifier"
chmod 755 "$STAGED/verifier"

# Check if out/bin exists before moving
if [[ -e "$NEW_FOLDER/out/bin" || -L "$NEW_FOLDER/out/bin" ]]; then
    echo "Error: out/bin already exists in inner script." >&2
    exit 1
fi

mv -T -- "$STAGED" "$NEW_FOLDER/out/bin"

echo "Build finished successfully."
INNER_EOF

chmod +x "$INNER_SCRIPT"

TARGET_DIR="$OUT_DIR/target"
mkdir -p -- "$TARGET_DIR"

bwrap \
    --unshare-all \
    --die-with-parent \
    --clearenv \
    --ro-bind "$SYSTEM_DIR" / \
    --proc /proc \
    --dev /dev \
    --tmpfs /tmp \
    --bind "$OUT_DIR" "$NEW_FOLDER/out" \
    --ro-bind "$RUST_INSTALL_DIR" "$NEW_FOLDER/rust" \
    --ro-bind "$CARGO_HOME" "$NEW_FOLDER/cargo" \
    --setenv HOME "$HOME_DIR" \
    --setenv PATH "$RUST_INSTALL_DIR/bin:/usr/bin" \
    --setenv LANG "C" \
    --chdir "$NEW_FOLDER/out" \
    /usr/bin/bash "$INNER_SCRIPT" "$NEW_FOLDER"

# --- Step 12: Verify Hash ---
print_step "Verifying output hash"

BUILT_BIN="$OUT_DIR/bin/verifier"

if [[ ! -f "$BUILT_BIN" ]]; then
    echo "Error: Built verifier not found." >&2
    exit 1
fi

BUILT_SHA=$(sha256sum "$BUILT_BIN" | awk '{print $1}')
EXPECTED_SHA="146630343e24ffc98bb8b3ccc344d74e42f9727c5fc8389905a961771e92c599"

if [[ "$BUILT_SHA" == "$EXPECTED_SHA" ]]; then
    echo "SAME hash $BUILT_SHA commit 2cf21334f0ab1243c196661edd4d1d35d3377616 file $BUILT_BIN"
    exit 0
else
    echo "DIFFERENT built $BUILT_SHA expected $EXPECTED_SHA"
    exit 1
fi
