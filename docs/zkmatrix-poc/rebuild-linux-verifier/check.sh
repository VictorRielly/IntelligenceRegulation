#!/usr/bin/env bash
set -euo pipefail
umask 022

# Usage check
if [ "$#" -ne 0 ]; then
    echo "Usage: $0" >&2
    exit 2
fi

# Work directory check
WORK="/work/rebuild"
if [ ! -d /work ] || [ ! -r /work ] || [ ! -w /work ] || [ ! -x /work ]; then
    echo "Error: /work must be a folder that the user checker may read and write." >&2
    exit 2
fi
if [ -n "$(ls -A /work)" ]; then
    echo "Error: /work must be an empty folder. Start with a new one." >&2
    exit 2
fi
if [ -e "$WORK" ] || [ -L "$WORK" ]; then
    echo "Error: $WORK already exists." >&2
    exit 2
fi

# Read expected SHA
expected_sha=""
count=0
while IFS= read -r line; do
    if [[ "$line" =~ ^EXPECTED_SHA=\"([0-9a-f]{64})\"$ ]]; then
        expected_sha="${BASH_REMATCH[1]}"
        count=$((count + 1))
    fi
done < /guide/rebuild.sh

if [ "$count" -ne 1 ] || [ -z "$expected_sha" ]; then
    echo "Error: Could not find exactly one valid EXPECTED_SHA in /guide/rebuild.sh." >&2
    exit 2
fi

# Test bwrap
BOX="normal"
if ! bwrap --unshare-all --die-with-parent --ro-bind / / --proc /proc --dev /dev --tmpfs /tmp true >/dev/null 2>&1; then
    BOX="proot"
    echo "The normal closed box cannot start here (usual inside Docker). The weaker box, proot, will be used."
else
    echo "The normal closed box can start here."
fi

# Run rebuild.sh
set +e
bash /guide/rebuild.sh "$WORK" 2>&1 | tee /work/rebuild.log
exit_code=${PIPESTATUS[0]}
set -e

# Handle success
if [ "$exit_code" -eq 0 ]; then
    if [ -f "$WORK/out/bin/verifier" ]; then
        actual_sha=$(sha256sum "$WORK/out/bin/verifier" | awk '{print $1}')
        if [ "$actual_sha" == "$expected_sha" ]; then
            if [ "$BOX" == "proot" ]; then
                echo "The normal closed box did start after all."
            fi
            echo "SAME, built in the normal closed box: $expected_sha"
            exit 0
        fi
    fi
    echo "NOT SHOWN: the rebuild ended well, but its program is missing or different."
    exit 1
fi

last_line=$(tail -n 1 /work/rebuild.log)
if [[ "$last_line" == DIFFERENT* ]]; then
    echo "DIFFERENT, built in the normal closed box: see the line above"
    exit 1
fi

# Handle failure in normal box
if [ "$BOX" == "normal" ]; then
    echo "NOT SHOWN: the rebuild stopped, see the lines above."
    exit 1
fi

# Check conditions for proot fallback
not_shown() {
    echo "NOT SHOWN: the rebuild stopped, see the lines above."
    exit 1
}

last_line=$(tail -n 1 /work/rebuild.log)
if [ "$last_line" != "Error at step: Building verifier in sandbox" ]; then
    not_shown
fi

second_last_line=$(tail -n 2 /work/rebuild.log | head -n 1)
if [[ "$second_last_line" != bwrap:* ]]; then
    not_shown
fi

if [ ! -f "$WORK/out/build_inner.sh" ]; then
    not_shown
fi

if [ -e "$WORK/out/bin" ] || [ -L "$WORK/out/bin" ]; then
    not_shown
fi

if [ ! -d "$WORK/out/target" ] || [ -n "$(ls -A "$WORK/out/target")" ]; then
    not_shown
fi

if [ ! -x "$WORK/rust/bin/cargo" ]; then
    not_shown
fi

# Run oven
if ! oven shell --cache-dir /work/oven-cache --seal proot --record /work/oven-record.json --work "$WORK" --env "PATH=$WORK/rust/bin:/usr/bin" --env LANG=C /guide/tools.cake.toml -- bash "$WORK/out/build_inner.sh" "$WORK"; then
    echo "NOT SHOWN: the build in the weaker box failed."
    exit 1
fi

# Verify result
if [ ! -f "$WORK/out/bin/verifier" ]; then
    echo "NOT SHOWN: the build in the weaker box failed."
    exit 1
fi

actual_sha=$(sha256sum "$WORK/out/bin/verifier" | awk '{print $1}')

echo "The weaker box does not shut off the network and is no protection against a harmful program."

if [ "$actual_sha" == "$expected_sha" ]; then
    echo "SAME, built in the weaker box (proot): $expected_sha"
    exit 0
else
    echo "DIFFERENT: built $actual_sha, expected $expected_sha"
    exit 1
fi
