#!/bin/bash
set -euo pipefail

if [[ $# -ne 3 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME\n' >&2
    exit 2
fi

bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
cache=$(cd "$3" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
native_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb
model_pin=b495191313d90bdf4ee25b10571ce16c50f22580
layout_pin=58cb73c834613227a4f72e36b9c88a72c4df35b6
native=ops/zkp-mvp/gpu-metal
closure=ZK60Formal/Lib/SegmentRun/JRunSoundClosure

for source in lean-toolchain ZK60Formal/{BlockW16U1Cover,JBlockVerify,JRunInst,ExecBlockFS,ExecBlockVerify,RunShapeShieldU1}.lean \
    "$closure"/{SBVer,SBIb}.lean; do
    git -C "$repo" show "$model_pin:formal/$source" | cmp - "$model/$source"
done

scratch=$(mktemp -d /tmp/j-block-endpoints.XXXXXX)
printf 'Joint block endpoint replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,native}
cp -cR "$cache/registry/cache" "$cache/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$model/.lake/build/lib/lean"
for package in "$model"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'

git -C "$repo" archive "$native_pin" "$native"/{hashline,multiproof,wide,zkp-core,private-block-kernel,private-block-kernel-shaped} \
    | tar -xf - -C "$scratch/native"
git -C "$repo" show "$layout_pin:results/zk60_cpu_slot_ir_all_slots/emit.py" > "$scratch/calibrations.py"
python3 "$scratch/calibrations.py" --calibrations "$model/ZK60Formal/RunShapeShieldU1.lean" > "$scratch/calibrations.txt"
cat "$here/rust/profile_geometry.rs" >> "$scratch/native/$native/hashline/src/private_block/lean_l11_export_tests.rs"
cp "$here/SlotEndpointProjection.lean" "$scratch/"
export SOL_J_V2_SLOT_CAPTURE="$scratch" ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label j-block-endpoint-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 300 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        scratch=$1
        here=$2
        native=$3
        cd "$scratch/native/$native/hashline"
        cargo test --offline --locked --no-default-features --lib \
            private_block::w16r2_tests::lean_l11_export_tests::compare_profile_geometry_for_joint_slot_refinement -- --exact
        cd "$scratch"
        shasum -a 256 -c "$here/PROFILES.sha256"
        lean SlotEndpointProjection.lean
    ' bash "$scratch" "$here" "$native"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", log, re.M))
required = {f"SlotVerify.Endpoint.{name}" for name in (
    "routed_program", "installed_endpoint_geometry", "installed_endpoint_profile",
)}
if not required <= reports.keys():
    raise SystemExit(f"missing axiom reports: {sorted(required - reports.keys())}")
for name in sorted(required):
    unexpected = set(reports[name].replace(" ", "").split(",")) - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        raise SystemExit(f"{name}: unexpected axioms {sorted(unexpected)}")
print(f"{len(required)} standard axiom reports checked")
PY
