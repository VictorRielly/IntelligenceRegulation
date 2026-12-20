#!/bin/bash
set -euo pipefail

if [[ $# -ne 6 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY ROUTED_REPLAY INSTANCES_REPLAY LOOP_REPLAY CAPTURE_REPLAY\n' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
routed=$(cd "$3" && pwd -P)
instances=$(cd "$4" && pwd -P)
loop=$(cd "$5" && pwd -P)
capture=$(cd "$6" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
model_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb
field_bridge=results/zk60_agy_d102c_spike_20261203
capture_pin=58cb73c834613227a4f72e36b9c88a72c4df35b6
layouts=results/zk60_cpu_slot_ir_all_slots

for source in lean-toolchain ZK60Formal/{BlockDefineSym,BlockDefineW16,BlockDefineW16Shield,RunShapeShieldU1,SlotW16Ir}.lean; do
    git -C "$repo" show "$model_pin:formal/$source" | cmp - "$model/$source"
done

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-table-builder.XXXXXX")
printf 'J table builder replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo,rustup/toolchains,bin,lean/SlotConstPilot,lean/SlotLayouts,extracted}
python3 - "$routed/guard.json" "$instances/guard.json" "$loop/guard.json" "$capture/guard.json" <<'PYTHON'
import json
import sys
from pathlib import Path

for receipt in map(Path, sys.argv[1:]):
    if json.loads(receipt.read_text()).get("exit") != 0:
        raise SystemExit(f'baseline replay failed: {receipt}')
PYTHON
git -C "$repo" show "$capture_pin:$layouts/CAPTURE.sha256" > "$scratch/capture.sha256"
(cd "$capture" && shasum -a 256 -c "$scratch/capture.sha256")
git -C "$repo" show "$capture_pin:$layouts/emit.py" > "$scratch/emit-capture.py"
git -C "$repo" show "$capture_pin:$layouts/SlotLayouts/Model.lean" > "$scratch/capture-model.lean"
python3 "$here/adapt_capture.py" "$scratch/capture-model.lean" > "$scratch/lean/SlotLayouts/Model.lean"
captures=()
for source in "$capture"/layer-??.txt; do captures+=("${source%.txt}"); done
python3 "$scratch/emit-capture.py" "${captures[@]}" > "$scratch/lean/SlotLayouts/Captured.lean"
git -C "$repo" show "$model_pin:$field_bridge/PINS.json" > "$scratch/d102-pins.json"
python3 - "$bundle" "$scratch/d102-pins.json" <<'PY'
import hashlib
import json
import sys
from pathlib import Path

bundle, pins = map(Path, sys.argv[1:])
upstream = json.loads(pins.read_text())['upstream_aeneas']
for binary, key in (
    ('charon', 'bundled_charon_bin_sha256'),
    ('charon-driver', 'bundled_charon_driver_sha256'),
    ('aeneas', 'aeneas_bin_sha256'),
):
    if hashlib.sha256((bundle / 'aeneas' / binary).read_bytes()).hexdigest() != upstream[key]:
        raise SystemExit(f'unexpected SHA-256 for {binary}')
PY
cp "$bundle/aeneas/"{charon,charon-driver,aeneas} "$scratch/bin/"
cp -R "$bundle/aeneas/libs" "$scratch/bin/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
cp "$here"/lean/*.lean "$scratch/lean/"

export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$scratch/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$loop/lean:$instances/lean:$routed/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-builder-replay \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/replay.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/lean"
        lean -o SlotConstCodec.olean SlotConstCodec.lean
        lean ExportSlotConsts.lean > "$scratch/words.txt"
        python3 "$here/make_constants.py" "$scratch/words.txt" > "$scratch/lib.rs"
        cmp "$scratch/lib.rs" "$scratch/rust/src/lib.rs"
        cd "$scratch/rust"
        cargo check --offline --locked
        charon cargo --preset=aeneas --start-from crate::slot_chunk \
            --dest-file "$scratch/extracted/SlotConstPilot.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/extracted" "$scratch/extracted/SlotConstPilot.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotConstPilot/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotConstPilot/$module.lean"
            lean -o "SlotConstPilot/$module.olean" "SlotConstPilot/$module.lean"
        done
    ' bash "$here" "$scratch"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-builder-kernel \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 180 \
    --result-json "$scratch/kernel.json" --log "$scratch/kernel.log" -- \
    /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/lean"
        for module in SlotConstModel SlotConstAgreement SlotConstShipped SlotConstLoopRows; do
            lean -o "$module.olean" "$module.lean"
        done
        for start in 0 6 12 18; do
            stop=$((start + 5))
            if (( stop > 22 )); then stop=22; fi
            python3 "$here/make_constants.py" "$scratch/words.txt" --agreement $(seq "$start" "$stop") > "SlotConstChecked$start.lean"
            lean -o "SlotConstChecked$start.olean" "SlotConstChecked$start.lean"
        done
    ' bash "$here" "$scratch"

python3 - "$scratch/kernel.log" <<'PY'
from pathlib import Path
import re
import sys

output = Path(sys.argv[1]).read_text()
reports = dict(re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", output, re.M))
expected = {f'SlotVerify.TableBuilder.extracted_{index:02}' for index in range(23)}
expected.update({'SlotVerify.Ordered.installed_loop_rows',
                 'SlotVerify.TableBuilder.exportCalibration_range',
                 'SlotVerify.TableBuilder.shippedRows_eq'})
if reports.keys() != expected:
    raise SystemExit(f'missing or unexpected axiom reports, found {sorted(reports)}')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, axioms in reports.items():
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} axiom reports checked')
PY

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-table-builder-captures \
    --need-gib 4 --cap-gib 12 --wait-secs 600 --max-secs 480 \
    --result-json "$scratch/capture.json" --log "$scratch/capture.log" -- /bin/bash -euo pipefail -c '
        cd "$1/lean"
        lean -o SlotLayouts/Model.olean SlotLayouts/Model.lean
        lean -o SlotLayouts/Captured.olean SlotLayouts/Captured.lean
        lean SlotConstCaptureAudit.lean
    ' bash "$scratch"

python3 - "$scratch/capture.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
cases = [(int(layer), int(slot)) for layer, slot in re.findall(r"^layer (\d+), slot (\d+): matches$", text, re.M)]
if cases != [(layer, slot) for layer in range(26) for slot in range(23)]:
    raise SystemExit(f'missing or unexpected slot captures, {len(cases)} comparisons printed')
print(f'{len(cases)} captured slot definitions checked')
PY
