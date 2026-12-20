#!/bin/bash
set -euo pipefail

if [[ $# -ne 3 ]]; then
    printf 'usage: bash replay.sh D102_TOOL_DIRECTORY BUILT_FORMAL_DIRECTORY OFFLINE_CARGO_HOME\n' >&2
    exit 2
fi

bundle=$(cd "$1" && pwd -P)
model=$(cd "$2" && pwd -P)
cached_cargo=$(cd "$3" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)
spike="$bundle/work/lean_v434"
native_pin=b2d596e35ba44de440a29a98c5d1215ea863b8bb
ir_pin=5b7368ceb592d18c7fa0785a40564539efb90e96
sumcheck_pin=c755b9e3625a5e8bb78148ebd524188518248df5
terminal_pin=d15e1027bc06ea11c0c9d36d10dae51826cb850e
slot_pin=40e2a421d73fa742c8feb2f04c12c9c1bddeba0c
ir=results/zk60_cpu_slot_ir_eval
sumcheck=results/zk60_cpu_sumcheck
terminals=results/zk60_cpu_slot_terminals
slot=results/zk60_cpu_slot_step
field_bridge=results/zk60_agy_d102c_spike_20261203
transcript_bridge=results/zk60_agy_d102c_transcript_20261203
native=ops/zkp-mvp/gpu-metal/zkp-core/src
acc_pin=57963baa820c1982041bcc619b128dccca2ba0d6
installed_pin=b495191313d90bdf4ee25b10571ce16c50f22580
whole_pin=de2a9773951dfc795efd9a523b13c7a426438b1e
projection_pin=15120d6b2b835451b91c2b56d1979d64da429dff
whole=results/zk60_cpu_slot_whole_step
projection=results/zk60_j_block_endpoint_projection
accumulator=results/zk60_cpu_slot_accumulator

for source in lean-toolchain ZK60Formal/ExecField.lean ZK60Formal/ExecTranscript.lean \
    ZK60Formal/ExecMle.lean ZK60Formal/ExecSumcheck.lean ZK60Formal/SlotW16Ir.lean \
    ZK60Formal/ExecBlockVerify.lean ZK60Formal/ExecCfs.lean; do
    git -C "$repo" show "$native_pin:formal/$source" | cmp - "$model/$source"
done
for source in ZK60Formal/{ExecBlockFS,JBlockVerify,JGeom}.lean \
    ZK60Formal/Lib/SegmentRun/JRunSoundClosure/{SBPar,SBHs2,SBInst}.lean \
    ZK60Formal/Lib/SegmentRun/JPrivacy/LeafRuleExec.lean; do
    git -C "$repo" show "$installed_pin:formal/$source" | cmp - "$model/$source"
done
git -C "$repo" show "$native_pin:$field_bridge/lean/FieldBridge.lean" | cmp - "$spike/FieldBridge.lean"
git -C "$repo" show "$native_pin:$transcript_bridge/lean/TranscriptBridge.lean" | cmp - "$spike/TranscriptBridge.lean"

scratch=$(mktemp -d "${TMPDIR:-/tmp}/cpu-j-slot.XXXXXX")
printf 'Routed J slot replay evidence: %s\n' "$scratch"
mkdir -p "$scratch"/{cargo/registry,rustup/toolchains,bin,lean/SlotIrEval,extracted}
git -C "$repo" show "$native_pin:$field_bridge/PINS.json" > "$scratch/d102-pins.json"
python3 - "$bundle" "$scratch/d102-pins.json" <<'PY'
import hashlib
import json
import sys
from pathlib import Path

bundle, pin = map(Path, sys.argv[1:])
expected = json.loads(pin.read_text())['upstream_aeneas']
for binary, key in (
    ('charon', 'bundled_charon_bin_sha256'),
    ('charon-driver', 'bundled_charon_driver_sha256'),
    ('aeneas', 'aeneas_bin_sha256'),
):
    if hashlib.sha256((bundle / 'aeneas' / binary).read_bytes()).hexdigest() != expected[key]:
        raise SystemExit(f'unexpected SHA-256 for {binary}')
PY
cp "$bundle/aeneas/"{charon,charon-driver,aeneas} "$scratch/bin/"
cp -R "$bundle/aeneas/libs" "$scratch/bin/"
cp -cR "$cached_cargo/registry/cache" "$cached_cargo/registry/index" "$scratch/cargo/registry/"
cp "$bundle/rustup/settings.toml" "$scratch/rustup/settings.toml"
cp -R "$here/rust" "$scratch/rust"
for source in Cargo.toml Cargo.lock src/lib.rs tests/corpus.rs; do
    git -C "$repo" show "$slot_pin:$slot/rust/$source" > "$scratch/rust/$source"
done
printf '\npub mod accumulator;\n\npub mod slot_step;\n\npub mod routed_step;\n' >> "$scratch/rust/src/lib.rs"
git -C "$repo" show "$native_pin:$native/field.rs" > "$scratch/rust/src/field.rs"
git -C "$repo" show "$native_pin:results/zk60_lean_l11_20261107/corpus.txt" > "$scratch/rust/tests/corpus.txt"
# The wrapper provides the two shared imports from each pinned kernel.
git -C "$repo" show "$ir_pin:$ir/rust/src/lib.rs" | tail -n +3 > "$scratch/rust/src/rs_ir.rs"
git -C "$repo" show "$sumcheck_pin:$sumcheck/rust/src/lib.rs" | tail -n +3 > "$scratch/rust/src/rs_sumcheck.rs"
git -C "$repo" show "$terminal_pin:$terminals/rust/src/lib.rs" | tail -n +3 > "$scratch/rust/src/rs_terminals.rs"
git -C "$repo" show "$ir_pin:$ir/SlotIrEval/Loop.lean" > "$scratch/lean/SlotIrEval/Loop.lean"
git -C "$repo" show "$ir_pin:$ir/SlotIrEvalBridge.lean" > "$scratch/lean/SlotIrEvalBridge.lean"
for module in Bytes Challenge Int Interp RoundCheck Sumcheck; do
    git -C "$repo" show "$sumcheck_pin:$sumcheck/lean/SlotVerify$module.lean" > "$scratch/lean/SlotVerify$module.lean"
done
for module in TerminalParts Mle Terminals; do
    git -C "$repo" show "$terminal_pin:$terminals/lean/SlotVerify$module.lean" > "$scratch/lean/SlotVerify$module.lean"
done
for module in SlotVerifyField SlotVerifyWords SlotVerifyClaims SlotVerifyPrefix SlotVerifyDegenerate \
    SlotStepBounds SlotVerifyStep; do
    git -C "$repo" show "$slot_pin:$slot/lean/$module.lean" > "$scratch/lean/$module.lean"
done
for source in src/accumulator.rs tests/accumulator.rs; do
    git -C "$repo" show "$acc_pin:$accumulator/rust/$source" > "$scratch/rust/$source"
done
for module in SlotAccModel SlotAccClaims SlotAccWeights SlotAccParts SlotAccClaimLoop SlotAccEval \
    SlotAccFunctionals SlotAccumulator; do
    git -C "$repo" show "$acc_pin:$accumulator/lean/$module.lean" > "$scratch/lean/$module.lean"
done
for module in SlotWholeModel SlotWholeDraws SlotWholeChecks SlotWholeSchedule SlotWholeRefinement; do
    git -C "$repo" show "$whole_pin:$whole/lean/$module.lean" > "$scratch/lean/$module.lean"
done
git -C "$repo" show "$whole_pin:$whole/rust/src/slot_step.rs" > "$scratch/rust/src/slot_step.rs"
git -C "$repo" show "$whole_pin:$whole/rust/tests/slot_step.rs" > "$scratch/rust/tests/slot_step.rs"
git -C "$repo" show "$projection_pin:$projection/SlotEndpointProjection.lean" > "$scratch/lean/SlotEndpointProjection.lean"
python3 "$here/adapt.py" expose "$scratch/rust/src"
cp "$here"/lean/*.lean "$scratch/lean/"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25-aarch64-apple-darwin
ln -s "$bundle/rustup/toolchains/$RUSTUP_TOOLCHAIN" "$scratch/rustup/toolchains/"
export PATH="$scratch/bin:$bundle/cargo/bin:$PATH"
export RUSTUP_HOME="$scratch/rustup" CARGO_HOME="$scratch/cargo" CARGO_NET_OFFLINE=true CARGO_BUILD_JOBS=2
export LEAN_PATH="$scratch/lean:$model/.lake/build/lib/lean:$spike/.lake/build/lib/lean"
for package in "$spike"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$package"; done
lean --version | grep -F 'version 4.34.1, arm64-apple-darwin'
rustc --version | grep -F 'rustc 1.102.0-nightly (739adecd4 2026-11-24)'
export ZK60_GUARD_HISTORY="$scratch/guard-history.jsonl"

python3 "$repo/scripts/zk60_resource_guard.py" run --class build --label cpu-j-slot-replay \
    --need-gib 5 --cap-gib 12 --wait-secs 600 --max-secs 420 \
    --result-json "$scratch/guard.json" --log "$scratch/replay.log" -- /bin/bash -euo pipefail -c '
        here=$1
        scratch=$2
        cd "$scratch/rust"
        cargo test --offline --locked
        charon cargo --preset=aeneas --start-from "crate::slot_step::step" --start-from "crate::routed_step::step" \
            --dest-file "$scratch/extracted/SlotIrEval.llbc" -- --lib --offline --locked
        aeneas -backend lean -split-files -no-progress-bar \
            -dest "$scratch/extracted" "$scratch/extracted/SlotIrEval.llbc"
        cd "$scratch/lean"
        for module in Types Funs; do
            cmp "$scratch/extracted/$module.lean" "$here/lean/SlotIrEval/$module.lean"
            cp "$scratch/extracted/$module.lean" "SlotIrEval/$module.lean"
        done
        for module in SlotIrEval/Types SlotIrEval/Funs SlotIrEval/Loop SlotIrEvalBridge \
            SlotVerifyBytes SlotVerifyWords SlotVerifyChallenge SlotVerifyField SlotVerifyRoundCheck \
            SlotVerifyInt SlotVerifyInterp SlotVerifySumcheck SlotVerifyTerminalParts SlotVerifyMle \
            SlotVerifyTerminals SlotVerifyClaims SlotVerifyPrefix SlotVerifyDegenerate SlotStepBounds SlotVerifyStep \
            SlotAccModel SlotAccClaims SlotAccWeights SlotAccParts SlotAccClaimLoop SlotAccEval \
            SlotAccFunctionals SlotAccumulator SlotWholeModel SlotWholeDraws SlotWholeChecks SlotWholeSchedule \
            SlotWholeRefinement SlotRoutedModel SlotRoutedPrivate SlotRoutedChecks SlotRoutedRecord \
            SlotRoutedClaims SlotRoutedFinishAcc SlotRoutedFinish SlotRoutedChecked SlotRoutedStep SlotEndpointProjection \
            SlotRoutedInstalled; do
            lean -o "$module.olean" "$module.lean"
        done
        cd "$scratch/rust"
        python3 "$here/adapt.py" duplicate "$scratch/rust/src"
        if cargo test --offline --locked --test routed_step selected_input_records_once_and_skips_ordinary_claim \
            -- --exact > "$scratch/duplicate.log" 2>&1; then
            printf "Duplicate selected claim was accepted by the fixture\n" >&2
            exit 1
        fi
        grep -F "assertion failed: acc.claims.input.is_empty()" "$scratch/duplicate.log"
    ' bash "$here" "$scratch"

python3 - "$scratch/replay.log" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
reports = [(name, axioms) for name, axioms in re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$", text, re.M)]
expected = {
    'SlotVerify.verify_refines', 'SlotVerify.Accumulate.apply_slot_refines', 'SlotVerify.Whole.step_refines',
    'SlotVerify.Routed.step_of_definition', 'SlotVerify.Routed.routes_refine', 'SlotVerify.Routed.record_refines',
    'SlotVerify.Routed.routed_claims_refine', 'SlotVerify.Routed.advance_refines',
    'SlotVerify.Routed.finishNative_checked', 'SlotVerify.Routed.checked_refines', 'SlotVerify.Routed.step_refines',
    'SlotVerify.Routed.installedRoutesMatch', 'SlotVerify.Routed.output_project',
}
if expected - dict(reports).keys():
    raise SystemExit(f'missing axiom reports for {sorted(expected - dict(reports).keys())}')
for name, axioms in reports:
    unexpected = set(re.split(r'[,\s]+', axioms.strip())) - allowed - {''}
    if unexpected:
        raise SystemExit(f'{name}: unexpected axioms {sorted(unexpected)}')
print(f'{len(reports)} axiom reports checked')
PY
