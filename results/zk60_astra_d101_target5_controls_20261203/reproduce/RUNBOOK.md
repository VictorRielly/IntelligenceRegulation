# Reproduce the candidate controls

Use the repository root, the provisioned project Python in `PY`, an authenticated ordinary-parent fixed-control directory in `prior_fixed`, and the counted first-parent fixed source directory in `baseline_fixed`. The baseline runbook recreates these two inputs. `frozen_trained` points to the independently built ordinary first-parent D100 stage that contains the CPU classifier in `target-reference-cpu/release/examples` and the authenticated `study/example-binaries.json`. Its six native crate trees must match the candidate’s first parent. Use the provisioned 52-token activation fixture in `D100_CLASSIFIER_FIXTURE`. [Baseline workflow](../../zk60_astra_d101_target5_baseline_20261203/reproduce/RUNBOOK.md)

The candidate pin is `a6fb204c43c55bca5c1927351c5851cd55c23042`. The candidate's two native files, Git tree and first parent are checked before staging. In this run the object was in Sol’s separate checkout, whose read-only object directory was supplied with `--alternate-objects`. When the pin is present in the local repository, that option can be omitted. The original email patch is included. The fixed harness observes the honest verifier and then performs three damaged-proof checks on each selector. Reader joins use the public native block index and role.

```sh
set -eu
umask 077
export D100_REPO="$PWD" ZK60_GUARD_VRAM_CAP_MIB=32768
base="$PWD/results/zk60_astra_d101_20261202/reproduce"
tools="$PWD/results/zk60_astra_d101_target5_controls_20261203/reproduce"
work_dir=$(mktemp -d)
stage="$work_dir/stage"
"$PY" -B "$tools/prepare.py" "$prior_fixed" "$baseline_fixed" "$tools/sol/stage_activation.py" "$tools/sol/target5.patch" "$stage"
for arm in ordinary-candidate counted; do
    "$PY" -B "$base/positive_controls.py" build "$stage/$arm"
    "$PY" -B "$base/positive_controls.py" compute "$stage/$arm"
done
mkdir "$stage/results"
"$PY" -B "$base/check_controls.py" "$stage/ordinary-parent" "$stage/ordinary-candidate" "$stage/results/PARITY.json"
"$PY" -B "$base/check_controls.py" "$stage/ordinary-candidate" "$stage/counted" "$stage/results/OBSERVED_PARITY.json"
"$PY" -B "$tools/actual.py" "$stage/counted" "$stage/results/ACTIVATION.json"
"$PY" -B "$tools/witness.py" "$stage/counted" "$stage/witness"
```

The following commands build the normal release candidate and a separate CPU-only verifier from the first parent. Four trained receipts go through both the candidate checker and the frozen parent CPU's `input-owner` entry point. The parent authenticates the trained identity, rechecks the proof and verifies the 52-token opening. Four fresh public synthetic J31 receipts go through the candidate verifier, then through a separately compiled CPU-only first-parent process. The latter reconstructs the pinned public statement, reads all 34 frames, checks their native inventory, and verifies the receipt. The final reader reopens all fresh frames and authenticates the recorded digests.

```sh
"$PY" -B "$tools/cross_series.py" "$stage" "$frozen_trained"
"$PY" -B "$tools/evidence.py" "$stage" "$stage/pins.json" "$stage/results"
"$PY" -B "$tools/rebind.py" 2ab2c4881becab0637ede793ba81742b671b447f "$stage/pins.json" "$stage/results/INTEGRATION.json"
```

The heavy steps use the shared resource guard. `cross_series.py` can take `--after` with the result path of an already submitted guard when another worker holds the slot. The counted sources, the independent witness and the CPU guest each have their own source identity. The release proof binaries use the ordinary candidate source.
