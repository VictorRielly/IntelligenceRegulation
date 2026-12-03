# Reproduce the Metal first-fold baseline census

Use the same provisioned Metal host, project Python, offline Rust dependencies and trained D100 fixture as the earlier measurements. The source record gives the full integrated revision. The script checks the pristine Metal source and both observer hashes before composing the diagnostic. [D100 environment](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md)

Run from the repository root. Supply the project interpreter in `PY`, the full integrated revision in `REVISION`, and the trained classifier fixture in `D100_CLASSIFIER_FIXTURE`. The work directory must be new. The staging and build steps precede the quiet compute window.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
export ZK60_GUARD_VRAM_CAP_MIB=32768
recipes="$PWD/results/zk60_astra_d101_target4_20261203/reproduce"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/astra-first-fold.XXXXXXXX")
work="$scratch/run"
"$PY" -B "$recipes/measure_census.py" stage "$REVISION" "$work"
"$PY" -B "$recipes/measure_census.py" build "$REVISION" "$work"
```

Run the exact five positive and refusal controls during the agreed host window. The compute command checks each native verifier's response and compares the ordered public frame inventories. It also checks the SHA256 of each native diagnostic log, validates both term histograms against the reported counts and checks the bounded planner output against the admitted footprint.

```sh
"$PY" -B "$recipes/measure_census.py" compute "$REVISION" "$work"
"$PY" -B "$recipes/summarize_census.py" "$work/CENSUS.json" "$work/SUMMARY.json"
```

For a staged, previously admitted ordinary control, the optional `--prior-controls PATH` argument on the staging step verifies the native and control source inventories, fixture binaries, guard outcomes and five native log hashes. A fresh ordinary build and measurement is the default.

The diagnostic measures the CPU cost of planning and serialization after the baseline's normal begin clocks. The proof uses the normal source buffers, points and GPU shaders. The result includes term and tile counts, source-copy timing, aggregate scratch sizes and source-level operation counts. Establishing a time saving requires a separate matched performance measurement of an activated implementation.
