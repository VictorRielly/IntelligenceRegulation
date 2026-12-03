# Reproduce the Target 3b measurements

Use the repository root, the project Python in `PY`, the provisioned D100 trained classifier fixture in `D100_CLASSIFIER_FIXTURE`, and the matched macOS Metal host. The ordinary parent and candidate, the counting builds, and the timer builds have separate native source inventories. The parent only adds a caller-geometry print in its counting build. [D100 host and fixture setup](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md)

```sh
set -eu
umask 077
export D100_REPO="$PWD"
base="$PWD/results/zk60_astra_d101_20261202/reproduce"
b="$PWD/results/zk60_astra_d101_target3b_20261203/reproduce"
w=$(mktemp -d "${TMPDIR:-/tmp}/d101-pairs.XXXXXXXX")
parent=a276e5c7d5a76041dcdce96d1bc3587f520830ad
candidate=5a889c5abf92a8f028f0dce07eb012673a90cd2f
test "$(git rev-parse "$candidate^1")" = "$parent"
for side in parent candidate; do
    pin="$parent"
    if test "$side" = candidate; then pin="$candidate"; fi
    "$PY" -B "$b/stage_native.py" "$pin" "$w/$side"
    "$PY" -B "$b/stage_fixed.py" "$w/$side" "$w/parity-$side"
    "$PY" -B "$b/stage_census.py" "$side" "$w/parity-$side" "$w/census-$side" "$b/sol/census_overlay.py"
    "$PY" -B "$b/apply_timers.py" "$w/$side"
    "$PY" -B "$base/fixture_digest.py" "$w/$side"
done
"$PY" -B "$b/parity_census.py" build "$w"
```

In a quiet host reservation run the five fixed-coin controls, including one-worker synthetic J31. The reader checks the ordinary parent and candidate, then compares each diagnostic build to its ordinary counterpart. It requires an intact native verify, ordered frame lengths and digests, and the same exact verifier refusals for all three damages. The observed candidate count must match the independently enumerated sibling pairs during proving and intact verification. The legacy negative control must have zero first-W2 calls.

```sh
"$PY" -B "$b/parity_census.py" compute "$w"
```

Build the separate reference and timing binaries once the activation and correctness checks pass. Reserve a quiet host again for the serial windows. Each profile uses both crossover orders with the two middle candidate windows adjacent. The harness records one warmup and three measured diagnostic requests per window. Each trained reference window has one warmup and one measured request. The synthetic reference window has one warmup and three measured requests. The prover generates fresh proofs and the verifier reads each receipt. Each measurement guard caps RSS at 64 GiB and GPU memory at 32 GiB.

```sh
"$PY" -B "$b/build_timing.py" "$w"
for profile in J J31 W16R2; do
    "$PY" -B "$b/serial_series.py" "$w/parent" "$w/candidate" "$profile" "$w/timing"
done
"$PY" -B "$b/compare_w2.py" "$w/timing" "$w/timing/COMPARISON.json"
"$PY" -B "$b/package_metrics.py" "$w" "$w/timing" "$w/report"
```

The direct first-W2 measurement is exclusive `w2_bat_claim_terms` wall time. Later BAT and NTT have separate scopes. The reader reconciles each block's sum of exclusive times with its enclosing A/H time, then takes each window's median of the three measured requests. Each pair's saving is the parent median minus the corresponding candidate median. The observed spread is the larger of the two absolute differences between same-revision window medians. The JSON also gives the range of repeats inside each window. Counts of removed visits refer to recursive traversal, independent of which instructions the compiler emits.
