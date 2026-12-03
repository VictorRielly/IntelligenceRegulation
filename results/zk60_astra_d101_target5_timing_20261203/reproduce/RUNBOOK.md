# Reproduce the Target 5 timing crossover

Use the registered Metal host, the D100 project Python in `PY`, and the provisioned trained-classifier fixture in `D100_CLASSIFIER_FIXTURE`. The fixed-coin, native activation and frozen CPU readbacks have separate records. [Target 5 controls](../../zk60_astra_d101_target5_controls_20261203/README.md) · [D100 host setup](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md)

From the repository root, stage the six native crates from the integrated merge and its first parent. The diagnostic overlay records exclusive BAT phases. Build the ordinary stream fixture against the reference library. The adapter only changes the stream test's trace requirement, post-wave GPU summarizer and final trace flush.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
export ZK60_GUARD_VRAM_CAP_MIB=32768
timers="$PWD/results/zk60_astra_d101_target3b_20261203/reproduce"
base="$PWD/results/zk60_astra_d101_20261202/reproduce"
package="$PWD/results/zk60_astra_d101_target5_timing_20261203/reproduce"
work=$(mktemp -d "${TMPDIR:-/tmp}/target5-timing.XXXXXXXX")
parent=44b706eaa627ef4f2d71204ba2c0c4729977b444
candidate=2ab2c4881becab0637ede793ba81742b671b447f
for side in parent candidate; do
    pin="$parent"
    if test "$side" = candidate; then pin="$candidate"; fi
    "$PY" -B "$timers/stage_native.py" "$pin" "$work/stage/$side"
    "$PY" -B "$timers/apply_timers.py" "$work/stage/$side"
    "$PY" -B "$base/fixture_digest.py" "$work/stage/$side"
    "$PY" -B "$package/ordinary_stream.py" stage "$work/stage/$side" "$work/plain-stream-$side"
done
"$PY" -B "$timers/build_timing.py" "$work/stage"
"$PY" -B "$package/build_stream.py" "$work"
"$PY" -B "$package/source.py" "$work" "$work/SOURCE.json"
```

Reserve a quiet host window for each of the following four commands. Both serial orders use the same trained classifier, synthetic fixture and worker counts. Every series runs parent, candidate, candidate, parent. Native checks read the generated receipts in every arm. The stream has one warm request per lane, three measured per lane, two lanes, six fork workers per lane, eight shared permits and one first-fold GPU slot. Both stream clocks start at entry to the steady queue. Proof completion includes writing frames. Independent verification reads the frames on disk after both lanes finish proving.

```sh
"$PY" -B "$timers/serial_series.py" "$work/stage/parent" "$work/stage/candidate" J "$work/timing"
"$PY" -B "$timers/serial_series.py" "$work/stage/parent" "$work/stage/candidate" J31 "$work/timing"
"$PY" -B "$timers/serial_series.py" "$work/stage/parent" "$work/stage/candidate" W16R2 "$work/timing"
"$PY" -B "$package/stream_series.py" "$work/plain-stream-parent" "$work/plain-stream-candidate" "$work/timing"
```

Reduce native wall clocks and inspect raw admissions after the windows finish. The first-W2 score is the exclusive wall time of `w2_bat_claim_terms` summed over all paired blocks in a request. Each diagnostic window contributes the median of three measured requests after one warmup. The trained ordinary windows contribute one measured request after one warmup. The ordinary serial synthetic windows contribute the median of three. A required gain must clear the larger absolute same-revision median difference in seconds in each order. The reducer preserves the clock values and each threshold outcome.

```sh
"$PY" -B "$package/decide.py" "$work/timing" "$work/COMPARISON.json"
"$PY" -B "$package/audit_windows.py" "$work/stage" "$work/timing" "$work/AUDIT.json"
```

The audit reads the verified statement and ordered frame hashes for trained receipts. For synthetic receipts it reconciles the on-disk native inventory ID with the proving and independent checking events and checks the frame names and sizes. External activity samples and the guard supply peak GPU memory. Native scheduling events supply peak simultaneous fork permits and lanes. Each timing admission retains hashes of the raw quiet-host logs. Fresh coins give each rerun new receipt identities.

## Replay the serial evidence

From the packaged summaries, each decision can be reproduced without the native host. With the raw timing directories, the remaining commands audit the serial-only evidence and reproduce the exact median-request attribution.

```sh
for profile in J J31 W16R2; do
    "$PY" -B "$package/decide.py" "$package/../windows" "$work/$profile-decision.json" --profile "$profile"
    cmp "$work/$profile-decision.json" "$package/../windows/$profile-decision.json"
done
"$PY" -B "$package/source.py" "$work" "$work/SERIAL_SOURCE.json" --serial-only
"$PY" -B "$package/audit_windows.py" "$work/stage" "$work/timing" "$work/SERIAL_AUDIT.json" --serial-only
"$PY" -B "$package/legacy_phases.py" "$work/stage" "$work/timing" "$work/LEGACY_PHASES.json"
```

The original run reused the ordinary binaries after the example and test source trees, executable digests and build guards matched. The optional `reuse.py` records the original and measured revisions. A fresh build in a new work directory generates new guard receipts and can produce different binary hashes from embedded build paths.
