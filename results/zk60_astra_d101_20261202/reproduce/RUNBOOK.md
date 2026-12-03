# Reproduce the D101 comparison

Use the D100 macOS host setup, trained classifier exports and recorded fixture. Run from the repository root. Set `D100_CLASSIFIER_FIXTURE` to the prepared garden fixture, `D100_PROVE_EXPORT` and `D100_VERIFY_EXPORT` to the provisioned trained 3B model exports, `D100_REPO` to this checkout, and `PY` to the project Python interpreter. The fixed-coin trained caller also uses D100’s installed native model and baseline export through `boundary_run.local_export("prove")`. The run and build commands use the shared resource guard. Agree timing reservations with other host users.

Set `D101_TOOLS` to this directory and `D101_WORK` to a private scratch directory. Both native revisions must be available in Git. The portable scripts use the installed D100 release harness in `results/zk60_astra_d100_20261202/reproduce`.

~~~sh
set -eu
umask 077
mkdir -p "$D101_WORK"
before="$D101_WORK/before"
after="$D101_WORK/after"
"$PY" -B "$D101_TOOLS/stage_d101.py" bfe7633c5359f2c84ab57eed43fa6bf4a5fcf577 "$before"
"$PY" -B "$D101_TOOLS/stage_d101.py" 5c25ad9f73629cc052b1934045d01ca8a0b7dcd1 "$after"
for arm in "$before" "$after"; do
    "$PY" -B "$D101_TOOLS/fixture_digest.py" "$arm"
    "$PY" -B "$D101_TOOLS/build_series.py" "$arm"
    "$PY" -B "$D101_TOOLS/stage_controls.py" "$arm"
    "$PY" -B "$D101_TOOLS/extend_controls.py" "$arm"
    "$PY" -B "$D101_TOOLS/positive_controls.py" build "$arm"
    "$PY" -B "$D101_TOOLS/positive_controls.py" compute "$arm"
done
"$PY" -B "$D101_TOOLS/check_controls.py" "$before" "$after" "$D101_WORK/D101_PARITY.json"
~~~

Each revision gets independent Cargo targets. The compiled control packages contain D100’s fixed-coin and frame observations and three test-only checks on private copies of the emitted receipt. The comparator requires the same frame count, order, lengths and SHA-256 digests, successful intact verification on both revisions, and matching damaged-frame digests and exact verifier errors. Any mismatch stops timing.

During approved exclusive windows, run each profile and revision sequentially. The D100 driver checks quiet admission, samples outside work and writes a pointer only for an accepted run. Repeat every rejected window in full. The recorded schedule retained the first successful W16R2 baseline, discarded one baseline J for contention, and resumed the remaining baseline profiles after the correctness checks. Some baseline stream trials had missing GPU timestamps in the steady proving interval and were repeated in full after the primary candidate reservation. The first complete trace was retained, and the excluded trials and their independently observed proving rates are listed in the baseline record.

~~~sh
for arm in "$before" "$after"; do
    for profile in W16R2 J J31 stream; do
        "$PY" -B "$D101_TOOLS/measure_window.py" "$arm" "$profile"
    done
    "$PY" -B "$D101_TOOLS/reduce_d101.py" "$arm" "$arm/RESULT.json"
done
"$PY" -B "$D101_TOOLS/compare_d101.py" "$before/RESULT.json" "$after/RESULT.json" "$D101_WORK/COMPARISON.json"
"$PY" -B "$D101_TOOLS/tables_d101.py" "$D101_WORK/COMPARISON.json"
~~~

The report uses seconds from the native phase clocks and core-seconds from the process clock. Fresh random receipts can have different contents across timings. The separate fixed-coin gate supplies the frame equality evidence.
