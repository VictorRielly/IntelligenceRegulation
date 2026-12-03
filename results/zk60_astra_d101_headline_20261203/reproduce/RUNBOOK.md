# Reproduce the D101 stream measurements

Run from the repository root on the D86 Metal host with its trained classifier export and tokenizer available to the existing eight-post harness. Use the project interpreter as `PY`. The trained stream materializes fresh witnesses in private scratch. The synthetic stream generates its own activations. Both pins are in [SOURCE.json](../SOURCE.json).

```sh
set -eu
umask 077
export D100_REPO="$PWD"
export ZK60_GUARD_VRAM_CAP_MIB=32768
work_dir=$(mktemp -d /private/tmp/astra-headline.XXXXXXXX)
tools_dir="$PWD/results/zk60_astra_d101_headline_20261203/reproduce"
native_tools="$PWD/results/zk60_astra_d101_target3b_20261203/reproduce"
stream_tools="$PWD/results/zk60_astra_d101_target2_20261203/reproduce"
release_pin=87cb3e8d2cf34624c45ff4d53fc6e4c5ce5fc04a
stream_pin=e6d9fc0706783beca1600dd880373987dbb0f1a5

"$PY" -B "$native_tools/stage_native.py" "$release_pin" "$work_dir/source"
"$PY" -B "$stream_tools/stage_gpu_trace.py" "$stream_pin" "$work_dir/trace"
"$PY" -B "$work_dir/source/build.py" reference examples
"$PY" -B scripts/zk60_resource_guard.py run --class build --label astra-headline-j31-build \
    --need-gib 12 --cap-gib 32 --wait-secs 2700 --max-secs 3600 \
    --result-json "$work_dir/trace/build-guard.json" --log "$work_dir/trace/build.log" -- \
    "$PY" -B "$work_dir/trace/build.py" instrumented tests leaf
"$PY" -B "$stream_tools/stage_stream_driver.py" "$(cat "$work_dir/trace/instrumented-test-bin")" "$work_dir/driver"
"$PY" -B "$tools_dir/headline.py" setup "$work_dir/measurement" "$work_dir/source" "$work_dir/trace" "$work_dir/driver"
```

The setup checks the common native source inventory, release binaries, trained selector, stream driver, executable roles, ordered workload and reference hashes. Each arm gets its own exclusive native guard and polling record. Run the following in the agreed quiet reservation, then recover the results from the accepted guard directories.

```sh
"$PY" -B "$tools_dir/headline.py" run "$work_dir/measurement"
"$PY" -B "$tools_dir/read_headline.py" "$work_dir/measurement" "$work_dir/results"
```

The readback verifies each trained response against the raw BF16 verdict for that post and an independent CPU checker. It recomputes rates from wall times and position counts, and checks the two synthetic lanes, eight receipt identifiers, native fork scheduling and three classes of GPU command buffers. Local source and executable paths stay in private scratch.
