# Reproduce the Target 2 stream comparison

Use the same Metal hardware, project Python and pinned trained fixture as the [D100 runbook](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md). Run from the repository root with the integration and its first parent available to Git. Set `PY` and `D100_CLASSIFIER_FIXTURE` to the project interpreter and the prepared fixture. The J31 stream generates its public synthetic inputs locally. The four trained selector controls use provisioned model exports.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
work_dir=$(mktemp -d /private/tmp/astra-stream.XXXXXXXX)
base_tools="$PWD/results/zk60_astra_d101_20261202/reproduce"
stream_tools="$PWD/results/zk60_astra_d101_target2_20261203/reproduce"
integration=$("$PY" -c 'import json,sys; print(json.load(open(sys.argv[1]))["trace"]["revision"])' "$stream_tools/../SOURCES.json")
"$PY" -B "$base_tools/stage_d101.py" "$integration^1" "$work_dir/parent"
"$PY" -B "$base_tools/fixture_digest.py" "$work_dir/parent"
"$PY" -B "$base_tools/stage_controls.py" "$work_dir/parent"
"$PY" -B "$base_tools/extend_controls.py" "$work_dir/parent"
"$PY" -B "$stream_tools/stage_gpu_trace.py" "$integration" "$work_dir/trace"
"$PY" -B "$stream_tools/stage_stream_controls.py" "$work_dir/trace" "$work_dir/controls"
"$PY" -B "$base_tools/positive_controls.py" build "$work_dir/parent"
"$PY" -B "$base_tools/positive_controls.py" compute "$work_dir/parent"
"$PY" -B "$stream_tools/build_stream.py" "$work_dir/trace" "$work_dir/controls" "$work_dir/driver"
```

The parent fixed-coin inventory can also be reused after verifying that native source, both test source inventories, frame lists, refusal errors and native log digests match the [accepted BAT control records](../../zk60_astra_d101_bat_20261203/PARITY.json). The six-worker candidate J31 control checks its acquire/release paths and the number of shared slot acquisitions. Each setting runs in fresh native processes.

Run the controls during the agreed reservation, after the integration passes the coordinator’s suite and independent review.

```sh
"$PY" -B "$stream_tools/stream_controls.py" "$work_dir/controls" "$work_dir/parent" "$work_dir/parity"
```

Reserve the timing window separately. The driver runs off, A, A+B forward and A+B, A, off in reverse. It checks the printed native configuration, proof publication and readback for every request, the measured queue boundaries and per-lane event order. Each process receives the common host guard, a 64 GiB RSS cap and 32 GiB VRAM cap. The quiet sampler excludes outside compilers, competing holds and outside CPU above the established limit. Rerun the affected sequence on contamination.

```sh
"$PY" -B "$stream_tools/time_stream.py" "$work_dir/driver" "$work_dir/timing"
```

The native event reader includes wide NTT, first fold and wide commitment timestamps. A missing device timestamp leaves the original wall and CPU measurements intact. Dedicated pair repeats recover complete command-buffer unions for individual comparisons. `RESULT.json` includes the primary six runs, every accepted device-only repeat and any excluded sequences.
