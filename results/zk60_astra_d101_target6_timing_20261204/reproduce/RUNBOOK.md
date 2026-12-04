# Replay the Target 6 salt benchmark

The portable check uses the window reports, the original salt trace timestamps, the frame inventories, and the resource peaks for the four completed trained-J windows. Run it from the timing result directory.

```sh
python3 -B reproduce/replay_scores.py .
```

For a native rerun, use the registered Metal host with the offline Cargo cache and trained models. Set `PY` to the project Python and `D100_CLASSIFIER_FIXTURE` to the provisioned 52-token fixture. The preparer exports current first parent `562f38edf` and candidate `740bca7b5`, applies the same observation points, and verifies the inventories for the ordinary, diagnostic and stream binaries. Use a fresh scratch directory.

```sh
set -eu
umask 077
export D100_REPO="$PWD" ZK60_GUARD_VRAM_CAP_MIB=32768
pkg="$PWD/results/zk60_astra_d101_target6_timing_20261204/reproduce"
prior="$PWD/results/zk60_astra_d101_target3b_20261203/reproduce"
run_root=$(mktemp -d)
work="$run_root/study"
"$PY" -B "$pkg/prepare_timing.py" "$work"
stage="$work/timing-stages"
series="$work/timing-run"
timing="$series/timing"
"$PY" -B "$prior/build_timing.py" "$stage"
"$PY" -B "$series/build_stream.py" "$series"
"$PY" -B "$pkg/check_stages.py" "$work" "$work/STAGE-BINARY-CHECK.json"
"$PY" -B "$series/source.py" "$series" "$series/SOURCE.json"
```

Reserve one quiet interval for the trained-J comparison and keep the four windows contiguous in parent, candidate, candidate, parent order. Each ordinary window has one warmup and one measured request. Each diagnostic window has one warmup and nine measured requests. The build record covers all prepared executables. The decision uses the trained-J series alone. The coordinator released the three later reservations after the registered salt threshold failed.

```sh
"$PY" -B "$work/repetitions/serial_series.py" "$stage/parent" "$stage/candidate" J "$timing"
"$PY" -B "$work/repetitions/decide_t6.py" "$stage" "$timing" "$series/COMPARISON.json" --profile J
"$PY" -B "$pkg/replay_windows.py" "$work" --profile J
```

Each window closes its native guard before independent frame readback. The reader checks native verification events, every SHA-256 and byte count, and the on-disk verified statement for every trained-J request. It writes and syncs the complete inventory before releasing the window's frame files. The final replay uses those inventories and the retained events, statements and guard records. Fresh native runs produce different receipt IDs.
