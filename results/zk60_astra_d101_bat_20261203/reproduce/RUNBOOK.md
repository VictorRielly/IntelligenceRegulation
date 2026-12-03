# Reproduce the Target 1b comparison

Use the Metal host, Python environment, classifier exports and pinned 52-plane input from the [D100 runbook](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md). Run from the repository root with both revisions available to Git. Set `D100_CLASSIFIER_FIXTURE` to the prepared fixture and `PY` to the project Python interpreter. The trained caller obtains the provisioned exports through the D100 runner. Native commands take the common resource guard. Reserve execution windows with the coordinator.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
base_tools="$PWD/results/zk60_astra_d101_20261202/reproduce"
bat_tools="$PWD/results/zk60_astra_d101_bat_20261203/reproduce"
work_dir=$(mktemp -d /private/tmp/astra-bat.XXXXXXXX)
old_pin=08b28a8df0e6e7ba9a41d4f11ad224c8f3f3e7cd
new_pin=3a36c9a3b27bbd25c3bb6097cfbab1fcabea8b60
for name in parent candidate; do
    pin="$old_pin"
    if [ "$name" = candidate ]; then pin="$new_pin"; fi
    scalar="$work_dir/$name-standard"
    "$PY" -B "$base_tools/stage_d101.py" "$pin" "$scalar"
    "$PY" -B "$base_tools/fixture_digest.py" "$scalar"
    "$PY" -B "$base_tools/stage_controls.py" "$scalar"
    "$PY" -B "$base_tools/extend_controls.py" "$scalar"
    "$PY" -B "$bat_tools/stage_bat_profile.py" "$pin" "$work_dir/$name"
done
"$PY" -B "$base_tools/positive_controls.py" build "$work_dir/parent-standard"
"$PY" -B "$base_tools/positive_controls.py" compute "$work_dir/parent-standard"
"$PY" -B "$bat_tools/check_bat_parity.py" "$work_dir/parent-standard" "$work_dir/candidate-standard" "$work_dir/parity.json" --build-only
```

Run the next command inside its reserved parity window. A failed quiet check requires a fresh execution directory for all five candidate profiles. Preserve the rejected directory and carry forward only the successful build guard and two binary identity records. The published parent used the previously verified frame inventory after independently matching native, fixed-coin and refusal-test sources. The commands above regenerate it.

```sh
"$PY" -B "$bat_tools/check_bat_parity.py" "$work_dir/parent-standard" "$work_dir/candidate-standard" "$work_dir/parity.json"
```

Between reservations, prepare both W2 binaries and the trained J executables.

```sh
for name in parent candidate; do
    "$PY" -B "$bat_tools/build_bat_timing.py" "$work_dir/$name" "$work_dir/$name-standard"
done
```

The W2 clock patch derives from [Sol’s subphase clocks](../../zk60_sol_d101_ah_20261203/reproduce/RUNBOOK.md). It gives first-W2 and later claim weights distinct labels on both trees. Each arm checks its executable hash before use.

```sh
"$PY" -B "$bat_tools/time_bat.py" "$work_dir/parent" "$work_dir/candidate" \
    "$work_dir/parent-standard" "$work_dir/candidate-standard" "$work_dir/timing"
```

Run that command inside the timing reservation. The primary result is the first-W2 exclusive wall time on each side of the parent, candidate, candidate, parent crossover. Retain the sequence only when every run passes quiet admission and sampling, native receipt readback and accounting checks. The trained J comparison reads three measured requests per setting after warmup. Its timing scopes and frame accounting follow the [Target 1 reader](../../zk60_astra_d101_20261202/reproduce/RUNBOOK.md).
