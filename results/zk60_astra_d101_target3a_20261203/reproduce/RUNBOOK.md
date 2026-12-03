# Reproduce the Target 3a measurements

Run from the repository root on the matched Metal host with the project Python, offline Rust dependencies and the provisioned trained fixture. The [D100 runbook](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md) describes these inputs. Read the pinned integration, first parent and candidate Metal file digest from the source record. The stage verifies Git ancestry and requires exactly one changed native file.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
base="$PWD/results/zk60_astra_d101_20261202/reproduce"
t2="$PWD/results/zk60_astra_d101_target2_20261203/reproduce"
t3="$PWD/results/zk60_astra_d101_target3a_20261203/reproduce"
work_dir=$(mktemp -d "${TMPDIR:-/tmp}/astra-prefill.XXXXXXXX")
"$PY" -B "$t3/stage_pair.py" "$INTEGRATION" "$PARENT" "$CANDIDATE_WIDE_SHA256" "$t3/sol" "$work_dir/stage"
"$PY" -B "$base/fixture_digest.py" "$work_dir/stage/timing-parent"
"$PY" -B "$base/fixture_digest.py" "$work_dir/stage/timing-candidate"
"$PY" -B "$t3/build_series.py" controls "$work_dir/stage"
```

`PARENT_GEOMETRY` points to the independent five-profile caller capture from the baseline. Its native source inventory must match the ordinary parent. The control reader checks the number of poisoned-output scans against those actual calls. Run the fixed-coin controls in their own agreed hardware window. The baseline and production candidate use the five standard profiles, including one-worker J31. The separate candidate sentinel scans every returned word and digest after the download. The staging script checks the ordinary file against the pinned source and archived census patch. For each control size, it applies the census and poison overlays in both orders and requires identical bytes. The source manifests retain both preimages, the final digests and the six-crate inventories.

```sh
"$PY" -B "$t3/parity_series.py" "$work_dir/stage/parity-parent" "$work_dir/stage/parity-candidate" \
    "$work_dir/stage/parity-sentinel" "$t3/sol" "$work_dir/controls" \
    --caller-geometry "$PARENT_GEOMETRY"
```

Build the serial examples and native J31 executables through the shared build guard. The reference binaries use the published D100 reference harness. The timing binaries add the fixed D100 observers, Sol’s output clocks and the Darwin VM counters to the native source.

```sh
"$PY" -B "$t3/build_series.py" timing "$work_dir/stage"
```

Reserve a quiet host for each series. Each serial window includes uninstrumented reference requests, an observer warmup, three observer requests and native verification. Both revisions run in parent, candidate, candidate, parent order. The stream uses two lanes, six workers per lane and the selected production schedule. Each run produces two warmups and six steady proofs with independent native readback. The guard admits up to 64 GiB RSS and 32 GiB GPU memory.

```sh
for profile in J J31 W16R2; do
    "$PY" -B "$t3/serial_series.py" "$work_dir/stage/timing-parent" "$work_dir/stage/timing-candidate" \
        "$profile" "$work_dir/serial"
done
"$PY" -B "$t3/stream_series.py" "$work_dir/stage/timing-parent" "$work_dir/stage/timing-candidate" \
    "$t2" "$work_dir/stream" --schedule ab
"$PY" -B "$t3/package_metrics.py" "$work_dir/stage" "$work_dir/controls" "$work_dir/serial" \
    "$work_dir/stream" "$t3/sol" "$work_dir/report"
```

The source-commit wall and process CPU columns use the archived D100 phase boundaries. The observer independently times host output initialization, copying and the shared session lease. Its VM records take four Darwin task snapshots for each eligible commitment. They partition task-wide page faults, page-ins and copy-on-write faults into setup before acquisition, acquisition, and the acquired session. Each serial request has separate counts. The stream sums across overlapping call intervals, which can include another worker’s faults. These counts measure changes in process VM activity and cannot identify the virtual address or instruction responsible for a first-touch fault.

The raw harness creates transient proof frames and local model references. The shareable results retain readback evidence, the number of checked words and digests, native binary identities, quiet-window samples and guard identifiers.
