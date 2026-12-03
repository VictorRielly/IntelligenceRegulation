# Reproduce the Target 4 candidate comparison

Use the project Python and prepared D100 fixture on the matched Metal host. Set `PY` and `D100_CLASSIFIER_FIXTURE` as in the [D100 runbook](../../zk60_astra_d100_20261202/reproduce/RUNBOOK.md). Run from the repository root. The integration and first-parent commits must be locally available. The staging script checks their ancestry, the only changed native source file and the independent observation recipes.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
export ZK60_GUARD_VRAM_CAP_MIB=32768
work_dir=$(mktemp -d /private/tmp/astra-eq-cache.XXXXXXXX)
base_tools="$PWD/results/zk60_astra_d101_20261202/reproduce"
bat_tools="$PWD/results/zk60_astra_d101_target3b_20261203/reproduce"
cache_tools="$PWD/results/zk60_astra_d101_target4_candidate_20261203/reproduce"
integration=525e794f8176e775c11f3d3d31889e550e0e0a73
parent=932d6a828d7eb31f3738592c922eb299dd495413
stage="$work_dir/stage"
"$PY" -B "$cache_tools/stage_pair.py" "$integration" "$parent" "$stage"
"$PY" -B "$base_tools/fixture_digest.py" "$stage/parent"
"$PY" -B "$base_tools/fixture_digest.py" "$stage/candidate"
"$PY" -B "$cache_tools/controls.py" build "$stage"
```

The control builds cover the ordinary parent and candidate, the candidate with actual Metal lookup markers, and a separate allocation observer on each revision. Fresh builds can always reproduce the ordinary parent. To reuse a prior fixed-coin parent, pass `--prior-controls` and its staged directory to `stage_pair.py`. The reuse reader checks source identities and verifies binaries, proof inventory and native log hashes. During the agreed hardware window, run the five profiles in each arm.

```sh
"$PY" -B "$cache_tools/controls.py" compute "$stage"
```

The exact counts come from the [baseline census](../../zk60_astra_d101_target4_20261203/CENSUS.json). Read all four parity reports, the activation report and the allocation report in `$stage/evidence` before timing. The allocation records preserve the lengths and allocated sizes returned by Metal for all four buffers. The candidate observer also prints the production planner’s existing table-entry count and plan-and-flatten clock. Each group has 256 entries. The staging manifest records both the authenticated Sol allocation overlay and the file digest after adding these two host-side values. The activation build uses a larger partials buffer to count actual shader workgroups. The timing build uses the production-size buffers.

```sh
"$PY" -B "$bat_tools/build_timing.py" "$stage"
```

Run each profile in its own agreed reservation after the integration suite, independent review and positive controls pass. Each profile runs parent, candidate, candidate, parent at the same capacity. J and W16R2 use release classifier and independent CPU guest processes. Serial J31 and the two-lane stream use fresh synthetic receipts. The observer records a timestamp after each compact first-fold permit is released. The reader matches these records to measured request or wave boundaries, including every warmup.

```sh
"$PY" -B "$cache_tools/measure.py" "$stage" "$work_dir/timing" --profiles J
"$PY" -B "$cache_tools/measure.py" "$stage" "$work_dir/timing" --profiles J31
"$PY" -B "$cache_tools/measure.py" "$stage" "$work_dir/timing" --profiles W16R2
"$PY" -B "$cache_tools/measure.py" "$stage" "$work_dir/timing" --profiles STREAM
cp "$cache_tools/GATE.json" "$stage/GATE.json"
"$PY" -B "$cache_tools/package_metrics.py" "$stage" "$work_dir/timing" "$work_dir/report"
```

The registered round threshold applies to the sum of the seven backend round calls per compact block. The full first-fold timer also includes begin, apply, finish and caller overhead. The separate release clock measures the whole proof without the timing overlay. For each metric, the spread is the larger absolute difference between the two parent measurements and the two candidate measurements. The stream reports both queue-to-last-proof and queue-through-last-check, measured with two lanes, six workers per lane and eight shared fork slots.
