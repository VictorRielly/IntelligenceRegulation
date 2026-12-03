# Reproduce the trained J host diagnostic

Use the same private study directory and project Python described in the D100 refresh. The following procedures read the retained Target 4 instrumented sources, both release binaries, independent CPU checker, source manifest and fixed fixture. Recreate the stage with the Target 4 runbook if needed. A native run needs the project’s offline Cargo cache, model exports and Apple Metal host. [Previous staging and controls](../../zk60_astra_d101_target4_candidate_20261203/reproduce/RUNBOOK.md) · [Original six-crate and fixture identities](../../zk60_astra_d101_target4_candidate_20261203/SOURCE.json)

Run the source recipe at the repository root, with a new private destination. It authenticates the original six-crate inventory for each side, adds the observer to a detached copy and checks that the common changed files match on both arms. The only arm-specific source file is the first-fold implementation. The Mach wall clock, caller CPU clock and process resource snapshots use the platform definitions from the original lockfile's libc version.

```sh
set -eu
umask 077
export D100_REPO="$PWD"
export ZK60_GUARD_VRAM_CAP_MIB=32768
recipes="$PWD/results/zk60_astra_t4_host_diagnostic_20261203/reproduce"
work_dir=$(mktemp -d)
"$PY" -B "$recipes/stage_probe.py" "$original_stage" "$work_dir/probe"
"$PY" -B "$recipes/build_probe.py" "$original_stage" "$work_dir/probe" "$work_dir/build-candidate" candidate
"$PY" -B "$recipes/prepare_driver.py" "$original_stage/candidate" "$work_dir/build-candidate" "$work_dir/drivers/candidate"
```

Run each series in a separately coordinated timing window with the admitted 52-token fixture in `D100_CLASSIFIER_FIXTURE`. The series uses the project quiet-command guard, the trained driver's original ordinary prove/check pair and four observed prove/check receipts per arm. The ordinary candidate executable in the first series predates the runtime switch and runs with its original cache behavior in all four arms. Those ordinary times are environmental controls. Each new prove/check verdict must match the verified fixed-fixture verdict at the original floor. The checker itself predates the host observer.

```sh
"$PY" -B "$recipes/series.py" cache "$work_dir/drivers" "$work_dir/timing-cache"
"$PY" -B "$recipes/reduce.py" "$work_dir/timing-cache/cache.json" cache "$work_dir/CACHE.json"
```

The pre-registered rule called for the second crossover. It uses the same client and independent observed CPU checker in all four arms. The parent and candidate ordinary controls retain their respective original release binaries. The parent build only recompiles the Metal example. The existing D100 example-source adaptation drops the synthetic registration and restores the original release fork source before compiling. [Decision rule](../PLAN.md)

```sh
"$PY" -B "$recipes/build_probe.py" "$original_stage" "$work_dir/probe" "$work_dir/build-parent" parent
"$PY" -B "$recipes/prepare_driver.py" "$original_stage/parent" "$work_dir/build-parent" "$work_dir/drivers/parent" --checker "$original_stage/candidate"
"$PY" -B "$recipes/series.py" build "$work_dir/drivers" "$work_dir/timing-build"
"$PY" -B "$recipes/reduce.py" "$work_dir/timing-build/build.json" build "$work_dir/BUILD.json"
"$PY" -B "$recipes/provenance.py" "$work_dir" "$work_dir/SOURCE.json"
```

For the existing dataset, run just `reduce.py` on the published per-arm records. The original absolute-clock traces, native logs, receipts and build directories are in the private work directory. `read_probe.py` independently reconstructs every per-call record from those native outputs. It verifies the three source commitment buffers, counts all native first-fold commands and compact permits and confirms cache counters for each measured and warm request. The reader preserves the unmatched edges of the host clock interval. The register uses paired differences of medians from three steady requests per arm.

```sh
"$PY" -B "$recipes/reduce.py" "$recipes/../CACHE_ARMS.json" cache "$work_dir/CACHE.json"
"$PY" -B "$recipes/reduce.py" "$recipes/../BUILD_ARMS.json" build "$work_dir/BUILD.json"
cmp "$work_dir/CACHE.json" "$recipes/../CACHE.json"
cmp "$work_dir/BUILD.json" "$recipes/../BUILD.json"
```
