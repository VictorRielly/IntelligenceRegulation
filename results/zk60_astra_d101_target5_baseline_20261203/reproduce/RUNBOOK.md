# Reproduce the first-W2 baseline census

Run from the repository root on the provisioned Metal host with the project Python in `PY`, the project model and verifier exports, and the original 52-token activation fixture in `D100_CLASSIFIER_FIXTURE`. The six production crate trees at the inspected revision match the retained Target 4 first parent. The stage script authenticates the ordinary D100 and fixed-control source inventories before overlaying them. It adds ownership markers at the real trained and synthetic protocol calls, Sol’s bitset observer, and an independent sorted-interval observer. Every native build and proof run below uses the shared resource guard. [Target 4 staging and fixture](../../zk60_astra_d101_target4_candidate_20261203/reproduce/RUNBOOK.md) · [Sol’s census schema](../../zk60_sol_d101_target5_plan_20261203/BASELINE_SCHEMA.md)

```sh
set -eu
umask 077
export D100_REPO="$PWD" ZK60_GUARD_VRAM_CAP_MIB=32768
base="$PWD/results/zk60_astra_d101_20261202/reproduce"
recipes="$PWD/results/zk60_astra_d101_target5_baseline_20261203/reproduce"
work_dir=$(mktemp -d)
stage="$work_dir/stage"
evidence="$work_dir/evidence"
mkdir "$evidence"
pin=7895240ac7f3e6ed4b825beebe3cb0f841072db7
"$PY" -B "$recipes/previous_bound.py" > "$evidence/PREVIOUS_BOUND.json"
"$PY" -B "$recipes/stage.py" "$original_stage" "$pin" "$stage"
"$PY" -B "$base/positive_controls.py" build "$stage/fixed"
"$PY" -B "$base/positive_controls.py" compute "$stage/fixed"
"$PY" -B "$base/check_controls.py" "$original_stage/ordinary-parent" "$stage/fixed" "$evidence/PARITY.json"
"$PY" -B "$recipes/census.py" fixed "$stage/fixed" "$evidence/FIXED_CENSUS.json"
```

Set `original_stage` to the retained Target 4 stage or recreate it with its referenced runbook. The ordinary parent requires its completed, verified five-profile fixed-control inventory for the parity comparison. A fresh reference build uses production randomness. Each trained request gets a newly launched Metal prover and a separate CPU verifier. W16R2 and J use the resident `serve` and `check-serve` commands. The /1 and /2 releases use `prove`, `verify` and a separate `input-owner` recheck of the private input opening. The main checker census uses the first intact verification. The synthetic J31 test writes and independently reads back its own frames using its one-worker native verifier in the same Metal test executable. Its fixture generates a distinct input for each request.

```sh
"$PY" -B "$stage/fresh/build.py" reference examples
"$PY" -B "$stage/fresh/build.py" reference tests
"$PY" -B "$recipes/run_fresh.py" "$stage" "$work_dir/fresh-run"
"$PY" -B "$recipes/census.py" fresh "$work_dir/fresh-run/requests" "$evidence/FRESH_CENSUS.json"
"$PY" -B "$recipes/provenance.py" "$stage" "$work_dir/fresh-run/requests" "$work_dir/fresh-run/guard.json" "$evidence"
```

The census JSON records each native side and public block index. The summary histogram groups identical rows. On fixed controls, the explicit intact-check markers distinguish the honest verifier from subsequent damaged-frame attempts. Each admitted row must match the independent sorted-interval result for long terms, keys, visits and occupied cells. The fixed reader also checks the original preregistered compact bounds. Fresh records preserve the observed distribution. The receipt reader reopens the stored frame bytes and checks their ordered SHA-256 digests. OS-random receipt digests and native run identifiers change on a new run.
