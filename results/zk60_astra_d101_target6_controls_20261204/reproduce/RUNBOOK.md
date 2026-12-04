# Reproduce Target 6 qualification

The current comparison is parent `562f38edf` and its direct child `740bca7b5`. Run from the repository root with the provisioned Metal host, offline Cargo cache, project Python, exported trained model and 52-token fixture. Set `PY` to the project interpreter and `D100_CLASSIFIER_FIXTURE` to the fixture directory.

```sh
set -eu
umask 077
export D100_REPO="$PWD" ZK60_GUARD_VRAM_CAP_MIB=32768
recipes="$PWD/results/zk60_astra_d101_target6_controls_20261204/reproduce"
run_root=$(mktemp -d)
work="$run_root/study"
export ZK60_GUARD_HISTORY="$run_root/guard-history.jsonl"
"$PY" -B "$recipes/prepare_qualification.py" "$work" "$recipes/stage_salt_observer.py"
"$PY" -B "$recipes/native_controls.py" "$work"
"$PY" -B "$recipes/audit_controls.py" "$work" "$work/ACTIVATION.json"
"$PY" -B "$recipes/verify_fresh.py" "$work" "$work/FRESH.json"
```

The fresh rerun draws independent coins. Compare accepted receipt counts, frame inventories within each run, measured seed reads and the fixed outputs. The original fixed and ordinary evidence preceded the history rewrite. The measured six-crate inventories and the test relocation record identify the production bytes used for those proofs. The recorded fresh observer was rebuilt from the current candidate.
