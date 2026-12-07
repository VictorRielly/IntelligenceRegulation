# D109 Salted-Leaf Profile J v2 Implementation Record

- **Decision:** D109 (`docs/zkmatrix-poc/ZK60_DECISIONS.md`)
- **Brief:** `docs/zkmatrix-poc/ZK60_D109_SALTED_LEAF_BRIEF.md`
- **Branch:** `agy/salted-leaf-j2` (base `d1f80e878`, `origin/perf/zk-batch-optimizations`)
- **Worktree:** `.agy-worktrees/salted-leaf-j2`

---

## Step 1: Lean Model Twins and Corpus Checker (§5)

### Commits
- `fe4c18678`: `D109 Lean twins: single-query salted column leaf (ExecMerkleSalted, ProverCommitSalted, HonestShieldProgSalted, L5SaltedCheck)`
  - Strictly new files only (`0` existing Lean files modified, including `formal/ZK60Formal.lean`, which can receive root imports in a separate commit if desired on review).

### New Lean Modules (4 files, 1,144 lines)
1. `formal/ZK60Formal/ExecMerkleSalted.lean` (`ZK60.Exec`, `ZK60.Exec.Salted`):
   - `saltedColLeaf (H : HIn → Dig) (tag : MTag) (s : Dig) (col : List Fp) : Dig := H ⟨tag.leaf, s.toList ++ colBytes col⟩`
   - `verifyColumnSalted`: executable single-query column verifier (path depth, column length, `verifyPath` from `saltedColLeaf`)
   - Length separation: `saltColBytes_length` (`32 + 8 * col.length`), `saltColBytes_length_ne_47`
   - Binding for the new leaf: `splitSaltCol` / `splitSaltCol_append`, `saltedColLeafQ_inj`, `saltedColLeaf_binding_local`, `saltedColLeaf_binding_of_inj` (collision-free `H` implies equal salts, equal columns, and equal column bytes), `saltedColLeaf_collision`
   - One-query Merkle model & ROM binding: `SaltedMerkleEnc`, `saltedMerkleEnc`, `foldPath_eq_climbSalted`, `verifyColumnSalted_iff`, `saltedMerkleEncB` (`L ≥ 64`, `L ≥ 32 + 8 * rows`), `opensSaltedB_iff`, `exec_merkle_binding_salted` and `exec_merkle_binding_salted_pair` (`collBound (q + 2 * (h + 1)) Dig`)
   - Non-vacuity (`ZK60.Exec.Salted.nonVacuitySpec` / `nonVacuity`) and negative controls (`salted_fixture_checks`: tampered salt, tampered word, and v1-vs-v2 leaf mismatch all return `false`).
2. `formal/ZK60Formal/Lib/SegmentRun/JHonest/ProverCommitSalted.lean` (`ZK60.Lib.SegmentRun.JHonest.ProverCommitSalted`):
   - `authenticateSalted`, `commitRowsWithS`, `commitRowsS`, `openingS`
   - `commitRowsWithS_total`, `commitS_after_switch`, `committed_column_verifies_salted`
   - Non-vacuity (`nonVacuitySpec` / `nonVacuity`, `STRONG`) and negative controls (`saltedOracle_fixture`: invalid pads -> `none`, tampered salt -> `authenticateSalted = false`).
3. `formal/ZK60Formal/HonestShieldProgSalted.lean` (`ZK60.HonestShield`, `ZK60.HonestShield.Salted`):
   - `leafAtSalted`, `rootOfSalted`, `pathOfSalted`, `verifyPath_honest_salted`, `verifyColumnSalted_honest`
   - One-query `RootProg` twins: `saltedColLeafColP`, `saltedColLeafP`, `rootOfSaltedP` (`Sep key` for all `key`, `SqLE 0`, exact `final_eq`)
   - Zero-`.dep` `PProg` leaf layer: `saltedLeafLayerPProg`, `saltedLeafLayerPProg_run`, `saltedLeafLayerPProg_spec` (`PtLE n`, `QLE n`, `DepIn ∅`)
   - Non-vacuity (`ZK60.HonestShield.Salted.nonVacuitySpec` / `nonVacuity`).
4. `formal/ZK60Formal/L5SaltedCheck.lean` (`ZK60.Exec.L5Salted`, standalone `main` corpus checker):
   - Corpus format for v2 salted leaves and openings (`MTAG`, `MSLEAF`, `MSLEAF_NE`, `MKS`, `PCSS`/`PCSG`/`PCSP`/`PCSC`/`PCSSEND`), supporting both positive (`expected = 1`) and negative (`expected = 0`) items; ignores v1 records cleanly.
   - Exported from `zkp-core/tests/lean_l5_export.rs` and run against Rust-generated v2 vectors in Step 2 once the Rust `LeafRule::SaltedColumn` implementation lands.
   - Non-vacuity (`ZK60.Exec.L5Salted.nonVacuitySpec` / `nonVacuity`).

### Gate Verification (`agysalt-g1`)
- Gate log: `zk_agysalt-g1.out`
- Gate log SHA-256: `8ba015311ada24e7d9acc01642303244d407e88f1477b492cf20242c7d8e7807`
- Key PASS lines:
  - `zk lean source: 1301 source modules (no Lean placeholders)`
  - `zk lean: 1218 modules in the axioms scope (J, Lib, and their imports)`
  - `zk-lean-build ... Build completed successfully`
  - `zk lean names: 49648 distinct qualified exports; 2110 shared base names` (`0` full-name collisions)
  - `ZKLEAN NONVACUITY OK: 484 owned, typed witnesses`
  - `AXIOMS OK: 1216 modules, 45396 declarations, only propext / Classical.choice / Quot.sound`
  - `zk lean: PASSED`
- Kernel meta-audit (`scripts/zk60_j10_audit.py --base d1f80e878 --target HEAD`):
  - `[PASS_WITH_SPOTLIGHTS]`: 4 target modules, 197 decls, 80 thms, axioms OK across all 4 modules (`ExecMerkleSalted`, `HonestShieldProgSalted`, `L5SaltedCheck`, `ProverCommitSalted`), `ProverCommitSalted=STRONG`, `0` FAILs (`NEW_MODULE_NOT_ROOT_IMPORTED` warnings expected since `formal/ZK60Formal.lean` was left untouched per §5).

---

## Step 2: Rust CPU Path, Unit Tests, and Corpus Export (Pending)

## Step 3: Metal Kernel and CPU/GPU Parity (Pending)

## Step 4: End-to-End Shieldstral T128 Classify Verification at v2 (Pending)
