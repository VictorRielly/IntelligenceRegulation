# D98 Lean lane, milestone 3: the first rung under Fiat–Shamir (2026-12-02)

Branch `claude/lean-first-rung-m3`, base `b0d374345` (perf/zk-batch-optimizations). Rust read at that base (paths
under `ops/zkp-mvp/gpu-metal/`); citations in the file headers. No Rust changed.

## Files

- `formal/ZK60Formal/B6bFirstFS.lean` (pieces 1 and 3)
- `formal/ZK60Formal/B6bFirstNest.lean` (piece 2)
- `formal/ZK60Formal/B6bFirstExtract.lean` (piece 4, partly)
- three import lines in `formal/ZK60Formal.lean`

## What is proved

**Piece 1: the `RbrWide` instance with the bias factor.**
- `rung_rbrWide`: a rung's rounds (`ε`, `k` fold points, `t` positions, `1 + 2t` BAT draws) are `RbrWide (k + 3)`
  for any `LaterRung` family and any challenge derivations with bias factors. It is proved once. It serves the first
  rung's child (`firstRung … θ`) and J2's later rungs (`binLaterRung`).
- The state `rungSt` is built from `Good`, `AliveFold`, `AliveCol` and finally `nextVal = nextTgt`.
- `bind_rbrWide`: the bind is one round, with one draw per claim.
- `rung_rbrWide_code` and `bind_rbrWide_code` use the code's derivations: `challenge_fp2`, `challenge_indices`, and the
  BAT order `batOrder` (scalar, then `a_q`, `u_q`; `batOrder_some`).
- `firstRungV2_rungErr_le` and `jointSource_rungErr_le`: every child round is within `2^-106` at the installed first
  rungs (block `2^21`, J `2^20`, 275 positions). `bind_err_le` does the same for the bind.

**Piece 2: the nested transcripts.**
- `fs_nest_sound`: an outer clone, then a child chain whose head is read off the outer chain. It is `fs_tree_sound`
  with one fork and is generic (later rungs: each runs on a clone of the BAT state, a deeper nest; only two levels are
  done).
- `first_nest_sound`: the bind on the clone and the child on the child transcript. `hstart` and `hhand` are
  discharged; the error is `max(bind, child)`.
- `first_nest_sound_w2`: `Pr[¬FirstSrcGood ∧ both chains whole ∧ W2 claim true at the draws] ≤
  (q+ℓT)·max(bindErr, rungErr) + coll`. This is `hFirst`'s event on the digest model.

**Piece 3: the L8-5 transfer.** `rungCSub_rbr` and `bindCSub_rbr` apply `rbrWide_toCode` to both halves.

**Piece 4 (partly).**
- `towerTrue_of_claims` and `not_firstSrcGood_of_not_towerTrue`: with `csX := firstCsX coef (decodeRows enc e V)`,
  `¬TowerTrue` implies `¬FirstSrcGood` of the bind's statement (claims in the order `towerClaims`).
- `firstAH_extract_fail`: `extract_fail_run` at the A and H roots, `collBound T + (2T² + 3T)/|D|`.

## hFirst / hFirstJ

None is discharged. The uses are J6's `JBlockSound`, `JBlockFS`, `JBlockRel`, `JBlockM` and `JBlockDec`, and J7's
`JRunSound`, `JRunBridge`, `JRunHdr`, `JRunInst`, `JRunProf` and `JRunWide` (`hFirst`); and `JRunSound` and `JRunWide`
(`hFirstJ`). All take the probability of an event on the EXECUTABLE acceptance (`JAccW`, `RunAcc`) with an abstract
`W2Good` and an abstract `csX`. Three things remain:

- **(a) Schedule.** `JAccW`'s transcript must be read as `firstNestTree` at fixed offsets of the classifier chain. The
  code absorbs several items per round (bind: roots and values; `ε`: shape, roots, target and U sum; BAT: the targets
  and the label), and `ExecComposeFS`'s reader takes one, so the L10-3 split is needed.
- **(b) The executable W2 claim.** `W2Good` must be identified with `nextVal = nextTgt`. This is open from M2 (the
  outgoing W2 weights against `LaterRung.nextVal`).
- **(c) The extracted table.** `BindData.V` and `u` must be built from the extracted A and H columns, `coef` identified
  with `claimTerms`, and the folded column computed from opened columns equated with `folded ρ V` (via
  `firstAH_extract_fail`).

The theorems' acceptance is the digest model's (`Tree.Accepts`, final `rungSt`), not the code's. Checked field by
field: `first_nest_sound_w2`'s inner acceptance is exactly `rungSt_fin`'s equation. No non-vacuity record was made.

## Gates

- **Whole-tree build:** `cargo zk lean` PASS, guard run `78d2c948318d` (4137 jobs).
- **Axioms:** `1db40a953ee6`, 35 modules / 2568 declarations, only `propext`, `Classical.choice` and `Quot.sound`;
  J4 `df71a7ff1a3e`, J5 `b817825a4335`. The three new modules are B6b-prefixed, so they are in the check.
- **No `sorry`.**
- **Failed attempts:** `2aaf193e3088` (`batOrder_some`, the bias arithmetic, the exponent threshold) and
  `7d67fe7f661b` (ambiguous `ZClaim`).
- **Name scan:** 84 new names, 0 hits in `formal/ZK60Formal` (base names, any namespace). The control finds
  `firstRung`. `RungRd.w_pos` was renamed `w_cols`, because `Kind8B.w_pos` exists.
- **`rfl` closes:** only definitional unfoldings: one `foldl` step of the same fold in `tgt_snoc_lt` (after
  `List.foldl_append`), a list head, singleton indexing, and structure fields. No equality between different fold
  functions.
