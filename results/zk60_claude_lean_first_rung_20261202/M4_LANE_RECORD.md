# D98 Lean lane, milestone 4: Audit J's items (g), (f) and part of (c) (2026-12-03)

Branch `claude/lean-first-rung-m4`, base `a3b36388a` (perf/zk-batch-optimizations). Rust read at that base (paths under
`ops/zkp-mvp/gpu-metal/`); citations in the file headers. No Rust changed.

## Files

- `formal/ZK60Formal/B6bFirstPath.lean`: item (g), the path-wise Fiat–Shamir count
- `formal/ZK60Formal/B6bFirstAH.lean`: item (f), two role-tagged extractions
- `formal/ZK60Formal/B6bFirstTable.lean`: item (c), in part: the table and U row from the opened columns
- three import lines in `formal/ZK60Formal.lean`

## What is proved

**(g) Path-wise count** (Audit J finding 4; D66(4)'s method, `FSPathRbr.lean`).
- `firstPath_rbrWideT`: the bind's round followed by the child's `k + 3` rounds is `RbrWideT` with per-round errors
  (bind `e₁`, child `e₂`), given that the child's start after round `r` is the bind's state after `r`.
- `first_path_sound`, `first_path_sound_w2`: `Pr[¬ FirstSrcGood ∧ whole chain ∧ W2 claim true] ≤
  q·max(bindErr, rungErr) + (bindErr + (k + 3)·rungErr) + coll`. Its acceptance is field by field
  `first_nest_sound_w2`'s (`rungSt` at full length at `(x, [r])`, i.e. `rungSt_fin`'s `nextVal = nextTgt`).
- `firstPathV2_tot_le` (block, k = 7) and `firstPathJ_tot_le` (J, k = 5): the query-free sum is at most `11·2^-106`
  (about 2^-102.54) and `9·2^-106` (about 2^-102.83). Before, the coarse count gave `ℓT·2^-106` with `ℓT ≥ 784`, about
  2^-96.4.
- `first_path_le_target`: `q·2^-106 + 11·2^-106 + coll ≤ εsTarget q` for `T ≤ 2^76`.
- `zone_with_first_le`: `εZone8B + 11·2^-106 + coll ≤ 2^-100` (460/2^110). So L18-2's single zone has room for a first
  rung. The run-level composition itself (`fs_path_run_8B`'s `hpath` with the first rung as a sub-protocol) is not
  built.
- **Model change, stated honestly:** the digest model is ONE chain of `k + 4` rounds. The code runs the child on a new
  tagged transcript that absorbs the clone's state and draw counter, so as a hash chain it continues from the clone.
  That the code's `new_tagged` anchor is an injective chain link is part of item (e), not proved.

**(f) Two extractions** (Audit J finding 3).
- `firstAH_extract_fail2`: any two Merkle encodings on one oracle, one root each, failure at most
  `2·(collBound T + (2T² + 2T)/|D|)`. No separation between the two tags is assumed.
- `authenticate_opensV`: a column the executable `authenticate` accepts is `Opens` of `merkleEncV (tags s.role)` at
  depth `codeLog`, with the role's lane count.
- `firstAH_code_extract_fail`, `firstA_auth_eq_extracted`, `firstH_auth_eq_extracted`: the code's instance, A under
  `tags .a`, H under `tags .h`. Outside the failure event, every accepted A (H) column is the extracted one.
- `firstJ_extract_fail`, `firstJ_auth_eq_extracted`: J's root under `tags .joint`.

**(c), in part.**
- `rowIdx` (top bit first), `cwB`, `sum_cwB`: the code's `eq(ρ, i)` weights over `2^k` indices equal the model's
  `L ρ b = ∏ bitW (ρ j) (b j)` over the cube, at `rowIdx b`.
- `eqW_toK_cwB`: `eq(point, i)` read in `K` is `cwB`.
- `srcTab`, `srcURow`, `srcCol_folded`, `srcCol_folded_tab`: when `srcCol` succeeds on a column `w j` (A's words then
  H's), its folded value is `(binLaterRung …).folded ρ (srcTab w) j` and its U value is `srcURow w j`.

## hFirst / hFirstJ

None is discharged. The uses are J6's `JBlockSound`, `JBlockFS`, `JBlockRel`, `JBlockM`, `JBlockDec` and J7's
`JRunSound`, `JRunBridge`, `JRunHdr`, `JRunInst`, `JRunProf`, `JRunWide` (`hFirst`), plus `JRunSound`, `JRunWide`
(`hFirstJ`). Every one needs all of the following, and each is still open:
- **(a)** `JAccW`'s transcript read as the first rung's chain at fixed offsets, with L10-3's multi-absorb split.
- **(b)** `W2Good` defined as "the Rust's W2 batch is true of the extracted W2 message" and equated with
  `nextVal = nextTgt`. The target half follows from `draws` and `srcCol_folded_tab`. The weights half does not yet:
  `generatorWeights`, `addTerms`, `maskTargetAdd` against `src`, `upart`, `fin`, `uEv` on the W2 layout.
- **(c), the rest:** `coef` identified with `claimTerms`; the table on all positions (the extractor's columns away from
  the drawn positions); the tie to `xtE`'s planes.
- **(d)** The W2 root is absorbed adaptively, so `RungRd.gY` must become a log-reading extraction at the W2 root's
  absorption, with stability.
- **(e)** The composition on the code's `newTagged` byte chain. `CountW16Chain.lean`'s
  `fs_code_chain_sound_sched_log_pos` already combines the code chain, log-reading schedules and the per-position
  count. It is the natural target for (d), (e) and (g) together.

## Gates

- **Whole-tree build and axioms:** `cargo zk lean` PASS. The build is guard run `4d4bb533cf36` (4140 jobs). The axioms
  checks are `6fcaa5e16e26` (38 modules, 2624 declarations: only `propext`, `Classical.choice`, `Quot.sound`; the
  three new modules are B6b-prefixed, so they are in the check), J4 `fad70123d5e3` and J5 `5c0955932661`.
- No `sorry`, `admit` or `native_decide` in the three files.
- Name scan: 42 new names; 0 duplicates by fully qualified name and 0 hits by base name (any namespace). The control
  finds `firstRung`.
- `rfl` closes: none between different fold functions. `trSum_le_along` is reused; `firstPath_rbrWideT` uses
  definitional unfolding of `firstPathW`, `firstPathEr` and `List.append` on a cons.
- No non-vacuity record was made.
- Failed attempts: `b1` (rewrite patterns, `colRow`'s implicit `U`, a missing `Fintype μ`) and `b2` (the applied
  `Fin.consEquiv`), both fixed.
