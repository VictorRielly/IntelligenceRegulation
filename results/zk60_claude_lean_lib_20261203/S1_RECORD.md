# D102 library, step 1, sub-steps 1a and 1b (2026-12-03, D103)

Branch `claude/lean-lib-s1`, base `e0f5970f0` (perf/zk-batch-optimizations, after milestone 11's merge). Additive only:
no existing theorem changed.

## Files

- `formal/ZK60Formal/Lib/Schedule.lean`: the transcript layout as data
- `formal/ZK60Formal/Lib/CoinShift.lean`: the coin shift and its two law theorems
- `formal/ZK60Formal/Lib/Budget.lean`: error terms as functions of the parameters (D103)
- `formal/ZK60Formal/Lib/IOPComponent.lean`: the public-coin component (soundness core) and `seq`
- four import lines in `formal/ZK60Formal.lean`
- `ops/zkp-mvp/gpu-metal/checks/src/main.rs`: the module selection only (described below)

## What is proved, per module, with its non-vacuity witness

**`Schedule`.**
- Contents: `Schedule`, `pos` (the k-th matching operation, computed), `count`, `seq`.
- `posL_spec`: the position is valid and its operation matches.
- `posL_count_lt`: exactly k matches come before it.
- `posL_append_left`, `posL_append_right`, `pos_seq_left`, `pos_seq_right`, `count_seq`: positions under sequencing.
- Witnesses: `pos_example` (a concrete schedule's positions, by `decide`) and `posL_not_const`.

**`CoinShift`.**
- **`law_eq`**, **`joint_law_eq`**: the coin-shift law theorems, stated once.
- **`prod`**: two shifts on independent coins, i.e. the hiding half of `par`.
- `comp_view`: post-processing keeps the shift.
- Witnesses:
  - `coinShift_pad`: the one-time pad is a coin shift.
  - `not_coinShift_identity`: a view that shows the data is NOT a coin shift, so the predicate has content.
  - `pad_law_eq`: the law theorem holds at an actual instance.

**`Budget`.**
- `ErrTerm Θ` and `Budget Θ`: bounds are FUNCTIONS of a parameter record, as D103 requires.
- `total` with **`total_append`**: composition appends and every term stays symbolic.
- `total_mono`, `total_le_card_mul`.
- `slack` with `slack_pos_iff`: the room under a target at given parameters.
- `reparam` with `total_reparam`: a component's own parameters read from a profile's.
- Witnesses: `budget_example` (a computed total), `total_pos_of_mem`, `total_depends_on_param` (the total is not a
  constant).

**`IOPComponent`.**
- The structure: rounds, vector-challenge widths, message flags, `lang`, the round-by-round state, per-round errors
  `err`, `rbr : RbrWideT`, the start condition, `accepts`, and `final` (acceptance implies the final state).
- **`fs_sound`**: Fiat–Shamir on one chain, path-wise. The bound is `q·εmax + Σ_i err i + coll`.
- `budget` with `budget_total`: the component's errors as a `Budget`.
- **`IOPComponent.seq`** (with `seq_rbr`): two components on one transcript with a hand-off. Each round is charged its
  own error. The second component's statement is the first's statement plus its transcript.
- `seq_err_sum`: the composite's errors are the two sums added.
- `B6bFirstPath`'s bind-then-child is this shape with a one-round first component (not yet re-derived; that is step 2).
- Witnesses: `trivialIOP`, `trivialIOP_accepts_iff` (its acceptance is exactly the claim), and
  `trivialIOP_not_accepts` (a false claim is not accepted).

## The `main.rs` change (module selection only, to merge cleanly with Sol's checking machinery)

- The axioms check now also covers every module under `formal/ZK60Formal/Lib/`, at any depth.
- Module names map to paths (`Lib.X` → `Lib/X.lean`).
- An `import` line naming several modules is followed for all of them, which closes the limit noted in the review of
  milestone 10.
- Nothing else in the file changed.

## Not yet in step 1

- `CommitComponent`: commit, executable verify and `verify_iff`, extraction from the log, binding, view, public part,
  and hiding via `CoinShift`.
- `par` (on commitments: hiding by `CoinShift.prod`, error terms added).
- `fork` (on `fs_tree_sound`).
- `IOPComponent`'s completeness, honest prover and refusal fields. Step 1 has the soundness core only.

## Gates

- **`cargo zk lean` PASS.** The build is guard run `6376489bde8c` (4154 jobs).
- **Axioms** `52f0737570b7`: 566 modules, 23,588 declarations, only `propext`, `Classical.choice`, `Quot.sound`. The
  four `Lib` modules are in it: Budget 32 declarations, CoinShift 13, IOPComponent 42, Schedule 38. J5 is
  `df6857958c92` and J4 is `070f6ed89754`.
- The checks crate was built under the guard (`f65ceb7511d1`).
- No `sorry`, `admit` or `native_decide`.
- **Name scan:** 69 new declarations, 0 duplicates by fully qualified name.
  - Six base names also occur elsewhere: `fs_sound`, `law_eq`, `pos`, `prod`, `seq`, `total`.
  - All are namespaced in `ZK60.Lib` (`CoinShift.law_eq`, `Schedule.pos`, `IOPComponent.seq`, ...).
  - They are the D102 §3 names and are kept on purpose.
- `rfl` closes: none between different fold functions.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read the four modules' declarations and `IOPComponent.fs_sound` in full. It is a corollary of the existing
  `fs_chain_sound_of_rbrWideT`, i.e. the library reuses the proved core rather than restating it (D102's intent).
- One `rfl` (`Budget.total_nil`, the empty sum) is definitional; no `sorry`, no `native_decide`, no new axioms.
- Six base names repeat names elsewhere (`fs_sound`, `law_eq`, `pos`, `prod`, `seq`, `total`), all under `ZK60.Lib`.
  Rule for later steps: existing modules refer to them qualified (`Lib.seq`) and never `open ZK60.Lib` wholesale, so
  no existing name changes meaning.
- `checks/src/main.rs`: module selection only (every `Lib/` module at any depth; dotted names map to paths; `import`
  lines naming several modules are followed in full). Sol's D103 gate steps will rebase onto it.
