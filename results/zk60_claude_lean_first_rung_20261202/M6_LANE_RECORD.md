# D98 Lean lane, milestone 6: Audit L's findings and the hand-off composition (2026-12-03)

Branch `claude/lean-first-rung-m6`, base `ceecabf77` (perf/zk-batch-optimizations, after milestone 5's merge). No Rust
changed.

## Files

- `formal/ZK60Formal/B6bFirstRound.lean`: Audit L finding 1, each round at its own error; the run-level total
- `formal/ZK60Formal/CodeHandoff.lean`: item (e), the hand-off composition on the code's chain (generic, D102)
- `formal/ZK60Formal/B6bFirstChain.lean`: Audit L findings 2 and 4
- two import lines in `formal/ZK60Formal.lean`

## Audit L finding 1 (HIGH): the run-level budget

- `rung_rbrWideT_round`: a rung's rounds, each at its own error (`rung_rbrWide`'s proof, round by round).
- `firstPathT_rbrWideT`, `first_path_sound_round`: the bind and the child on one chain, each round charged its own error.
- `firstRoundV2_tot_le`: the /2 block's first rung is at most `23/2^108`, about 2^-103.48 (it was `11·2^-106`).
- `firstRoundJ_tot_le`: J's source rung is at most `9/2^108`, about 2^-104.83.
- **`firstRound_run_le`: all 26 block first rungs plus J's source rung come to at most `607/2^108`, about 2^-98.75.**
  - That is **above D63's query-free `2^-100`**: one zone cannot hold every first rung, even with the sharp per-round
    count.
  - Python check with exact rationals and the real biases: per block 14.01/2^108 (2^-104.19), J 5.01/2^108
    (2^-105.67), run 369.4/2^108 = **2^-99.47**. The proved bounds are loose: they use bias ≤ 3/2. Even the exact
    run total is above 2^-100, so the conclusion stands. That comparison is a computation, not a Lean lower bound.
- `zone_block_first_le`: a block-local zone fits, at `412/2^110` (εZone8B, one block's first rung, J's source rung and
  the collision terms).
- So the first rung meets the target only under path-wise zones that hold one block each (`FSPathBlock.lean`'s
  `hpath`).
- **For the console:** either the run's zone structure has that form for the first rungs (a premise still to prove),
  or the budget needs a ruling.

## Item (e): the hand-off composition (`CodeHandoff.lean`, generic)

- `handRel`, `withRel`, `handCs`: the sender is released once the chain is past the receiver's window, at a step's end,
  with the receiver's start claim false. The receiver is never released.
- **`handCs_frame`**: `hframe` holds for every pair. A releasing step either crosses the window inside a step, which is
  impossible (`tRem_stE_take`), or starts at the window, where the receiver is doomed. Otherwise the sender was already
  released.
- `allSt_pair`, `rdAlive_at_start`.
- **`fs_code_handoff_log_pos`**: two log-reading sub-protocols with a hand-off, on the code's chain with the
  per-position count. The probability that the sender enters doomed while the receiver is alive at the end is at most
  `q·εmax + (n₁ε₁ + n₂ε₂) + coll`. It holds under `hhand` (the receiver's start claim makes the sender alive at the end)
  and the stability, window and skeleton premises.
- Not yet: the instance for the first rung's bind and child, which means discharging `hhand` and `hstab` through
  `cRd`, plus the later rungs.

## Audit L findings 2 and 4

- `toTN` now keeps the hand-off's key and `prev` (`keyBytes k ++ prev`), so the reader can check both. `prev` is the
  deterministic `(anchorPrev …)/(contextPrev …)/(firstPrev …)/(jointChildPrev …).state` in each `*_chain` lemma.
- `rekeyLabels`, `rekeyR`, `handoffStdLabels`: the code's five hand-off labels and the hand-offs' other labels.
- The `decide` proofs that they are disjoint FAILED. `ascii` (`String.toUTF8`) does not reduce in the kernel.
  - That check, and the run-wide label check, remain open.
  - They would need byte-list literals, as `L5Check.lean` does.
- Citations fixed: `tower.rs:596-605` (context) and `:1131-1133` (`absorb_terminal`).

## Open

- **(e):** the first rung's instance of `fs_code_handoff_log_pos` (bind `hhand` through `cRd`), then the later rungs.
- **(d):** `hstab` on the code chain, matching the round-(k+1) labels `b6b-bind-w2-before-old-positions` /
  `joint-classifier-w2-root-before-source-columns` (Audit L finding 3); the W2 extractor under `tags .w2`.
- **(c)**, **(b)** and **(a):** untouched this milestone.
- No `hFirst` or `hFirstJ` use is discharged.

## Gates

- Whole-tree build and axioms: `cargo zk lean` PASS. The build is guard run `a9ae7c370d02` (4144 jobs). The axioms
  checks are `f6ca2f6afa08` (41 modules, 2732 declarations, only the three allowed axioms), J4 `c9c5ede13b3a` and J5
  `76d72388b78e`. An earlier pass (`365a078a28ae`) ran before a doc-comment edit.
- No `sorry`.
- Name scan: 0 duplicates by fully qualified name; 0 base-name hits for the three files (63 base names). The control
  finds `firstRung`.
- `rfl` closes: none between different fold functions.
- Failed attempts: `r1` (two `decide`s, a sum rewrite, a missing `ENNReal.div_add_div`). In `r2` the numbers were
  corrected to 23/9/607: the first estimate of 22/8 was below the true bound.
