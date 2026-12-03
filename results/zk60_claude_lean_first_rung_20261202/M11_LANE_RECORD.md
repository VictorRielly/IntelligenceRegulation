# D98 Lean lane, milestone 11 (first step): (e) restated on the step-local code-chain theorem (2026-12-03)

Branch `claude/lean-first-rung-m11`, base `87bca1ac9` (perf/zk-batch-optimizations, after milestone 10's merge). No Rust
changed.

## Files

- `formal/ZK60Formal/CodeHandoffStep.lean` (new, generic, D102)
- one import line in `formal/ZK60Formal.lean`

## What is proved

**`fs_code_handoff_log_pos_step`**: `CodeHandoff.lean`'s two-sub-protocol hand-off composition on
`fs_code_chain_sound_sched_log_pos_step`. The bound is unchanged:
`q·εmax + (n₁ε₁ + n₂ε₂) + coll`.

Its stability premises are weaker than the original's in two ways:
- **Step-local.** They are asked only on the prefixes of a logged chain, and of that chain followed by one step.
- **At the reader's actual reading.** Each sub-protocol's `rdAlive` must be stable on those prefixes (`hrd₁`, `hrd₂`).
  The receiver's start claim must also be stable (`hst0`). These replace the original's EQUALITY of statement functions
  `St hdr = St' hdr`.

The rung's statement reads the W2 message from the log, so it cannot satisfy that equality for every round
transcript. It can satisfy the iff at the transcript the reader actually read, once the root's absorb (a step before
the positions' squeezes) is logged.

## Open items for the first rung (resumed later, per D103, as the D102 library's first client)

The first rung's instance: `c₁ := bindCSub` (independent of the log, so `hrd₁` is `Iff.rfl`) and
`c₂ := rungCSubLog P`. The obligations:
- `hst0` holds: the rung's start state is `Good`, which does not read `gY` (`rungSt_withY_congr` at `[]`).
- `hrd₂` follows from `cRd_msg_mem`, `nest_chain_absorb_logged` and `gYlog_stable`, plus one more reader lemma: a round
  read as complete was completed by a squeeze AFTER its message's absorb, so the absorb lies in the logged chain and
  not in the one step after it.
- `hhand` goes through the bind's statement reader (`xOf`) and `cRd`'s freezing.
- `StepsOK` for the nest items is done (`stepsN_ok`).
- After that: the Audit M lift.

## Gates

- Module build PASS (`hs2`, 3451 jobs).
- **Whole-tree build and axioms:** `cargo zk lean` PASS. The build is guard run `6541f0d326f0` (4149 jobs). The axioms
  checks are `f78c4764e53a` (547 modules, 23,290 declarations, only the three allowed axioms), J5 `20174b74d020` and J4
  `91a7d8223eea`.
- No `sorry`.
- Name scan: 1 new name, 0 duplicates, 0 base-name hits.
- **Pauses.** My automatic NOTICE watcher handled two NOTICEs:
  - 07:09:59Z: it stopped a queued build before it ran and posted PAUSED at 07:10:00Z. Resumed after END at 07:26:10Z.
  - 07:49:38Z: it SIGTERMed the guard of my `zk-lean-build`, which had started the same second, and posted PAUSED at
    07:49:43Z. The lock was confirmed free at 07:50:01Z.

## Note on scope (D103)

Under D103 the first rung pauses here. The open items above stay listed for D102's step 4, which folds the first rung in as
`TowerGeom.first`. The Audit M lift was not started.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read `CodeHandoffStep.lean`'s statement and header: one theorem, generic (D102), no `sorry`, no `rfl` closes. The
  bound is `fs_code_handoff_log_pos`'s; only the stability premises are weaker (logged-chain prefixes and one step).
- The first rung pauses here under D103; its open items stay listed above for the library's step 4.
