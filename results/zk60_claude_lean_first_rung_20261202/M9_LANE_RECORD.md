# D98 Lean lane, milestone 9: the two joins and the step-local stability theorem (2026-12-03)

Branch `claude/lean-first-rung-m9`, base `a276e5c7d` (perf/zk-batch-optimizations, after milestone 8's merge). No Rust
changed.

## Files

- `formal/ZK60Formal/B6bFirstJoin.lean` (new): the two joins named in the milestone 8 review
- `formal/ZK60Formal/FSPathWideStep.lean` (new, generic): `chain_sound_wide_seq_step`
- two import lines in `formal/ZK60Formal.lean`

## The two joins

- **Join 1.** `nest_chainFrom_chain`: the verifier's nest chain `chainFrom G [] items` is a `Chain` from the start,
  with the verifier's queries.
  - **`gYlog_stable_of_cRd`** combines `hroot_of_cRd` with the stability argument. Suppose a sub-protocol's reader on
    that chain has read round `i` (with a message, label not a rekey label) as the root that the W2 reading names, and
    the chain's queries are in the log. Then a longer log gives the same W2 message. No `hroot` premise is left; it
    comes from the reader.
- **Join 2.** `rekeyR_w2Root_block`, `rekeyR_w2Root_joint`: with `R := rekeyR`, the block's and J's W2-root labels (as
  `ascii`) are not rekey labels (from `stdStrs_not_rekey`).
- As the review notes, the W2 decoding from `w2Tab` is used only under the extraction event.

## A structural finding for (d), and the step-local theorem

The log-reading chain theorems (`chain_sound_wide_seq`; on the code chain `fs_code_chain_ever_log_pos`,
`fs_code_chain_sound_sched_log_pos`) ask `hstab` for EVERY continuation `ext` of a logged prefix:
`St P (τ ++ ext) ↔ St P' (τ ++ ext)`.
- The code-chain form even fixes one prefix length `s` before every window.
- The W2 message is extracted at a root absorbed in the middle of the first rung's window. Its absorb can lie in an
  unlogged `ext`, so a state that reads it is NOT stable in that sense. The existing log-reading compositions therefore
  cannot carry the adaptive W2 extraction as stated. This is Audit J finding 1 in its precise form.
- `chain_sound_wide_seq`'s proof uses `hstab` only at `ext = []` and at one step of entries. So:
  - **`chain_sound_wide_seq_step`** gives the same bound, `q·εmax + B + coll`, under the step-local premise: stability
    of `St P τ` and of `St P (τ ++ one step)` for a logged chain `τ`.
  - For the first rung, the root's absorb is its own step, before the positions' squeeze step. When the squeeze step
    is the one charged, the absorb is in `τ`, which is logged (`gYlog_stable_of_cRd`). When the absorb step is charged,
    the rung's state does not read the pending message.
- **Open:** the same weakening through the code-chain versions (`CountW16Chain.lean`). Their proofs reach
  `chain_sound_wide_seq` through `fs_code_chain_ever_log_pos`. A step-local `hstab` must be carried to that level, and
  then to the first rung's schedule. That is the next step of (d), before (e) and the Audit M lift.

## Gates

- **Whole-tree build and axioms:** `cargo zk lean` PASS. The build is guard run `97012f38a7df` (4148 jobs). The axioms
  checks are `2eb3f80dea3b` (44 modules, 2772 declarations, only the three allowed axioms), J4 `1b9185b8eadd` and J5
  `b3b51a25ed78`.
- **Separate axioms check** for the modules outside the B6b/J pattern (guard `7f65144c673f`):
  - `chain_sound_wide_seq_step`, `fs_code_handoff_log_pos` and `handCs_frame` show only `propext`,
    `Classical.choice`, `Quot.sound`.
  - `CodeHandoff.lean` (milestone 6) had not been covered by `cargo zk lean`'s axioms set before this check.
  - The check exited 1 only because its probe of `cRd_msg_mem` named a module the probe file does not import. That
    lemma is in `B6bFirstRoot.lean`, which the `cargo zk lean` axioms set covers.
- No `sorry`.
- Name scan: 5 new names, 0 duplicates, 0 base-name hits.
- `rfl` closes: none between different fold functions.
- **Pause:** PAUSED for Astra's 05:09:29Z NOTICE (posted 05:09:44Z). Builds ran only after her END at 05:33:14Z.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read `B6bFirstJoin.lean` in full and `FSPathWideStep.lean`'s statement and the two `rfl` closes (lines 197, 215): both
  close definitional goals after rewriting (`List.range_add`/`map_map`; `link` of the same item), not equalities between
  different fold functions. No `sorry`.
- The joins hold as stated: `gYlog_stable_of_cRd` now takes `hroot` in the reader's own terms (`ptr[i]?`), and both
  W2-root labels are proved non-rekey with `R := rekeyR`.
- `chain_sound_wide_seq_step` repeats `chain_sound_wide_seq`'s proof with the weaker premise. Under D102 the original
  should become a corollary of the step-local version (the strong premise implies the weak one), so the proof exists
  once; a follow-up, not a blocker.
- The axioms gap found here (the `cargo zk lean` axioms check selects only `B6b*`/`J*` modules) is a gate fix, assigned
  separately.
