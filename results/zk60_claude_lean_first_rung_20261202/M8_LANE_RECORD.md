# D98 Lean lane, milestone 8 (first part): item (d), the W2 root from the schedule and the W2 message (2026-12-03)

Branch `claude/lean-first-rung-m8`, base `af743ca06` (perf/zk-batch-optimizations, after milestone 7's merge). No Rust
changed.

## Files

- `formal/ZK60Formal/B6bFirstRoot.lean` (new)
- one import line in `formal/ZK60Formal.lean`

## What is proved

**The scheduled reader's messages come from absorbs on the chain** (generic, any `Rounds`, any widths; D102).
- `RdMsgOk`, `rdMsgOk_step`, `rdMsgOk_foldl`, **`cRd_msg_mem`**: every round message that `cRd` has read (round `i`,
  with a message) is the data of an absorb under `R.lab i` among the entries it read.

**`hroot` discharged from the schedule.**
- `nest_entry_std`: on the nest chain, an entry read as an absorb under a non-rekey label is a `std` absorb of that
  label and data.
- **`hroot_of_cRd`**: suppose a sub-protocol's reader (window at `a`) on the nest chain's code items has read round `i`
  as the 32 bytes of `r`, where round `i` has a message and a label that is not a rekey label. Then the chain holds
  the `std` absorb of `r` under that label. This is `gYlog_stable_chain`'s `hroot`, as Audit L finding 3 asked.
- By `stdStrs_not_rekey` (milestone 7), both W2-root labels meet the "not a rekey label" side condition.

**The W2 message.**
- `w2Tab`: the extracted W2 columns as the W2 table. Row `r` at position `j` is the reader `rd` applied to the column
  extracted at `j`'s domain index, and `0` where no column is extracted.
- `w2MsgOf`: its decoding (`decodeRows`, as for the source).
- `w2Tab_some`: at a position with an extracted column, the table is that column read. Combined with
  `firstW2_auth_eq_extracted`, the table at an accepted position is the accepted column.
- **Not done:** the concrete `rd` for the code's W2 layout. A W2 column has `(rows + 1)·2` base words read as `Fp2`
  rows; tying that to the model's `ν` is part of (b).

## Open (this milestone's remaining scope)

- **(d):** the full `hstab` on `allSt` for the rung's code sub-protocol. Its message decoder `dec` must read round
  k+1's bytes as the root, so `rootOf ∘ dec = digOf?`.
- **(e):** the first rung's instance of `fs_code_handoff_log_pos` (`hhand` through the bind's statement reader `xOf`
  and `cRd`'s freezing).
- **Audit M lift:** replace `JRunSound.lean:818`'s union bound with the zone composition on the log-reading chain;
  include the later rungs.
- No `hFirst` or `hFirstJ` use is discharged.

## Gates

- **Whole-tree build and axioms:** `cargo zk lean` PASS. The build is guard run `8382847736d4` (4146 jobs). The axioms
  checks are `644a080b4372` (43 modules, 2767 declarations, only the three allowed axioms), J4 `33073ce2c872` and J5
  `e83c93ff51ce`.
- No `sorry`.
- Name scan: 10 new names, 0 duplicates by fully qualified name, 0 base-name hits.
- `rfl` closes: none between different fold functions.
- Failed attempts: `rt1` (the absorb case's split, binder syntax) and `rt2` (one rewrite), both fixed.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read `B6bFirstRoot.lean` in full. No `sorry`; no `rfl` closes; the reader lemmas are generic (D102).
- Two joins remain for whoever plugs this in, both stated here so they are not assumed:
  - `hroot_of_cRd` concludes membership in `chainFrom G [] (heads.flatMap S.items)`, while `gYlog_stable_chain`'s
    `hroot` asks for membership in the `τ` of its `Chain G τ qs` premise. The use site must supply that the
    schedule's chain is that `τ`.
  - Its side condition `R (Rr.lab i) = false` meets `stdStrs_not_rekey` only once `R` is `rekeyR` and `Rr.lab i` is
    the `ascii` of the W2-root label; that identification belongs to the J round tables.
- `w2Tab` reads `0` at positions with no extracted column, so decoding is sound only where the accepted positions are
  covered by extraction (`firstW2_auth_eq_extracted`); outside that event the bound `firstW2_extract_fail` applies.
