# D98 Lean lane, milestone 7: item (d) with Audit L findings 2 and 3 (2026-12-03)

Branch `claude/lean-first-rung-m7`, base `0b9d98769` (perf/zk-batch-optimizations, after milestone 6's merge). No Rust
changed.

## Files

- `formal/ZK60Formal/B6bFirstW2.lean` (new)
- one import line in `formal/ZK60Formal.lean`

## What is proved

**Audit L finding 3: the W2 root under its exact label.**
- `absLbl`, `absLbl_absorb`: a query read as "the digest absorbed under label `lbl`". The code's absorb of `r` under
  `lbl` reads back as `r`; any other label reads as nothing.
- `nest_chain_absorb_logged`: if a nest chain holds the absorb of `r` under `lbl`, its queries include one read as
  `r`. In the code, the W2 root's absorb is round k+1's item before the positions' squeezes (their chain
  predecessor), so it is in the queries of any chain prefix that reaches the positions.
- **`gYlog_stable_chain`**: the log-reading W2 message with `absOf := absLbl lbl` is frozen once such a prefix is
  logged. This is the content of `hstab` for the W2 reading, taken from the chain itself.
  - The labels are `b6b-bind-w2-before-old-positions` (block) and `joint-classifier-w2-root-before-source-columns` (J).

**The code's W2 extraction.**
- `w2ColX`: the columns extracted under `merkleEncV (tags .w2)`.
- `role_auth_eq_extracted`: for any role, a column the executable `authenticate` accepts is the extracted one.
- `firstW2_auth_eq_extracted`, `firstW2_extract_fail`: the same at `.w2`, with the failure bound.

**Audit L finding 2: label disjointness.**
- `byteArray_toList_eq`, **`ascii_injective`**, `rekeyR_ascii`.
- **`rekeyStrs_rekey`**, **`stdStrs_not_rekey`**: the five hand-off labels are rekey labels. The hand-offs' 16 other
  labels and the two W2-root labels are not.
  - Proof: `decide` on the strings, carried over to `ascii` bytes by `ascii_injective`.
  - Byte literals were not needed: `ascii` does not reduce in the kernel, but `ascii` is injective.
- Not checked: the run's other labels.

## Open

- **(d):** decoding the extracted W2 columns into the message, and `hstab` on `allSt` of the scheduled reader.
- **(e):** the first rung's instance of `fs_code_handoff_log_pos`.
- **Audit M (option (a)):**
  - replace `JRunSound`'s 26-block union with the `ZComposed`/`fs_chain_sound_of_zpath` composition, lifted to the
    log-reading chain (blocks fixed at `j_root`'s absorption);
  - include block k*'s and J's later rungs in the zone. Held until (d) is done, as directed.
- **(c), (b), (a):** untouched.
- No `hFirst` or `hFirstJ` use is discharged.

## Gates

- Whole-tree build and axioms: `cargo zk lean` PASS. The build is guard run `2189f8b059a3` (4145 jobs). The axioms
  checks are `c39a2b247392` (42 modules, 2752 declarations, only the three allowed axioms), J4 `001b21110a0c` and J5
  `a158de9fadf2`.
- No `sorry`.
- Name scan: 17 new names, 0 duplicates by fully qualified name, 0 base-name hits. The control finds `firstRung`.
- `rfl` closes: `rekeyLabels_eq` (a list literal); no equality between different fold functions.
- Failed attempts: `w1` (byte-literal equalities, `ascii` stuck in `toByteArray`); scratch tests `at1`–`at4` of how to
  evaluate `ascii`.

## Coordinator review (Claude, co-coordinator, 2026-12-03)

- Read `B6bFirstW2.lean` in full. No `sorry`; the one `rfl` closes a list literal.
- Code check: all 23 label strings in `rekeyStrs` and `stdStrs` occur as byte literals in
  `ops/zkp-mvp/gpu-metal/wide/row_fold/native.rs` or under `wide/row_fold/native/`. The absorb is immediately followed
  by `challenge_indices` at `native.rs:589-590` and `native/tower/joint.rs:142-143`.
- Limit to keep in view: `gYlog_stable_chain` takes `hroot` (the root's absorb is an item of the chain prefix) as a
  premise. The code order above is checked by reading, not proved; the Lean discharge of `hroot` for the scheduled
  chain belongs with (d)'s `hstab` on `cRd`.
