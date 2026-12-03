# D98 Lean lane, milestone 5: Audit J's items (e) and (d) (2026-12-03)

Branch `claude/lean-first-rung-m5`, base `a630ab385` (perf/zk-batch-optimizations, after milestone 4's merge
`08b28a8df`). Rust read at that base (paths under `ops/zkp-mvp/gpu-metal/`); citations in the file headers. No Rust
changed. Sol's Target 1b (`bat_kernel.rs:96-106`) is not touched by these files.

## Files

- `formal/ZK60Formal/B6bFirstChain.lean`: item (e), the code's nested transcripts as one chain
- `formal/ZK60Formal/B6bFirstLog.lean`: item (d), the W2 message by log-reading extraction
- two import lines in `formal/ZK60Formal.lean`

## What is proved

**(e) One chain through every `new_tagged` hand-off** (Audit J finding 2).

A new transcript starts from a fixed query, not from its parent, so the one-transcript encoding sees several chains. But
every child absorbs its parent's state as 32 bytes of data under a fixed label. `nestEncB` reads such an absorb (a
REKEY label `R l`) as a link from the parent's state; every other query keeps its usual link, under its own key.
- `nestEncB`: a `ChainEnc` on `QB L` for any rekey predicate `R`. Each item carries its key, so no separation between
  `outer.key`, `K_open` and `K_joint` is assumed.
- `absorb_std`, `squeeze_std`, `rekey_absorb`, `absorbAll_chain`, `handoff_chain`: the executable transcript's states
  are the chain's digests, step by step, under `liftH G`.
- The code's hand-offs on the one chain:
  - `anchorTr_chain`, with `bindBlock_anchor`: `bindBlock`'s digest is `anchorTr`;
  - `context_chain`;
  - `firstT0_chain`;
  - `jointChildTr_chain`;
  - `absorbTerminal_chain`: the child's terminal state goes back into the parent.
- `toTN`, `contN`, `stepsN`, **`stepsN_ok`**: the nest's items read as whole code steps (`StepsOK`) for any widths
  `W`. So `fs_code_chain_sound_sched` and `fs_code_chain_sound_sched_log_pos` apply to the nest chain. A hand-off
  reads as an absorb under its label. Generic in `R`, `L` and `W` (D102).
- **Premises:** each hand-off label is a rekey label, and every other absorb on the path is not one with 32 bytes of
  data. `R` is the five labels `b6b-outer-state`, `b6b-tower-parent`, `b6b-native-rung-parent`,
  `joint-classifier-outer-anchor`, `b6b-checked-tower-terminal`. Checking that no other absorb of the run uses these
  labels is a check on the code's label list; it is not done here.

**(d) The adaptive W2 root** (Audit J finding 1).
- `RungRd.withY`, `gYlog`: the W2 message is `xW2 (cutAt absOf r P) r`, for the root `r` that round `k + 1`'s message
  names. `xW2` is any extractor from a log and a root.
- `rung_rbrWide_log`: the round-by-round bound holds for every log `P`.
- `gYlog_stable`, `rungSt_log_stable`: once the root's absorption is in the log, a longer log gives the same message
  and the same rung state, on the prover's part of the log (`cutAt_proverLog_stable`). In the code, `w2_root` is
  absorbed before the positions are squeezed. This is `hstab` at the digest level.
- `rungCSubLog`, `rungCSubLog_rbr`, `rungCSubLog_sk`: the code-chain sub-protocol with the log reading supplies the
  `hR` and `hsk` premises of `fs_code_chain_sound_sched_log_pos`.

## hFirst / hFirstJ

None is discharged. Every use needs all of the following, and each is still open:
- **(a)** `JAccW`'s transcript read at fixed offsets (L10-3).
- **(b)** `W2Good` equated with the model's claim, including `generatorWeights`, `addTerms` and `maskTargetAdd`.
- **(c)** `coef` against `claimTerms`, the table at all positions, and the tie to `xtE`.
- **(d), the rest:** `hstab` on the code chain (the root read from round `k + 1`'s absorbed bytes inside the scheduled
  reader), and the code's `xW2` (W2 columns under `tags .w2`, decoded).
- **(e), the rest:** the whole first-rung schedule on `nestEncB` (the bind, the child and the later rungs as `CSub`s,
  with the bind's claim released to the child (`rel`, `hframe`), `hwin` and `hhd`) applied to `fs_code_chain_sound_sched_log_pos`. That is also where (g)
  moves from the digest model to the code.

## Gates

- **Whole-tree build and axioms:** `cargo zk lean` PASS. The build is guard run `9a7f9595bda7` (4142 jobs). The axioms
  checks are `4b9a4904d7f6` (40 modules, 2709 declarations: only `propext`, `Classical.choice`, `Quot.sound`; both
  new modules are in the check), J4 `acf6f0732fe9` and J5 `39419c17bbc7`.
- No `sorry`, `admit` or `native_decide`.
- Name scan: 47 new names, 0 duplicates by fully qualified name and 0 hits by base name. `NIt`'s fields were renamed
  (`Fits`, `nkey`, `nbytes`) to clear base-name hits on `Good`, `key`, `msg` and `bytes`.
- `rfl` closes: Subtype eta (`⟨d.toList, _⟩ = d`), list identities (`[a] ++ l = a :: l`), definitional unfoldings of
  `absorbAll` and the code's transcript functions, and an equal skeleton. None is between different fold functions.
- Failed attempts: `c1` (a parse error), `c2` (Subtype eta) and `c4` (Subtype injection in `stepsN`), all fixed
  (`c3`, `c5`).
