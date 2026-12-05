# D102 step 7, lane J7 later rungs (bridge B7 of the J7 tower record): record

Sub-lane of the J7 tower lane (Claude), opened 2026-12-05. Branch `claude/lean-j7-fourcut` (worktree shared with the
finished J7 opening lane). Owned files: new `formal/ZK60Formal/Lib/SegmentRun/JTowerSound/Later*.lean` and this record.
Gate labels `j7l-*`. Read first: the tower lane's `RECORD.md` here (B6, B7 notes, the `cRdStep` gap, option (E)).

## Goal

Bound J's `hLater` premise per block `k`: `prH evLaterW2 ≤ εlater k` (then `W2Good.hLater_of_w2` gives `hLater`), at
the endpoint's interface (`jcAt4H (bi k) fH Gr`, `fH := fun H src => firstBlock H tags G kOpen nttLog allowZero src
(BlockFirstWire.decode H tags G)`). Per Neon's rulings 06:01:00Z and 06:21:00Z the run's soundness uses ONE run-level
Fiat-Shamir theorem (the closure lane's `RunFS.lean`, a forest of chains); this lane supplies the later rungs' WINDOW
CORES first (RBR facts, "starts doomed", "ends doomed implies reject"), q symbolic.

## Design (coordination entry 2026-12-05T06:30:06Z)

`replay` continues on `b.tr`, so W2→W3, W3→W4 and BASE all run on the first rung's child transcript (key `K_open`),
contiguous after the first rung's BAT draws: one chain, six windows.

| window | rounds | window entry (its first message) | header items before it, ignored by both neighbours |
|---|---|---|---|
| W2h | `ε`, `k` fold rounds, positions | `b6b-later-fold-u-sum` absorb | `laterT0`'s first four absorbs |
| W2b | BAT | `b6b-later-bat-weights` label absorb | `laterT3` (scalar target, per column index + targets) |
| W3h, W3b | as W2 | as W2 | as W2 |
| BL | `λ` | `b6b-base-targets` absorb | geometry, data root, mask root |
| BP | positions | `b6b-base-masked-pads` absorb | the masked MESSAGE absorb, read by `tailSubE`'s `ext` |

Hand-offs: W2h→W2b and W3h→W3b `First3.tail_hand`; W2b→W3h `LRungP.rung_hand`; W3b→BL `LRungP.base_hand`; BL→BP
`tailE_hand`. W2h starts doomed when the W2 batch is not `BatchGood` (`evLaterW2`).

## Log

* L1 (`LaterBase.lean`, commit `926fc6172`, gate j7l-g1 PASSED: 4422 jobs, NONVACUITY OK 227, AXIOMS OK 958 modules /
  38,014 declarations, output SHA-256 `958a93bf3be7...`): BASE's window core `lbaseSt`, `lbase_rbrWide` (generic
  derivations with bias premises), `lbase_rbrWide_code`, `lbaseCSub(_rbr)`; the header-read-message split
  `tailStE`/`tailSubE`, `tailSubE_rbr`, `tailE_hand`, `splitE_alive`; fixtures over `GaloisField 2 2`. 43 names, each
  once. Entry 06:40:58Z.
* L2 (`LaterRung.lean`): `LRungP` (one later rung's reading), `lsub` (`rungCSub` at `binLaterRung`), `head`, `bat`,
  `err`, `sub_rbr`/`head_rbr`/`bat_rbr`, `lhead_sk`/`lbat_sk`; `rdDone`, `readAll`, `nextX` (the next statement: the
  rung's statement and its complete reading), `bat_alive_of_fin`; receivers `nextWt`/`nextDat` (next rung) and
  `baseH`/`baseDat` (BASE), guards `next_none_false`/`base_none_false`; **`rung_hand`**, **`base_hand`**. The only
  algebraic premise of the two hand-offs is the weights identity `hW` (the receiver's claim on a table = the rung's
  `nextVal` on its flattening `fl`); the receiver's target is the model's `nextTgt` by construction (extracted table at
  the positions), so the executable's target (opened values) meets it only outside the extraction-failure event: that
  goes to the inclusion, not to the hand-off. Fixture `lrung_fix_doomed`.

## Plan (remaining, in order)

1. **Weights identity for J's rungs (J5's open item).** For the installed W2→W3 and W3→W4 rungs: the executable
   outgoing weights `laterWeights T.src (generatorWeights …) coeff point sc eps`, read in `K`, are `Wt'` with
   `Σ Wt'·X = nextVal(ε, ρ, fl X, J, β)` for `binLaterRung` with `src`/`upart` the switch's read-outs and `fl` the
   row-major flattening of the next table. Parts: (a) `shrink`-fold of the padded weights = `Σ_b eq(ρ, b)·W_b`
   (`foldRounds`' coefficients vs `binLaterRung.L`); (b) `generatorWeights` = the RS encoder's evaluation functional
   at `evalPt` (`generatorAt_toK` is the BASE form); (c) `maskTargetAdd` = `uEv` (`uPre`) with `uw` reading U's words.
   Same for BASE's `claimB` (`wK` of the weights, `verifyBase_ok_iff_J2`). ESTIMATE 500-1000 lines.
2. **The 6-window schedule** (if a q-parametric per-block bound is wanted before `RunFS`): Hand3's argument over a
   list (`fs_code_chain_sound_sched_log_pos_step` with `handCs` chained), or directly the closure lane's
   `run_chain_sound` windows when it lands (conform to its window interface).
3. **Starts doomed / ends doomed implies reject (the executable inclusion).** W2h's statement read by position on the
   chain (root, target; the incoming weights are the first rung's `b2.weights`, verifier-computed, so W2h's statement
   reader must recompute them from the first rung's reading or take them from `w2HandOf`'s decoded proof; trap (4):
   not from the oracle-indexed first rung); `replay_eq_some_iff`, `verifyBase_ok_iff_J2` read as the windows' final
   states; counters continue from the first rung's last `K_open` counter (tower lane's `h3ok_J`), widths via FitJ's
   `fits_stps`/`stpOK_left`/`stpOK_right`; Merkle extraction events for the opened columns.
