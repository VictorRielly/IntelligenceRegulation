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
  goes to the inclusion, not to the hand-off. Fixture `lrung_fix_doomed`. Commit `96dee59d3`, gate j7l-g2 PASSED (4423
  jobs, NONVACUITY OK 228, AXIOMS OK 959 modules / 38,093 declarations, output SHA-256 `cb686f75e202...`). Name scan:
  35 names, each once (`G`, `sub`, `dr`, `head_sk`, `bat_sk` renamed `lG`, `lsub`, `ldr`, `lhead_sk`, `lbat_sk`:
  base-name clashes). Entry 06:46:24Z.
* L3 (`LaterStart.lean`, commit `20f157ed2`): `batchWt` (a batch's weights pushed to a claim table along `rowOf`,
  `colOf`; no hypothesis on the readings), **`batchWt_claim`** (the table's claim IS `batchClaim`),
  **`good_batchWt_iff`** (the binary later rung at `batchWt b` and target `b.target` is `Good` exactly when `b` is
  `BatchGood`), **`w2h_doomed`** (a W2 rung whose statement names a batch that is not `BatchGood` starts doomed). So
  `evLaterW2`'s `¬ BatchGood b2 (Vw2 log w2Root)` is W2h's doomed start once W2h's statement reader returns `b2` and
  `w2Root` and its table is `Vw2 log w2Root` (plan item 3). Fixture over Goldilocks with `k = 0`: both values of the
  start claim occur.

* Root import lines (commit `3b2516cf1`, import lines only): `JTowerSound.LaterBase`, `.LaterRung`, `.LaterStart`
  after `.InclJ` in `formal/ZK60Formal.lean`; gate j7l-g4 on it PASSED (4424 jobs, NONVACUITY OK 229, AXIOMS OK 960
  modules / 38,101 declarations; output SHA-256 `58a3b2a2e80e...`).

**Session 1 NEXT (for the next session of this lane):** merge the main line and `claude/lean-j7-tower` first; then
plan item 1 part (a), `eqW` read in `K` (design worked out, not yet code): define `eqStep idx L acc p := acc.mul (if
(idx >>> (L - p.2 - 1)) % 2 = 0 then Fp2.one.sub p.1 else p.1)`; `eqW point idx = point.zipIdx.foldl (eqStep idx
point.length) Fp2.one` by `unfold eqW` then a `foldl` congruence with `obtain ⟨x, i⟩ := p; rfl` (the `match` in
`eqW`'s lambda is a different matcher, so no `rw`); then by induction on the list, generalizing the `zipIdx` offset
`n` and the accumulator, `((l.zipIdx n).foldl (eqStep idx L) acc).toK U = acc.toK U * ∏ j ∈ range l.length, bitW
((l.getD j 0).toK U) (decide ((idx >>> (L - (n + j) - 1)) % 2 ≠ 0))` (`List.zipIdx_cons`, `Finset.prod_range_succ'`,
`List.getD_cons_succ`; `Fp2.toK_mul` needs `hU` only, `Fp2.toK_sub` needs the point canonical; state over `range`,
not `Fin l.length`, to avoid a dependent rewrite of `List.length_cons`); then `Fin.prod_univ_eq_prod_range` to
`binLaterRung.L`. Fixture: a field with `U² = 7` is needed (`AdjoinRoot (X² − C 7)` with the `Fact (Irreducible …)`
of `toK_injOn_adjoin`), or quantify the spec over `K`, `U` with that premise and instantiate it at `AdjoinRoot`.

## Plan (remaining, in order)

1. **Weights identity for J's rungs (J5's open item; discharges `hW` of `rung_hand`/`base_hand`).** With L3 the
   receiver's weights are `Wt' := batchWt U b' rowOf' colOf'` of the executable outgoing batch `b'` (so
   `Σ Wt'·X = batchClaim U b' (X ∘ (rowOf', colOf'))` by `batchWt_claim`), and the identity to prove is
   `batchClaim U b' (X ∘ …) = nextVal(ε, ρ, fl X, J, β)` for `binLaterRung` with `src`/`upart` the switch's read-outs
   (`switch.rs` pack: `[folded data (n), carried pads, U's words (maskWords), U's pads, fill]`, row-major cells) and
   `fl` the cell flattening, `b'.weights = laterWeights T.src (generatorWeights …) coeff point sc eps`, the draws
   `(sc, a_q, u_q)` the model's `β` in `batOrder`, `pos` the model's `J`. Parts, each with its canonicity side
   conditions (`Fp2.canon_add`/`canon_sub`/`canon_mul`, `Fp2.toK_add`/`toK_sub`/`toK_mul`): (a) `eqW point idx` read in
   `K` is `Π_j bitW (point[j]) (bit j of idx, top bit first)` = `binLaterRung.L` at the row's bits (a `foldl` over
   `zipIdx`, ~80 lines); (b) `foldRounds`' `shrink` of `padded` weights = `Σ_b L ρ b · W_b` (induction over rounds,
   ~150-250); (c) `generatorWeights`' `msgW/padW/uW/uPadW` dotted with the cells = `Σ_q a_q·enc(src y)(J q) + u_q·
   enc(upart y)(J q)` with `enc` the coefficient-form RS encoder at `evalPt` (`generatorAt_toK`'s form; ~150-250);
   (d) `maskTargetAdd point sc` = `sc·uEv ρ (upart y)` (`uPre` with `uw` reading U's words; ~60); (e) assembly through
   `laterWeights`'s `addPrefix` splits (~100). The same for BASE's `claimB` (`claimLin … (wK U b4.weights …)`).
   ESTIMATE 500-900 lines in all.
2. **The 6-window schedule** (if a q-parametric per-block bound is wanted before `RunFS`): Hand3's argument over a
   list (`fs_code_chain_sound_sched_log_pos_step` with `handCs` chained), or directly the closure lane's
   `run_chain_sound` windows when it lands (conform to its window interface).
3. **Starts doomed / ends doomed implies reject (the executable inclusion).** W2h's statement read by position on the
   chain (root, target; the incoming weights are the first rung's `b2.weights`, verifier-computed, so W2h's statement
   reader must recompute them from the first rung's reading or take them from `w2HandOf`'s decoded proof; trap (4):
   not from the oracle-indexed first rung); `replay_eq_some_iff`, `verifyBase_ok_iff_J2` read as the windows' final
   states; counters continue from the first rung's last `K_open` counter (tower lane's `h3ok_J`), widths via FitJ's
   `fits_stps`/`stpOK_left`/`stpOK_right`; Merkle extraction events for the opened columns.
