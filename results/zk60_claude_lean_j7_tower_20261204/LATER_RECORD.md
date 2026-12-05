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

* Session 2: main line merged at `dc77247fd` (root import conflict only: both sides kept), `claude/lean-j7-tower`
  merged at `82adaab29` (clean).
* L4 (`LaterWeights.lean`, commit `33dc2394c`; Neon ruling 06:53:00Z: shared with the first rung's end, stated for
  ANY rung): the currency `dotK U l y = Σ_{n<|l|} l[n]·y n`; `eqP ρ k r` (top bit first), `eqP_lo`/`eqP_hi`,
  `prod_rowBits` (`binLaterRung.L` at `rowBits k r` is `eqP`), **`eqW_eqP`** (part (a)); `dotK_cons`/`_append`/
  `_replicate`/`_vadd`/**`_addPrefix`**/`_powSeq`/`_accW`; **`dotK_generatorWeights`** (part (c): `cells` canonical
  entries, claim `Σ_p a_p·encCo(msg part) + u_p·encCo(U part)`, `divK_eq` for `zⁿ − 1`); **`dotK_maskTargetAdd`**
  (part (d): `sc·uPre`); **`dotK_laterWeights`**, `laterWeights_canon` (part (e)); `advance_canon`,
  **`foldRounds_coeff`**, `shrink_toK`, **`foldl_shrink_toK`**, `coeff_padded_toK` (part (b)). Premises: canonical
  draws `a`, `u`, `sc` and incoming weights (the code does not canonicalise them itself), geometry (the coefficients
  and the mask fit). Fixtures `eqP_fix_row0/row1`, `dotK_fix`. 44 names, each once (`encK` renamed `encCo`: clash with
  `ExecOpening.encK`). Gate j7l-g5 (module built, before its root import) PASSED: 4441 jobs, NONVACUITY OK 246, AXIOMS
  OK 977 modules / 38,883 declarations, output SHA-256 `010ce422065e...`.
* L5 (`LaterNext.lean`): `encLin_coefForm` (the RS coefficient-form encoder at a point is `encCo`), `uPre_congr`,
  `eqP_congr`, `batchClaim_dotK` (a batch's claim is `dotK` on the row-major cells), `fin_batchWt`, **`nextVal_exec`**
  (commit `424dc8e67`):
  a later rung that accepted hands down weights whose claim on the next message's cells `y` IS the model's
  `nextVal ε ρ Y J β` of `binLaterRung` at the incoming batch's table (`batchWt U b (rowBits k) colOf`), given the
  reading's links (draws read in `K` = the model's, in `batOrder`; `Y` reads `y`; the encoder at the drawn positions is
  `encCo`), geometry and canonical inputs. Fixture `batchClaim_fix`, `uPre_congr` at `i = 0`. 7 names, each once.
  Root imports `.LaterWeights`, `.LaterNext` (commit `d9a0f60d7`, import lines only); gate j7l-g6 on both PASSED
  (4442 jobs, NONVACUITY OK 247, AXIOMS OK 978 modules / 38,892 declarations, output SHA-256 `540964bbfbd2...`).

**Session 2 NEXT.** (1) `hW` of `rung_hand`/`base_hand` at J's instance: pick the receiver's weights
`Wt'(x, r) := batchWt U b'(x, r) (rowBits k') colOf'` with `b'(x, r)` the executable's outgoing batch computed from the
statement's incoming batch and the reading's draws decoded as `Fp2` (the tower lane's `RdRounds`/reading
identification, 50a9f11c5, gives digest → draw agreement); then `hW` = `batchWt_claim` + `batchClaim_dotK` +
`nextVal_exec` with `fl X n := X (rowBits k' (n / W')) (colOf' (n % W'))`, `Y := fl X`, `src`/`upart`/`uw` the switch's
read-outs on cells (definitional), `hencS`/`hencU` by `encLin_coefForm` + `divK_eq`. BASE: the same with `claimB`
(`dotK` of `b4.weights` on the message, `toK_dot`). (2) Item 2, the executable inclusion, as planned. (3) Window cores:
the closure lane's `run_chain_sound` (RunFS.lean) is gated; the window-cores lane's 07:08:13Z finding (hdisj false for
interleaved windows, proposed twin `run_chain_sound_F` with `hF`) is pending Neon's ruling; conform the six later
windows once the window interface is fixed.

## Plan (remaining, in order)

1. **Weights identity for J's rungs (J5's open item; discharges `hW` of `rung_hand`/`base_hand`).** STATUS: parts
   (a)-(e) DONE as the generic `LaterWeights.lean` and the rung-level `nextVal_exec` (L4, L5); left: the instance (the
   reader's draws decoded as `Fp2`, Session 2 NEXT (1)). Original plan: With L3 the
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
