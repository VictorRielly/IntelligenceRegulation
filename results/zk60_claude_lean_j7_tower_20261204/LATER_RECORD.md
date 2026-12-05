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

* Session 3: main line merged at `708e447e8` (root import conflict only: both sides kept), `claude/lean-j7-tower`
  merged at `b35679e05` (RdExec, RdTgt) and `f239d2f88` (BatRd, RdAcc, TgtNext, and the main line through it), clean.
* L6 (`LaterHw.lean`, commit `4b5098f62`; root import `a672792e6`; gate j7l-g7 PASSED: 4449 jobs, NONVACUITY OK 254,
  AXIOMS OK 985 modules / 39,150 declarations, output SHA-256 `251fbcfc5418...`): plan item 1 DONE. The reader's
  draws as canonical words (`wEps`, `wPts`, `wSc`, `wPairs`: `HonestClassify.ofK` of `rungRdCode`'s values), `outW`
  (replay's last line on them), `outB`, `nrmB` (+ `nrmB_shape`, `batchWt_nrmB`: the W2 statement's batch),
  `outB_shape` (the W3 statement's batch meets `hin`), `addPrefix_length`, `laterWeights_length`, `gw_some`;
  **`dotK_outW`**, **`hW_out`** (hW of `rung_hand` for EVERY statement and reading), `rung_hand_out`; `claimOut`,
  **`hWB_out`** (hW of `base_hand`), `base_hand_out`. Premises: geometry, `hin`, the switch's read-outs on the next
  message's cells and the encoder in coefficient form at each position (`hsrc`, `huw`, `hencS`, `hencU`). 25 names,
  each once. Entry 07:24:07Z.
* L7 (`LaterExec.lean`, commit `334a22d30`; root import `de1e87e1a`): item 2, first part. `drawField_eq`,
  `pairsOfDs`, `foldl_drawStep_digs`, `draws_digs` (the BAT draws from its squeezes; the tower lane's
  `BatRd.draws_rd` landed in parallel and covers the same ground in its own form), `pairsOfDs_length/_getD`,
  `mapM_fst`, `laterCols_fst`, `ofK_toK`; **`wDraws_exec`** (at `hdRd m0 d ms ds w Dp ++ [(mb, dB)]` the reader's
  words are `challenge_fp2` of the digests, positions `idxOf` of `Dp`, for a rung with `p = gP` and the field reading
  `Equiv.ofBijective (fp2 U)`; via `eps_rd`, `rho_rd`, `beta_rd`, `pos_rd`); `exRd` (the reading of an executable
  rung's digests); **`replay_outW`** (an accepted `replay`'s `b'.weights = outW` of the incoming weights at `exRd`,
  any messages, transcripts pinned), **`batchWt_replay`**. 13 names, each once. Gate j7l-g8 on `de1e87e1a` PASSED
  (4459 jobs, NONVACUITY OK 264, AXIOMS OK 995 modules / 39,414 declarations; output SHA-256 `3b7e27b09ea1...`).

**Session 3 NEXT.** (2a) The later rung's chain reading: the analogue of `RdExec.rdH_exec`/`rdB_exec` for a later
rung (round 0 = the `b6b-later-fold-u-sum` absorb with `ε`'s squeeze, the fold rounds under `b6b-source-fold-round`
(shared with `advance`, so `rdOut_folds` applies), the next root under `b6b-later-bind-next-before-old-positions` with
the `idxCnt` squeezes, the BAT label `b6b-later-bat-weights` / `scalar,ordered-source-and-u` with `1 + 2·checks`
squeezes), so that the window's reading of the chain IS `exRd`; then `LRungP.readAll` of a header holding a later
rung's run is `exRd` (with `laterT0`'s first four absorbs and `laterT3`'s absorbs outside the windows). (2b) the W2
statement reader by POSITION (`nrmB` of `b2`, `w2Root`), the receivers' tables from the log at the named roots, the
target link (the tower lane's `TgtNext.tgt_next` under the column links `hF`/`hUu`, extraction facts from
`Vx.vxJ_folded_of_auth`): outside the extraction events, the executable's `dtarget` is the model's `nextTgt`.
(2c) BASE: `verifyBase_ok_iff_J2` read as BL/BP's final state with `claimOut`. (3) windows on J's steps `pr.W`
(window-cores lane FINDING 2; Neon's ruling pending) and `WinRun.run_chain_sound_F` (Neon 07:11:30Z: option (A)
approved). J's `LRungP` instances (W2, W3: `p = gP`, `eF = Equiv.ofBijective (fp2 U)`, RS coefficient-form encoder,
the switch read-outs) do not exist yet; `hsrc`/`huw`/`hencS`/`hencU` are discharged there.

* Session 4: main line merged at `0c3bfc4db` (RepOC, clean), `claude/lean-j7-tower` at `b10c4038d` (FirstW, clean),
  `claude/lean-j7-stages` at `ae8d20a15` (WinF, WinAg, WinFz; root import conflict only, both sides kept).
* L8 (`LaterRd.lean`, commit `484278243`; root import `040b2b74d`; gate j7l-g9 PASSED: 4465 jobs, NONVACUITY OK 270,
  AXIOMS OK 1001 modules / 39,554 declarations, output SHA-256 `98fa9337ec4b...`): plan item 2a DONE. The rung's steps
  `lPre` (laterT0's four absorbs), `rsL` (head rounds), `lt3Stps` (laterT3's absorbs), `rsLB` (BAT round), `lStps`;
  `laterT0_ops`, `lt3_ops`, `ops_rsL`, `fRs_stps`, **`tH_eq`** (lPre then rsL ends at the positions' transcript),
  **`ldraws_tr`**; `rdL_exec`, `rdLB_exec`, **`exRd_exec`**; `foldl_tRem_keyE`, **`tRem_keyed`**;
  **`readAll_exec`**: `LRungP.readAll (pre ++ keyed trace of lStps ++ Z) = some (exRd … (fpB [maskSum]) nextRoot
  scalar-msg)`, by POSITION (windows `a = |pre| + 4`, `a₃ = a + |ops rsL| + |lt3Stps|`). Premises: the reader's
  numbers/labels are the executable's keyed ones, `hok` (widths), `hpre` (prefix whole steps), the accepting `ε`,
  fold rounds, positions. 22 names, each once.
* L9 (`LaterTgt.lean`, commit `26c336bc0`; root import `51d031856`; gate j7l-g10 PASSED: 4466 jobs, NONVACUITY OK 271,
  AXIOMS OK 1002 modules / 39,558 declarations, output SHA-256 `3ebd54225955...`): item 2b's TARGET LINK.
  `gens_len`; **`nextT_exec`**: at the reading `exRd`, for a rung with J's decoders (`gMJ`, `gRJ`, `dec = id`),
  `L.nextT gY Wt dat x r = tg.toK U` (`tg` the accepting `draws`' target) when `(dat x).T = b.target.toK U` and the
  column links `hF` (model's folded source at position `q` = opened `fold_q`) and `hUu` (U row = opened `U_q`) hold:
  the extraction facts, outside the extraction-failure events. 2 names, each once.

**Session 4 NEXT.** (2b, statement reader) W2h's statement. DESIGN POINT (reported to Neon): `b2.weights =
RdAcc.firstW src w ts sc eps point`; every input but the claim terms `ts` is a digest function readable by position,
`ts` come from the first rung's statement (`claimBatch` groups). Recommended: W2h's `xOf` is the FIRST rung's
`nextX`-analogue (statement + complete reading, the tower lane's JFirst instance), W2h's weights `nrmB` of
`firstW` at that reading (= `b2.weights` by `firstBatchW_eq` and the digests' identification), root and target read by
position (lPre's root absorb at `a - 2`, the target absorb at `a - 1`); the first rung's target link is the tower
lane's `tgt_next`. Then `w2h_doomed` turns `evLaterW2`'s `¬ BatchGood` into W2h's doomed start. (2c) BASE's final
state from `verifyBase_ok_iff_J2` with `claimOut` (read `LaterBase.lbaseSt` at its complete reading; the BASE
reading's `λ` and positions off `baseT0`/`baseT1` by position, as in L8). Then `LRungP` instances (W2, W3), the
inclusion (W2h doomed at start via `w2h_doomed`; BP alive at end via 2c; hand-offs `tail_hand`, `rung_hand_out`,
`base_hand_out`, `tailE_hand` contrapositive: an end doomed makes the next start doomed), item 3 (six windows as ONE
`WinCs` schedule `[W2h, W2b, W3h, W3b, BL, BP]` on `pr.W` via `WinAg` agreement; `csW_end` is the cover).

* Session 5: Neon 07:51:00Z ruling: option (A) for W2h's statement reader APPROVED (W2h's `xOf` the first rung's
  `nextX`-analogue on the tower lane's JFirst instance; build 2c / `LRungP` instances meanwhile). Main line merged at
  `b2928da05`, `claude/lean-j7-closure` (AsmInst) at `d722becb6`, `claude/lean-j7-tower` at `039915501`,
  `claude/lean-j7-stages` at `75b3cb0d3` (root import conflicts only, both sides kept).
* L10 (`LaterBaseX.lean`, commit `b759b679e`; root import `5873846be`; gate j7l-g11 PASSED: 4472 jobs, NONVACUITY OK
  277, AXIOMS OK 1008 modules / 39,678 declarations, output SHA-256 `cfaac4956125...`): item 2c DONE at the reading
  level. J's BASE decoders `gMtB` (word 1 of round 0's message `[T, Mt]`), `gRB` (word `i` of round 1's extended
  message, masked message then pads), `gMtB_fpB`, `gRB_fpB`; `bRd` (BASE's reading of the executable's run off
  `baseT0`/`baseT1`), `bRdC` (`lbaseRdCode` with J's decoders), `lamB_bRd`, `posB_bRd`, `bpos_len`; **`lbase_exec`**:
  `verifyBase … = some t` gives `lbaseSt (bRdC …) HB dat x (dRd id (bRd …))` (claim check and every column check),
  premises `hH` (BASE's rung is `baseRungOf` at width `n`, pads `Q`, weights `wK U b.weights n`), `hT`, the column
  links `hD`/`hM` (extraction facts). 10 names, each once.
* L11 (`LaterJ.lean`, commit `739af684d`; root import `25757052c`; gate j7l-g12 PASSED: 4473 jobs, NONVACUITY OK 278,
  AXIOMS OK 1009 modules / 39,700 declarations, output SHA-256 `f6d6a65e3f10...`): item 2 DONE. **`ljRung`**, J's
  later rung on source shape `s` (BUILT): `μ = Fin (width + pads)`, next message by cell number (`ν = ℕ`), `enc =
  encLin (ptsK codeLog) (coefForm hn)`, `src = ljSrc`, `upart = ljUp` (U words, zeros to `width`, U pads), `uw = ljUw`,
  J's decoders, the code's derivations, keyed labels `ljLab`; chain data parameters. `ljRung_src`/`_uw`/`_encS`/
  `_encU` (hsrc/huw/hencS/hencU for EVERY message; premises `maskWords ≤ width`, `width < 2^64`), `ljRung_rd` (the
  readers' premises by construction), **`ljRung_hW`**, **`ljRung_hWB`** (`hW_out`/`hWB_out` with no switch or
  encoder premise left). Witness at J's `laterV2.w2`/`w3` shapes (by `decide`). 18 names, each once.
* L12 (`LaterWin.lean`, commit `704e45be6`; root import `1e1faeac4`; gate j7l-g13 PASSED: 4474 jobs, NONVACUITY OK
  279, AXIOMS OK 1010 modules / 39,732 declarations, output SHA-256 `0e7141914f3d...`): item 3 generic. A plain
  six-member schedule cannot escape when a doomed head dies at the end (everSt needs all alive), so the window is a
  HAND-OFF list (`Hand3.handCs3` for any length): `relOf`, `handL`, `handL_sk`, `handL_mem`, `ANd`, `ANd_tail`,
  **`handL_frame`**, `HandOK`, **`allSt_handL`**, **`handL_end`** (first member doomed at entry + HandOK: everSt at the
  end), **`lrW_round`** (`csW_round` at `handL`), `lrW_stab`, `lrW_start`, `lrW_end`; fixture at `WinCs.c1`
  (`lw_round`, `lw_mem`, `lw_end`, charge < 1) and failure fixture `lw_fail`. 20 names, each once.
* L13 (`LaterSix.lean`, commit `1610ede63`; root import `6b0bb8417`; gate j7l-g14 PASSED: 4475 jobs, NONVACUITY OK 280,
  output SHA-256 `459df43dde0d...`): item 3's later-rung schedule.
  `sixCs` (`[L.head, L.bat, L'.head, L'.bat, headSub cB 1, tailSubE L.W cB 1 aP ..]`, W3 at `nextWt`/`nextDat`),
  `six_and`, **`six_handOK`** (HandOK from `tail_hand`, `rung_hand`, `tail_hand`, `base_hand`, `tailE_hand`; data
  equation `hcB` for BASE's `lbaseCSub`; one width rule `hWW : L'.W = L.W`; entries before the chain's end; BP alive
  at the end), **`six_end`** (W2h doomed at entry: the later rungs' window escapes at the end), **`six_rbr`** (every
  member RbrWide: `head_rbr`, `bat_rbr`, `headSub_rbr`/`tailSubE_rbr` of BASE's). 5 names, each once.
* NOTE (forest rule): the later rungs' multi-squeeze rounds (positions `idxCnt`, BAT `1 + 2·checks`, BASE positions)
  are non-unit runs at counters past the first rung's, so their windows read under the tower lane's `wJ` EXTENDED by
  the later runs on the `K_open` transcript (Neon 08:01:00Z / 08:05:30Z: one forest encoding per block root,
  `nestEncB` / `stepsK` with `toTK`), not `pr.W`; `LRungP.W` takes that rule.

**Session 5 NEXT (in order).** (a) J's six-schedule corollary at `ljRung`: `six_handOK` with `hW` := `ljRung_hW`
(W2 → W3, `fl X := cellY nxt colOf' X`, `colOf' := ljCol`), `hWB` := `ljRung_hWB` (W3 → BASE), `hgY`/`hgYB` the W
message decoders (`gY m = fl (decodeRows ..)`: a reading premise of the instance, to be built from the log at the
reading's next root), `hRB` := `lbaseCSub_rbr`. (b) BASE's chain-level reading: BASE's steps (`bPre`: three absorbs;
round 0 targets + 1 squeeze; the masked-message absorb as the tail's interstitial; round 1 pads + `idxCnt` squeezes),
`ext hdr r :=` the last header absorb's bytes `++ r`, and BP alive at the end by `splitE_alive` + `lbase_exec` (the L8
pattern). (c) The extended width rule for the later runs (with the tower lane: `nsJ ++ [1] ++ replicate k₂ 1 ++ [m2,
wB₂] ++ …`), `StpOK` of each rung's `lStps` under it (`readAll_exec`'s `hok`). (d) W2h's reader (option (A)) once the
tower lane's JFirst instance lands; then the inclusion `evLaterW2 ⊆ (W2h doomed at start) ∪ (extraction events)`
and the cover `hacc` (InstAcc ∧ ¬ jwGood (later) ⇒ the window's event, via `six_end`).

* Session 6: main line merged at `3a05a473c` (clean), `claude/lean-j7-tower` at `72a578c69` (clean),
  `claude/lean-j7-stages` at `62cfe7ce5` (root import conflict only, both sides kept).
* L14 (`LaterSixJ.lean`, commit `a33a78891`; root import `c25260875`; gate j7l-g15 PASSED: 4484 jobs, NONVACUITY OK
  289, AXIOMS OK 1020 modules / 39,994 declarations, output SHA-256 `f43deb7f9f42...`): item (a) DONE. The schedule
  at J's instance with every hand-off premise discharged. `hgY`/`hgYB` hold by `rfl`: the reading's W-message decoder
  is a free parameter of `rungRdCode` and every round bound holds for every decoder, so J's decoders are DEFINED as
  the decoded next table's cells (`ljGY2`, `ljGY3`). `claimLin_dotK`, `lG_wt`, `zB`, `batchWt_zB`, `ljW2`, `ljW3`,
  `ljEncB`, `ljGY2`, `ljGY3`, `ljWt2`, `ljWt3`, `ljBIn3` (W3's incoming batch: W2's `outB`, the zero batch without a
  statement), `ljBIn3_wt`, `ljBIn3_shape`, `ljClaimB` (BASE's `claimLin` at W3's outgoing weights = `baseRungOf`'s
  claim), `ljCB`, `ljSixCs`, **`ljSix_handOK`**, **`ljSix_end`**. Left: shapes, `hin`, window order, entries, BP alive.
  Witness: J's installed shapes meet the shape premises; failure fixture W2 -> BASE cell bound. 19 names, each once.
* L15 (`LaterBaseRd.lean`, commit `3719a0168`; root import `80f74f016`; gate j7l-g16 PASSED: 4485 jobs, NONVACUITY
  OK 290, AXIOMS OK 1021 modules / 40,011 declarations, output SHA-256 `836997e6d396...`): item (b) DONE. BASE's steps
  `bPre`, `rsB0`, `bMsg`, `rsB1`, `bStps`; `extB` (header-read message: the last absorb's bytes ++ r), `extB_snoc`,
  `stpsSq_bPre`, `baseT0_ops`, `bHd`; **`bp_alive_exec`**: on `pre ++ keyed trace of bStps ++ Z`, BASE's window at
  `pre.length + 3`, BP's at `pre.length + 6`, an accepting `verifyBase` makes BP alive (splitE_alive + lbase_exec).
  Premises `hpre`, `hok`, labels, and lbase_exec's `hH`, `hT`, `hD`, `hM` at `xOfB (bHd ..)`. 11 names, each once.
* L16 (`LaterWidths.lean`, commit `5f091cb1b`; root import `25649dde5`; gate j7l-g17 PASSED: 4486 jobs, NONVACUITY OK 291, AXIOMS OK 1022 modules / 40,039 declarations, output SHA-256 `edf7993765a8...`): item (c) DONE.
  **`wJL pr wT g kr m2 wB lat`** (`nsJ ++ lat` from `M`'s counter), `nsLat` (W2's, W3's, BASE's runs), `oL`
  (`oJ + kr + 1 + m2 + wB`, where `nsJ` ends; `cM_sum`), **`wJL_agree`** (`wJL = wJ` below `oL`), `wJL_pos`, `wJL_le`
  (stepsK's bounds), `wJL_lat`, `wJL_at`; **`stpOK_W2`**, **`stpOK_W3`**, **`stpOK_B`** (the later steps parse under
  `wJL` at `K_open`'s offset `oJ` from counters `c0 = kr + 1 + m2 + wB`, `c0 + d3`, `c0 + dB`: readAll_exec's and
  bp_alive_exec's `hok`); generic `wRuns_below`, `wRuns_app_lt`, `wRuns_shift`, `wRuns_rung`, `stpOK_rungAt`,
  `stpOK_runs`, `abOnly_cons`, `abOnly_lPre`, `lStps_rung`, `stpOK_baseAt`, `nsLat_w3`. 23 names, each once.

**Session 6 NEXT (in order).** (d) is blocked on the tower lane's JFirst INSTANCE (only the generic `FirstFS.JFirst`
structure is on `claude/lean-j7-tower` as of `345c9b3a0`). Once it lands: (1) W2h's statement reader (option (A)):
`xOf` := the first rung's `nextX`-analogue on the JFirst instance, `bIn x := nrmB s2 (firstW ..)` (meets `hin` by
`nrmB_shape`); root and target read by position. (2) The inclusion: on acceptance, W2's/W3's readings are `exRd`
(`readAll_exec` with `hok` from `stpOK_W2`/`stpOK_W3` at the rule `wJL .. (nsLat ..)`), the BASE incoming batch is
W3's `outB` (`replay_outW`, `batchWt_replay`), so `ljCB`'s `hH` is definitional and `bp_alive_exec` (with `hok` from
`stpOK_B`) gives `ljSix_handOK`'s `hBP` outside the extraction events (`hT` via `nextT_exec`, `hD`/`hM` the column
links); `evLaterW2` (`¬ BatchGood b2`) is W2h doomed at entry (`w2h_doomed`), so `ljSix_end` gives the window's
escape. (3) The cover `hacc` in RelInst's shape and the per-root cap for `WinF.hF_of_kinds`. The forest rule for the
whole block is `wJL pr wT g kr m2 wB (nsLat k2 m22 wB2 k3 m23 wB3 m2B)` (agrees with `wJ` below `oL`).

* Session 7: main line merged at `d949ec738`, `claude/lean-j7-tower` at `54594bcda` (FirstJ), `claude/lean-j7-stages`
  at `84b008918`, `claude/lean-j7-closure` at `9f5d3a277` (all clean).
* L17 (`LaterW2X.lean`, commit `bb7874663`; root import `3e7aa3974`; gate j7l-g18 PASSED: 4502 jobs, NONVACUITY OK
  307, AXIOMS OK 1038 modules / 40,439 declarations, output SHA-256 `1bc338891c19...`): items 1 and 2. **W2's
  statement reader, option (A)**: `fL J a₃F labB` (any `JFirst`, e.g. `jfJ`/`jfJL`, as a later-shaped reading record:
  `fL_RH = J.R₂h`, `fL_RB = J.R₃ labB`, `fL_nextX`), `SxW`, **`w2X`** (the first rung's `nextX`, root at `a − 2`,
  target at `a − 1`, by `Block.absAt`), `tgW`, `w2Wts` (`firstW` at the reading's words; claim terms by the reader
  parameter `tsOf`), `w2B`, `w2BIn` (`nrmB`; `w2_hin`), `w2Dat` (`w2Dat_T`), `batchGood_congr`, `batchGood_nrmB`,
  **`w2x_doomed`**, `w2x_doomed_of`. **Item 2 check: PASSES** (`rd_draws_gY`, `outW_gY`, `outB_gY`, `nextT_gY`: no
  executable link reads the W-message decoders; the installed verifier never decodes a W message). 22 names, each once.
* L18 (`LaterW2E.lean`, commit `055aa7844`; root import `2ae2d0c67`; gate j7l-g19 PASSED: 4503 jobs, NONVACUITY OK 308, AXIOMS OK 1039 modules / 40,453
  declarations, output SHA-256 `d41476ea744a...`): item 3, first half.
  `toK_fromBytes_toBytes` (no canonicity), `batchGood_congrK`, `absAt_lPre` (root and target by position on the keyed
  `lPre` trace), `oldCols_fst`, **`w2Wts_exec`** (the reader's weights at the first rung's executable digests ARE
  `firstW s w ts sc ε point`, i.e. `b2.weights` by `firstBatchW_eq`), **`w2x_doomed_exec`** (`evLaterW2`'s
  `¬ BatchGood b2 (Vw2 log w2Root)` at `Vr (some w2Root.toList)` makes W2's head start doomed at `|pre| + 4`).
  Premises (reading links): `hrd` (the first rung's complete reading before W2's window is the executable's digests:
  tower's `ReadJ.readH`/`readB`, `RdExec.rdH_exec`/`rdB_exec`), `hcx`, `hts`; instance facts `hp`, `heF`, `hm2`
  (`rfl` at `jfJ`). 7 names, each once (`absAt_take` reused from `Link`).

**Session 7 NEXT (in order).** (1) The inclusion's second half and assembly, `ljSix_end` at `xOf := w2X ..`,
`bIn := w2BIn ..`, `dat := w2Dat ..`: `hdoom` from `w2x_doomed_exec`; `hBP` from `bp_alive_exec` on BASE's
decomposition of the same chain (`aB = |preB| + 3`, `aP = |preB| + 6`, `ext := extB`), its `hH` from W3's `outB`
weights = the executable BASE incoming batch's (`replay_outW` at W3 at `exRd` = W3's `readAll` by `readAll_exec`,
and W3's incoming `ljBIn3` = W2's replay output: needs `nrmB (w2B ..)`'s weights = `b2.weights`, i.e. `firstW`'s
output CANONICAL and of length `rows·width`, or `outW` read through `toK` only: check `padded`/`shrink` read weights
only in `K` before building), `hT` from W3's `nextT_exec` (column links), `hD`/`hM` the column links (extraction
facts, the side events `Xw`); entries/whole-step facts from `stpOK_W2`/`stpOK_W3`/`stpOK_B` under `wJL`. (2) The
first rung's `hrd`: `fL J ..`'s `readAll` of the keyed first-rung trace = the executable's digests (the analogue of
`readAll_exec` with the tower lane's `rdH_exec`/`rdB_exec`). (3) `tsOf` at J: `claimBatch G.k G.a.width az
[(0, src.a), (G.a.rows, src.h)] ws` of the statement's claims and the bind draws (or keep it a reader with the link
`hts` discharged from `firstBlockReplay_eq_some_iff`). (4) The plug-in on the forest (`WinBF.IsBWin`'s shape, root
`K_open`'s nest, rule `wJL`) and the COVER `hacc` in `RelInstR`'s shape: `¬ jwGood (k, .later)` is `evLater`, into
`evLaterW2` by `evLater_sub_w2` (needs `bi.W2Good = W2GoodB ..` at the installed instance), then the inclusion, with
side events `Xw` the Merkle extraction failures of the opened columns (W2, W3, BASE); the per-root cap for
`WinF.hF_of_kinds` (six windows, errors `errR`-shaped per rung and BASE's).


* Session 8: main line merged at `2da0d796f`, `claude/lean-j7-closure` at `a3a99a1bc`, `claude/lean-j7-tower` at
  `a0f6a4b79` (all clean).
* L19 (`LaterIncl.lean`, commit `8bf336b02`; root import `3702fe49a`; gate j7l-g20 PASSED: 4509 jobs, NONVACUITY OK
  314, AXIOMS OK 1045 modules / 40,514 declarations, 0 warnings in LaterIncl, output SHA-256 `3500ed348d71...`): item 1.
  **Canonicity check: `firstW`'s output IS canonical and of length `rows·width`** (generator weights canonical of that
  length by `dotK_generatorWeights`, the BAT pairs `challenge_fp2`s: `pairsOfDs_canon`; `firstW_canon`,
  `firstW_length` under the geometry `hm : width + pads + (1 + 2·|point|) ≤ rows·width`), so the normalised W2 batch
  is the executable's AS A LIST (`nrmB_wts`, `firstW_shp`, **`w2BIn_exec`**); no `toK`-only reading needed.
  **`lj_replay`** (a later rung `ljRung` on `T.src` at an accepting `replay`: its `nextX` is `exRd` and the outgoing
  weights are `outW` of the incoming at that reading; the fold rounds/positions/columns matched by determinism),
  **`ljBP_exec`** (BP alive at the end at `ljCB`, BASE's rung = `baseRungOf` at the executable weights given W3's
  reading `hx` and weights `hw`), **`ljSix_exec`** (the inclusion's second half ASSEMBLED: on `pre ++ K2 ++ K3 ++ KB
  ++ _` of W2's, W3's accepting `replay` and BASE's accepting `verifyBase`, `¬ BatchGood b2 (Vr (some w2Root))` makes
  the later rungs' window escape at the end; `hw` DISCHARGED). Premises left: `hrd`, `hcx`, `hts`; `hok2`, `hok3`,
  `hokB`; the window positions/order/entries (`ha*`, `hb*`, `h0`-`h4`, `en*`, `u*`); BASE's `hT`, `hD`, `hM` at W3's
  reading (`hx3`, `hr3` name it). 7 names, each once.

**Session 8 NEXT (in order).** (1) `hrd` for the first rung: `(fL J a₃F labF).readAll (τ.take (|pre| + 4))` from
`ReadJ.readH` (head rounds from `J.a₂ = n1 + 1` on segment 2's keyed trace; `readAll`'s `(hdr.take a₃F).drop a₂`
is `E ++ Z'` so `readH`'s `Z` absorbs the segment-3 absorbs) and `ReadJ.readB` (BAT from `a₃F = n2 + wB`), values by
`RdExec.rdH_exec`/`rdB_exec` (label `"b6b-w2-bat-weights"`, so `labF = keyBytes kk ++ "b6b-w2-bat-weights"`,
`BatAliveJ.jfBatLab`), the windows' `tRem` from the tower lane's `chain_acc`/FitJ. (2) `hcx` at `jfJ`'s statement
reader, `hts` (`tsOf` = `claimBatch` terms of the statement's claims). (3) Discharge inside `ljSix_exec` the positional
premises from the layout (`tRem_keyed`, `Block.opTrace_length`, `len_ops_ab`), `hok*` from `LaterWidths.stpOK_W2`/
`stpOK_W3`/`stpOK_B` under `wJL`, `hT` from `LaterTgt.nextT_exec`. (4) The COVER: `evLaterW2` gives `w2HandOf ..
= some (b2, w2Root, tail)` and `laterChain .. = some terminal`; `laterChain` IS `replay ⟨w2, w3⟩ w2Root b2 second`,
`replay ⟨w3, w4⟩ second.nextRoot b3 third`, `verifyBase w4 third.nextRoot b4 base` (so `hs2`, `hx2`, `hs3`, `hx3'` are
`rfl` at `s2 := G.w2`, `s3 := G.w3`, `sB := G.w4`); `b2.weights = firstW ..` from `firstBatchW_eq` inside
`(J.first sc).replay`; then `ljSix_exec`, side events `Xw` the failures of `hD`/`hM` (Merkle extraction of BASE's
opened columns) and of W2's/W3's column links. (5) The forest plug-in (`WinBF.IsBWin`, rule `wJL`) and the per-root
cap for `WinF.hF_of_kinds`.

* Session 9: main line merged at `0a30430de`, `claude/lean-j7-tower` at `a101b8407`, `claude/lean-j7-stages` at
  `ad2a0d43b`, `claude/lean-j7-closure` at `69e25cfbd` (all clean).
* L20 (`LaterHrd.lean`, commit `1d90d32b0`; root import `2b2e2381a`; gate j7l-g21 PASSED: 4516 jobs, NONVACUITY OK
  321, AXIOMS OK 1052 modules / 40,642 declarations, 0 warnings in LaterHrd, output SHA-256 `50fd0723d138...`): item
  (1) of Session 8 NEXT and `hts` of item (2). `cRd_frz` (a reader that has read its rounds is frozen on anything
  appended); **`fL_readAll_J`** (`hrd`: on `batAlive_J`'s cut `hd ++ es ++ ins ++ bat` then ANY `Z`, with exactly
  `batAlive_J`'s chain premises, `fL (jfJ ..) |hd ++ es ++ ins| (jfBatLab kk)` reads `hdRd .. ++ [BAT]`, the form of
  `ljSix_exec`'s `hrd`; holds at `jfI` since `jfI` is `jfJ` at particular `datB`/`uB`/`gYP`); `wsOf`, **`tsOfJ`**
  (J's claim-terms reader), `claimBatch_ws`, **`tsOfJ_eq`** (`hts` at `batFin_J`'s `hsrc`, `hcb`, `hθ`, `hnw`, `hx`).
  `hcx` is `batFin_J`'s own `hcx` (shared with the tower lane, which discharges it from `bindDraws`). 7 names, each
  once (`nvR` renamed `hrdNvR`). Entry 09:32:04Z.
* L21 (`LaterPos.lean`, commit `0b7f75e83`; root import `7135ebb4c`; gate j7l-g22 PASSED: 4517 jobs, NONVACUITY OK 322,
  AXIOMS OK 1053 modules / 40,653 declarations, 0 warnings in LaterPos, output SHA-256 `0abe6d68512c...`): item (3)'s positional
  half. `tRem_pfx`, the step layout (`lStps_pre`, `lStps_split`, `lHd_len`, `lStps_len`: `4 + |ops rsL| + |laterT3| +
  |ops BAT|`; `bStps_pre`, `bStps_split`, `bStps_len`: `7 + m2`), **`ljSix_pos`** (`ljSix_exec` with the window order
  `h0`-`h4`, the entries `en1`-`en5` and the whole-step facts `u0`-`u5` DISCHARGED from `hpre`, `hok2`, `hok3`,
  `hokB`; the window positions stay named equations `ha2`, `hb2`, `ha3`, `hb3`, `haB`, `haP`). 9 names, each once.

**Session 9 NEXT (in order).** (1) `hT` of `ljSix_pos` from `LaterTgt.nextT_exec` TWICE: W2's (its `dat` is `w2Dat`,
whose `T` is the target read at `a − 1` = `b2.target` by `LaterW2E.absAt_lPre`; `nextT_exec`'s `hd`, `hf`, `hpos`,
`hpl`, `hg`, `hdr`, `hmc`, `hr` from `replay_eq_some_iff` at `hR2`, so W3's `dat x3` has `T = b3.target.toK U` by the
outgoing batch's target being `draws`' `tg`), then W3's at `r3` (`= bB.target.toK U`); this replaces `hT` by the four
column-link families `hF2`, `hUu2`, `hF3`, `hUu3` (extraction facts, side events). Check first what `LRungP.nextDat`'s
`T` field is at `x3` (`LaterRung.lean`) and the exact outputs of `replay_eq_some_iff`. (2) `hok2`/`hok3`/`hokB` at the
forest rule `wJL .. (nsLat ..)` from `LaterWidths.stpOK_W2`/`W3`/`B`: needs the counters `b2.tr.counter = c0` etc. on
the chain (W2 starts on the first rung's child transcript after the BAT draws: the tower lane's counter facts,
`h3ok_J`). (3) The COVER: needs the tower lane's instantiation of `batAlive_J`'s chain premises on the event's chain
(their Session 24 NEXT item 1); then `evLaterW2` gives `w2HandOf .. = some (b2, w2Root, tail)` and `laterChain ..`,
which unfolds to `replay ⟨w2, w3⟩ w2Root b2`, `replay ⟨w3, w4⟩`, `verifyBase w4`, so `ljSix_pos` applies with
`hrd := LaterHrd.fL_readAll_J`, `hts := LaterHrd.tsOfJ_eq`, side events `Xw` the failures of `hD`/`hM` and the column
links. (4) The forest plug-in (`WinBF.IsBWin`, rule `wJL`) and the per-root cap for `WinF.hF_of_kinds`.

* Session 10: main line merged at `3aba3aadc` (origin `8edba9e29`), `claude/lean-j7-tower` at `94301ada7` and again at
  `b2a8431b9` (its `BindRdJ`/`HalJ`/`BatChainX`), `claude/lean-j7-stages` (incl. closure) at `cfb497249` (all clean).
  CHECK (tower relay, slot-phase form finding): `LaterHrd.fL_readAll_J` takes only chain premises (`hd`, `es`, `ins`,
  `bat`, `hE`, `hokS`, `hF3`, `hok3`, ...), no slot-phase premise, and `tsOfJ_eq` is generic in `P`/`acc`; both line up
  with the tower lane's `*_JA` / `batChain_JX` forms unchanged.
* L22 (`LaterTgtJ.lean`, commit `90344c919`; root import `e7ab4c677`; gate j7l-g23 PASSED: 4524 jobs, NONVACUITY OK 329,
  AXIOMS OK 1060 modules / 40,796 declarations, 0 warnings, output SHA-256 `034a6b9770eb...`): item (1). `tgt_rep` (an
  accepting replay at the NAMED fold/positions/columns: rounds' count, U sum canonical, eps draw, one column per
  position, BAT draws with target `b'.target`), `w2T_pos` (W2's statement target is `b2.target` by position),
  **`ljT_exec`** (= `ljSix_pos`'s `hT`, `nextT_exec` at W2 then W3) from the column links `hF2`, `hUu2`, `hF3`, `hUu3`
  (extraction facts; side events `Xw`). Entry 09:45:44Z.
* L23 (`LaterPlug.lean`, commit `c346a6cd1`; root import `9c0aea79e`) and L24 (`LaterCtr.lean`, commit `57bc45754`;
  root import `dbaa5afd9`), gate j7l-g24 (see the coordination entry): item (2) ruling-independent part:
  **`lrP_round`** (hand-off schedule round bound for a LOG-DEPENDENT schedule), `handL_win`, **`IsLWin`** (IsBWin's
  data equations with schedule `handL (cs P)` and heads a parameter `hd`), `lPlug_round`/`_e`/`_stab`/`_cov`/`_start`;
  at J **`ljCapL`** (max of W2's and W3's `rungErr` and BASE's `lbaseErr` at J's biases), **`ljSix_eps`** (every
  member at every log reader `<= ljCapL`), `ljSix_sk` (skeleton independent of the log readers), `ljSix_and`,
  `ljSix_win`; item (3): `stpsSq_rdStps`, `fRs_sq`, `stpsSq_lStps`, **`rep_tr`** (accepting replay's outgoing
  transcript = run of `lStps`), `rep_ctr`, **`ljHok`** (`hok2`, `hok3`, `hokB` at `wJL .. (nsLat ..)` from W2's starting
  counter `hc2 : b2.tr.counter = ofNat (kr + 1 + m2 + wB)` and `hoff : off kk = ofNat (oJ ..)`).

**Session 10 NEXT (in order).** (1) The event part of the later window on the forest: the root's heads past `M`
(the block's event chain: bind, first rung, later rungs, BASE; the tower lane's `BindRdJ.blkPre_J`/`BatChainX` chain)
as `IsLWin`'s `hd`, and `lPlug_ev`: `ljSix_pos`'s `everSt` on the root chain's items gives the window's end-escape
(`gSt`'s guard from the block header prefix, as `WinBF.bF_event`). (2) The COVER: `evLaterW2` → `laterChain` unfolded
(`replay ⟨w2,w3⟩`, `replay ⟨w3,w4⟩`, `verifyBase w4`, so `hs2`/`hx2`/`hs3`/`hx3'` rfl) → `ljSix_pos` with `hT :=
LaterTgtJ.ljT_exec`, `hok* := LaterCtr.ljHok`, `hrd := LaterHrd.fL_readAll_J` (on `batChain_JX`'s cut), `hts :=
tsOfJ_eq`, `hcx := BindRdJ.hcx_J`; side events `Xw`: the failures of `hF2`/`hUu2`/`hF3`/`hUu3` (W2/W3 opened columns)
and `hD`/`hM` (BASE's), each bounded by the tower lane's `Vx.vxJ_folded_of_auth`-style extraction lemma; needs `hc2`
(the first rung's end counter on `K_open`: tower lane, from `h3ok_J`'s counter `kr + 1 + m2 + wB`) and the chain's
decomposition `pre ++ K2 ++ K3 ++ KB ++ _` of the event chain. (3) The window's `hstab0` for `IsLWin` (members read the
log at the W2/W3/BASE roots only past the start segment).

* Session 11: `origin/perf/zk-batch-optimizations` merged at `d1ca1c44d` (6e6d965f3) and `claude/lean-j7-tower` at
  `5fde6e1be` (90085cd39; brings ColAuthJ, HrecvJ, CtrJ), both clean. Chain-split question RESOLVED (closure lane
  10:04:39Z, relayed by Neon): at J the first replay, W2, W3 and BASE are ONE transcript chain under `kOpen` on the
  fresh forest root `c_T = (some kOpen, startMsg firstOpeningProfile)` (no rekey item, counter `0` at `c_T`'s start);
  option (b): the later window keeps its own heads, a prefix of `c_T`'s listed chain; W2's starting counter is the
  tower's `CtrJ.hc2_bat` (`kr + 1 + m2 + wB`), later ones `LaterCtr.rep_ctr`.
* **FINDING (item 1, `IsLWin`'s `hstab0`): NOT PROVABLE as stated.** `LaterPlug.lPlug_stab`'s `hstab0` asks the
  schedule's stability at the start segment for EVERY extension `ext`; the later members read the log (W2's message
  reader, `Vn`, `un`, `Dn`, `Mn`) at roots absorbed past the start, i.e. inside the unlogged `ext`, and a reader that
  cuts the prover's log at the root's first absorption moves with a longer log (fixture `lk_cutFail`). Same fact as the
  tower's `FirstFS.jfs_handoff_fam`. Replacement (done, L25): `hstab` from the stability on the step family
  `FirstFS.JFamEq` (prefixes of a logged chain, or of it plus one step).
* **FINDING (reading):** `IsLWin` reads the forest with `toTF` (plain labels, counters `c + off k - o`), while
  `ljSix_pos` concludes on the KEYED reading (`toTK`: labels `keyBytes kk ++ l`, counters `c + off kk`), the reading of
  `fL_readAll_J` (label `keyBytes kk ++ ..`) and `ljHok` (`hoff`). So the later window is the keyed twin `IsLWinK`.
* L25 (`LaterKWin.lean`, commit `651a38e7f`; root import `bbf985101`; gate j7l-g25, see the coordination entry):
  `toTFK`, `stepsF_okK`, **`IsLWinK`** (state `gSt (RlF .. kB) s Wf (fun P => handL Wf (cs P)) toTFK`, rule `Wf` itself),
  **`lK_round`** (per-step escape <= `csE`, via `lrP_round`), `lK_e`, **`lK_stabF`** (RunFS `hstab` from `hfam :
  JFamEq (forest root chain) toTFK stepsF s (fun P X => allSt Wf (handL Wf (cs P)) X)`), `lK_cov`, `lK_start`,
  **`lK_ev`** (the window's event from `everSt Wf (handL Wf (cs P)) τ`, `ljSix_pos`'s conclusion, with named `hτ`: the
  keyed reading of the root chain is `τ`; `hgd`: the first `s` entries are one-key items under `kB`; `hhd`); fixture
  `lk_cutFail`; witness through `LaterPlug.lp_round`. 10 names, each once.

**Session 11 NEXT (in order).** (1) `hfam` at J (discharges `lK_stabF`'s premise): readers in cut form on the prover's
log (`cutAt (absD (chainEncB (some kOpen) ..)) r (proverLog A P)` at the root a message names, as `B6bFirstLog.gYlog`);
per-member congruence: `rungSt` reads `gY` only at round `k + 1`'s message (`B6bFirstLog.rungSt_withY_congr`), W3's
`nextDat` reads `Vn`/`un` at `msgY` of W2's COMPLETE reading in the header, BASE's `baseDat` reads `Dn` at W3's and
`Mn` at `zOf hdr`, W2's `dat` at its statement; freezing on the family: a completed round's message absorb is a logged
query of `τ` (the extra step is a single absorb, whose round is still pending and not read, or a squeeze run, which
absorbs nothing), as `B6bFirstJoin.gYlog_stable_of_cRd` on the one-key chain. Header roots of a window starting right
after the extra absorb: check none is log-read (W2's target at `a - 1` is a value, not a root). (2) `lK_ev`'s named
inputs on `c_T`: `hτ` by `NestOps.runSteps_nest` + `forest_chain_val` with heads `liftF .. (stpHeads 0 ss)` (ss: the
first replay's steps, then `lStps` W2, W3 and `bStps`), `hgd` as in `WinBF.bsN_event` (`chainFrom_rel`,
`liftNK_rel`), `hhd`. NOTE (closure lane 10:04:39Z): the first rung's reading lemmas (`fL_readAll_J` on
`batAlive_J`'s chain) are stated on the tower's nest chain from the block root; on `c_T` they may need restating (the
tower lane's segs 2/3). (3) The COVER at `.later` (`RelInstB.jrun_rel_instB`'s `hacc`): `InstAcc → evLater k (jcAtH ..)
G → Ev ∨ Xw`; `evLaterW2` → `w2HandOf`/`laterChain` unfolded → `ljSix_pos` at `kk = some kOpen`, `W := Wf`, `hc2 :=
CtrJ.hc2_bat`, `hok* := LaterCtr.ljHok`, `hT := LaterTgtJ.ljT_exec`; side events `Xw`: failures of `hF2`/`hUu2`/
`hF3`/`hUu3` and `hD`/`hM` (template `ColAuthJ.hFU_auth`), each with its extraction bound named.

* Session 12: `origin/perf/zk-batch-optimizations` merged at `7f38a96c2` (55c403b6b), `claude/lean-j7-tower` at
  `b03568410` (a39411758), `claude/lean-j7-closure` and `claude/lean-j7-stages` (all clean).
* L26 (`LaterFam.lean`, commit `b71daffbb`; root import `347ef591c`; gate j7l-g26 PASSED: 4548 jobs, NONVACUITY OK 353,
  AXIOMS OK 1084 modules / 41,290 declarations, 0 warnings, output SHA-256 `e9e0de06016c...`): item 1, member side.
  **`LMemEq`** (same window, same `rdAlive`, same start claim at a chain), **`lf_handL_congr`** (members pairwise
  `LMemEq` give the same `allSt` of the hand-off schedules), **`lf_fam`** (`hfam` of `lK_stabF` from members pairwise
  `LMemEq` on every family reading), **`lMemEq_of_St`** (`LMemEq` from the states agreeing at the header on the rounds
  the reader reads, and at the start); member congruences `lf_rungSt_congr` (`G x`, `dat x`, `y` only),
  `lf_rungCSub_St` (`rungCSub`'s state is `rungSt` at `(rungRdCode .. 0).withY gY`), **`lf_lbaseSt_congr`** (BASE reads
  the mask row only after round 0), `lf_lbaseCSub_St`, `lf_tail_congr`, `lf_tailE_congr`; fixture `lf_fail`.
* L27 (`LaterFamRd.lean`, commit `c039b6fab`; root import `cb844317f`; gate j7l-g27, see the coordination entry): item 1,
  family side. **`lf_cRd_absorbs`** (appended absorbs keep a reader's rounds), `lf_ents_kind` (a forest step's entries,
  at ANY number of digests, all absorbs or all squeezes: `contN` of an absorb is itself), `lf_fam_shape`,
  **`lf_fam_msg`** (on a family reading, from any window, every round message read is an absorb of `tau`'s keyed
  reading under the round's label: logged), **`lf_fam_take`** (the first `n <= |tau|` entries of a family reading are a
  prefix of `tau`'s keyed reading); fixture `lf_sqFail`.
* FINDING (positive): `hfam` is provable at J with cut readers. Reads near `tau`'s end: every completed round's message
  is in `tau` (`lf_fam_msg`); the only header root right before a window is BASE's independent mask root at `aB - 1`
  (`LaterBaseRd`: geometry, data root, mask root, then the targets absorb at `aB`), and BASE reads `Mn` only after
  round 0 (`lf_lbaseSt_congr`), i.e. after that absorb is logged; W2's statement root is in the first rung (before `s`).

* **FINDING (hfam at J, W2's statement reader; needs a choice).** `FirstFS.JFam` (and RunFS's `hstab`, which
  `RelInstB.jrun_rel_instB` asks for EVERY `ds`) admits `ents it ds` with MORE digests than the step's width; for an
  absorb step `contN` repeats the absorb, so a family reading can be `tau' ++ [abs x, abs x]` with `abs x` unlogged.
  `LaterW2X.w2X` reads the W2 root at `a2 - 2` and `w2Dat` reads the log at it; at `|tau| = a2 - 2` (allowed when
  `s <= a2 - 2`) that root is the unlogged `x`, so cut readers move with a longer log and `hfam` can fail there.
  Options: (a) the later window's start `s := a2 - 1` (then the root at `a2 - 2` lies in the logged `tau`; requires
  `lK_ev`'s `hhd` at that `s` on `c_T`: the first `s` heads must give at most `s` entries, to be checked since the
  first rung has wide squeeze steps); (b) the closure lane restricts `hstab`/`JFam` to `ds.length <= S.wd it` (the
  round bound draws only `List.ofFn b`, `b : Fin (S.wd it) -> Dig`), a weakening of a premise; then an absorb step
  adds one entry and every header root at `<= a - 2` is logged. Recommended (b) if RunFS uses `hstab` only at whole
  steps; (a) otherwise.

**Session 12 NEXT (in order).** (1) Finish `hfam` at J: define the later readers as cut readers on the keyed forest
(`Vn`/`un` at W2's round `k + 1` label, `Dn` at W3's, `Mn` at BASE's mask-root label, `dat` at the W2 statement's
root; template `Vx.Vw2J`, `gYlog`, `cutAt_proverLog_stable`), a forest twin of `nest_chain_absorb_logged` (an absorb
of `tau` has its link query in `qs`, read by `absLbl`), then `LMemEq` for the six members of `ljSixCs` at `P`, `P'`
on every family reading via `lMemEq_of_St` + the congruences (W2h/W2b: `dat` at `xOf (L.take a2)` and `Vn` at the
round-`k+1` message, `lf_fam_msg`; W3h/W3b: `nextX` of W2 at `L.take a3` (`readAll` messages by `lf_fam_msg`, `x2`
by `lf_fam_take` when the statement reader reads within `s`), `Dn` at W3's message; BL/BP: `baseH`/`baseDat` at
`(nextX3, zOf)`, `Mn` only with round 0 read) and `lf_fam`. Needed J fact: W2's statement reader `xOf` reads only
the first `s` entries (or check its form in `LaterW2E`/`LaterW2X`). (2) `lK_ev`'s `htau`, `hgd`, `hhd` on `c_T`
(tower lane's `W2HandJ` on `JAccW` may give the chain form). (3) The COVER at `.later` with the side events.

* Session 13: `origin/perf/zk-batch-optimizations` merged at `2f3150f08` (73c08748a, clean). Coordinator ruling on the
  session-12 finding: NOT (b) (RunFS stays frozen); option **(a')**: the later window gets a HEAD start `sHd` (`Wd.s w`)
  and an ENTRY start `sEnt := a2 - 1` (`Wd.inW w = csIn sEnt`, guard and stability at `sEnt`), so every reading in the
  window range has `a2 - 1 <= |tau|` and W2's statement root at `a2 - 2` is logged whatever the family appends.
* L28 (`LaterKWin2.lean`, commit `49cab0dac`): **`IsLWinK2`** (data equations with `sHd`, `sEnt`), `lK2_round`
  (PROBABILITY BOUND, via `lrP_round`), `lK2_e`, **`lK2_stabF`** (hstab from `JFamEq` at `sEnt`), **`lK2_cov`** (hcov
  from the named head-shape bound `hhdE`: when `sHd` heads exist, they give at least `sEnt` entries), `lK2_start`,
  **`lK2_ev`** (start bound `hhd`: the first `sHd` heads give at most `sEnt` entries; at J `hhd` and `hhdE` are the
  one equality `|entries of the first sHd heads| = a2 - 1`); fixtures `lk2_wideOk` / `lk2_wideFail` (one width-2
  squeeze head: the split bound holds at `sHd = 1, sEnt = 2`, the one-start bound fails).
* L29 (`LaterCut.lean`, commit `119052d37`; root import `788447caa` for L28 and L29; gate j7l-g28, see the coordination
  entry): **`LMemEq2`** (the member relation guarded by the window: `al` only when `c.a <= |L|`, `st0` only when
  `c.a < |L|`; `LaterFam.LMemEq` asked them on readings shorter than the window, where a header reader reads past
  the end, at a root that need not be logged), `lf_relOf_congr2`, `lf_handL_congr2`, **`lf_fam2`** (hfam of
  `lK2_stabF` from members pairwise `LMemEq2` on the family), `lMemEq2_of_St`; **`absK`** (a query's absorb under the
  KEYED label `keyBytes key ++ l`, the label `toTFK` reads), `absK_link`, **`lc_absorb_logged`** (forest twin of
  `nest_chain_absorb_logged`: a keyed absorb of the forest chain has its link query among the chain's queries; hand-off
  items never read as a 32-byte absorb); **`cutRd`** (cut reader: extractor `x` (a parameter; the closure lanes plug
  in the Merkle column extractors) at the prover's log cut at the root's first keyed absorption), `cutRd_stable`,
  `cutRd_of_mem`, **`cutRd_msg`** (frozen at a round message read on a family reading, any window), **`cutRd_hdr`**
  (frozen at a header absorb at a position `< |tau|`), **`lf_fam_rd_lt`** (a reader from window `a` that has read a
  message round on a family reading has `a < |tau|`: BASE's mask root at `aB - 1` is then logged); fixture
  `lc_unguard` (the unguarded relation fails where the guarded one holds).

**Session 13 NEXT (in order).** (1) L30, the six members at J under `LMemEq2`: `jfam_take` (the family is closed under
`take`: W2b/W3b/BP headers are `Lr.take a3`); member lemmas for `headSub (rungCSub ..) (k + 2)` (via
`lf_rungSt_congr` + `lMemEq2_of_St`: `dat P x = dat P' x` at `x = xOf (Lr.take a)`, `gY P m = gY P' m` at the
round-`k + 1` message of `cRd` on `Lr.drop a`), for `tailSub` (`lf_tail_congr`), for BASE (`lf_lbaseSt_congr`, `Mn`
only after round 0, so `lf_fam_rd_lt` puts `aB - 1` inside `tau`); J readers: `Vn`/`un` := `cutRd A (L2.lab (k+1))
..`, `Dn` := `cutRd A (L3.lab (k+1)) ..`, header readers (`dat` at W2's statement root, `Mn` at BASE's mask root)
cutting under the label READ at that header position (an absorb `(l, m)` there: `cutRd A l x dflt P m`; on accepted
runs `l` is the W2-root / mask-root keyed label, so the extraction events are the closure lanes' ones). W3's
statement `W2.nextX hdr` reads W2's complete reading (`readAll`) in W3's header: `Vn`/`un` at its `msgY` by
`cutRd_msg` on `(hdr.take a3).drop a2`; `ljWt3`/`ljBIn3` read `ljGY2 Vn` at the same message (check `outB`). Named J
facts to check: `hasMsg (k + 1) = true` at W2/W3, BASE's round-0 message, `ljRung`'s `dec = id`. Then `lf_fam2` gives
hfam and `lK2_stabF` RunFS's `hstab`. (2) `lK2_ev`'s `htau`, `hgd`, `hhd`/`hhdE` on `c_T` (`sEnt = a2 - 1`). (3) The
COVER at `.later` with side events.

* Session 14: `origin/perf/zk-batch-optimizations` merged at `84f66e180` (2a82530cb, clean). J facts checked (item 1):
  `ljRung`'s `hasMsg = fun _ => true` (so `hasMsg (k + 1) = true` at W2 and W3 by `rfl`), `dec = id`; BASE's round-0
  message is `ljSix_pos`'s named `hM0 : hasMsgB 0 = true`; W2's root at `a2 - 2` (`lPre`'s third op), BASE's mask
  root at `aB - 1` (`bPre`'s third op).
* L30a (`LaterMem.lean`, commit `d7e8dd8c0`): the member congruences, every premise an equality of two readers at one
  value. `lm_lsubSt` (a rung's state reads its claim and data at the statement and the decoder at round `k + 1`'s
  message), **`lm_head`**, **`lm_bat`** (the BAT tail at the head's complete reading; length premise `k + 2`),
  `lm_nextT`, `lm_getD`, **`lm_nextDat`** (W3's data: `Vn`, `un` at W2's round-`k + 1` message, the next target at W2's
  data), **`lm_baseDat_dT`** (BASE's data row and target), `lm_baseDat_m` (the mask row), `lm_baseSt`, **`lm_baseHd`**
  (the mask row only after BASE has read its round), **`lm_baseTl`**; `ljWt3_V`, `ljBIn3_V`, `ljClaimB_V` (W3's claim
  weights and BASE's claim do not read `Vn`, `Dn`: `LaterW2X.outB_gY`); **`ljSix_mem`** (J's six members pairwise
  `LMemEq2` at every reading of a family closed under `take`, from `hdat`, `hVn`, `hDn`, `hMn`, `hM0`). Fixture
  `lm_shortFail` (with `k + 1` head rounds index `k + 1` reads the tail's round).
* L30b (`LaterFamJ.lean`, commit `d7e8dd8c0`; root import `1db01b8f3`; gate j7l-g29, see the coordination entry): the
  J readers and `hfam`. **`absAny`** (the digest a query absorbs under ANY keyed label; header readers see bytes only,
  `Block.absAt`, so a fixed-label cut does not freeze on an arbitrary chain; the extraction bounds take any `absOf`,
  `B6bFirstW2.firstW2_extract_fail`), `absAny_of_absK`, **`cutRdD`** (label-free cut reader), `oRd` (at a header value
  that may be missing), `cutRdD_of_mem`, **`cutRdD_msg`**, **`oRd_abs`** (frozen at a header absorb before the logged
  length); **`ljCsF`** (J's schedule at the log `P`: `ljSixCs` at `ljSix_pos`'s instance `w2X`, `w2BIn`, `w2Dat`,
  `extB`, with `Vn`/`un`/`Dn` := `cutRdD` at the messages, `w2Dat`'s `Vr`/`ur` := `oRd` at the W2 root, `Mn` := `oRd`
  at `zOf hdr := absAt hdr (aB - 1)`; the six extractors and defaults are parameters); **`ljFamJ`** (`hfam`:
  `JFamEq` at the entry start `a2 - 1`, every forest root; premises `ha2 : 2 <= a2`, `hM0`); **`ljStabJ`** (RunFS's
  `hstab` at an `IsLWinK2` window with schedule `ljCsF`, entry start `a2 - 1`). Fixture `lfj_absFail`.
  ITEM 1 DONE: `hfam` and `hstab` at J's later window hold with no premise carrying a conclusion.
* For the closure lanes: the plug-in `ljSix_pos` must be instantiated at `Vn := cutRdD Adv xVn dVn P` etc. with
  `zOf := fun hdr => Block.absAt hdr (aB - 1)` (as `ljCsF`); its `hD`/`hM` then read the cut readers at the run's
  log, and their failure events are the Merkle extraction failures at `absOf := absAny`
  (`firstW2_extract_fail`-shaped, uniform in `absOf`).

* Session 14, second part: `claude/lean-j7-tower` merged at `8c4d55f64` (e3b6e9e96, clean; brings `BindEvJ.HdShape`).
  L31 (`LaterEvJ.lean`, commit `7fcbaa336`; root import `3a278a6eb`; gate j7l-g30, see the coordination entry):
  **`ljCsF_win`** (every member's window past the entry start `a2 - 1`, from `ljSix_pos`'s window order and
  `1 <= a2`), **`ljStartJ`** (`lK2_start`), **`ljCovJ`** (RunFS's `hcov`, `lK2_cov`), **`ljEvJ`** (the window's RunFS
  event from the keyed escape, `lK2_ev`), the start bounds from `BindEvJ.HdShape hd stepsF sHd (a2 - 1)`
  (`hdShape_hhd`, `hdShape_hhdE`). Fixture `lev_zero`. ITEM 2 reduced to: `HdShape` at J (from
  `BindEvJ.hdShape_lift`: the `c_T` steps before W2's target absorb parse and number `sHd`), `htau`, `hgd` on `c_T`.

**Session 14 NEXT (in order).** (2) `ljEvJ`'s remaining inputs on `c_T` at `ljCsF`: `HdShape` by `hdShape_lift` with
`sHd` = the number of `c_T` steps before W2's target absorb (block `k`'s; constant on the fixed frame) and
`sEnt = a2 - 1`; `htau` (the keyed reading of the
heads' chain is the `tau` of `ljSix_pos`: `pre ++ K2 ++ K3 ++ KB ++ ZZ`; tower lane's c_T chain form, `FirstCtRd`),
`hgd` (header guard, `WinBF.bsN_event` pattern). (3) The COVER at `.later` in `CBBind.jwGood5` /
`RelInstB.jwGoodB`: on `evLater` (accepted run, `not W2Good`) either the window event (`lK2_ev` with `hE :=
LaterPos.ljSix_pos` at the cut readers) or a side event: W2's/W3's Merkle extraction failure (`hF2`, `hUu2`, `hF3`,
`hUu3`) and BASE's (`hD`, `hM`), each `firstW2_extract_fail`-shaped at `absOf := absAny`. Needs from the tower lane
the c_T chain identification (`pre`, `K2`, `K3`, `KB` as the keyed trace of the run's c_T steps) and from closure B
the window's `heads` on c_T.

* Session 15: no ruling yet on session 14's hand-off question, so the lane proceeded. Merged
  `origin/perf/zk-batch-optimizations` (e673b3185), `claude/lean-j7-tower`, `claude/lean-j7-stages` (closure B) and
  `claude/lean-j7-closure`, all clean (merge head 12181670e).
* L32 (`LaterCovJ.lean`, commit `b3db21071`; root import `92d084f4c`; gate j7l-g31 PASSED: 4578 jobs, 383 owned witnesses, AXIOMS OK 1114 modules / 42117
  declarations, J4/J5 corpus OK, 0 warnings, `zk_j7l-g31.out` SHA-256
  `66779031f393253a9e977e3822acf7bb5d8bca7d7cad82481693023c3be29270`): **`cov6`** (an event implied by
  six links holds, or a link fails) and **`ljCoverJ`**, THE COVER at J's later window at the cut readers (`ljCsF`'s
  `Vn`/`un`/`Dn` := `cutRdD`, `Vr`/`ur`/`Mn` := `oRd`, `zOf hdr := absAt hdr (aB - 1)`): on the executable's accepting
  first rung, W2, W3, BASE (`ljSix_pos`'s named facts WITHOUT `hT`, `hD`, `hM`; `hT` is `ljT_exec`'s conclusion) and
  the window facts (`hwin : IsLWinK2 .. ljCsF ..`, `hsh : HdShape`, `hτC` the chain reading is `τ`, `hgd`), either the
  window's RunFS event (`ljEvJ`) or one of the SIDE EVENTS `¬ hF2`, `¬ hUu2`, `¬ hF3`, `¬ hUu3`, `¬ hD`, `¬ hM` (shapes
  verbatim in the file: the extracted W2/W3 table and U row at the drawn positions vs `gens2`/`gens3`'s folded and U
  values; BASE's extracted data row at W3's message and mask row at `absAt (bHd ..) (aB - 1)` vs the opened `c.d`,
  `c.m`). The window order and `1 <= a2` are DERIVED from the positions and `lStps_len`. The key offset `offK` of
  the keyed traces is kept apart from the forest's `off` (equal at J). Fixtures `lcv_side`, `lcv_fail`.
* L33 (`LaterDecJ.lean`, commit `c55e3fd0a`; root import `2a0a923bf`; gate j7l-g32 PASSED: 4579 jobs, 384 owned witnesses, axioms OK, J4/J5 corpus OK, 0
  warnings, `zk_j7l-g32.out` SHA-256 `f1bc44fd3a104cc376a3438d571a095d178f87c2c944293592a3bacf518ecd28`): `RepParts`, `rep_parts`, `lj_dec` (the accepted `laterChain` gives `hR2`, `hR3`,
  `hvB` and both replays' fold/positions/columns in `ljCoverJ`'s form).

**Session 15 NEXT (in order).** (1) The side events' inclusions into the Merkle extraction failures at
`absOf := absAny` (`B6bFirstW2.firstW2_extract_fail` shape, tags `.w2` for W2, W3's role for W3, the base and
`baseMask` roles for `hD`/`hM`): outside those events every column `laterCols` / `verifyBase` authenticates is the
extracted one (`role_auth_eq_extracted`), so the links hold once the extractors `xVr`, `xur`, `xVn`, `xun`, `xDn`,
`xMn` are fixed as the tables of the extracted columns (`w2ColX`-style) and the fold of an extracted column equals
`laterCols`' folded value. The choice of those extractors (shared with `evLaterW2`'s `Vw2`, so that `hng` follows from
`evLaterW2`'s `¬ BatchGood`) is closure B's / the tower lane's; post it as a question. (2) Item 2's named inputs on
`c_T`, still OTHER LANES' data: `hK2`/`hK3`/`hKB`/`hτR` with `hτC` (the tower lane's identification of the c_T chain as
`pre ++ K2 ++ K3 ++ KB ++ ZZ`), `hsh` via `BindEvJ.hdShape_lift` (closure B's heads on c_T), `hwin` (closure B's
window), `hgd`, `hpre`, the widths `hok2`/`hok3`/`hokB` (`LaterWidths` under `wJL`, closure B's `wRun_wJL`), the first
rung's reading links `hrd`, `hcx` (`LaterHrd`), and `hng` from `evLaterW2`.

* Session 16: no answer to session 15's two questions, so this lane took the extractors. Merged
  `origin/perf/zk-batch-optimizations`, `claude/lean-j7-tower`, `claude/lean-j7-stages`, `claude/lean-j7-closure`, all
  clean (merge head e145b7b8d).
* L34 (`LaterXCol.lean`, commit c31ba8dbe; root import 4bcb35500; gate j7l-g33 PASSED: 4588 jobs, 393 owned witnesses,
  AXIOMS OK 1124 modules / 42355 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g33.out` SHA-256
  `e9cd8b4da3f864414d1f47d48b1ae2ae11ccad3581b14dcc4f0b3c59a73ad3c2`): THE EXTRACTORS FIXED: `xVr := xLat tags L h64 U
  s2.role s2.codeLog s2.rowVars s2.rows`, `xur := xLatU .. s2.role s2.codeLog s2.rows`, `xVn`/`xun` the same at `s3`,
  `xDn := xPair0 .. sB.role sB.codeLog`, `xMn := xPair0 .. .baseMask sB.codeLog` (tables of the columns extracted
  under the role's tag at the cut and root); `genTarget_folded(_tab)` (the code's `genTarget` is `binLaterRung`'s
  folded value of `latTab`, U value `latU`); **`XEv`** (one role's extraction failure at `absAny`) with
  **`xEv_bound`** (`≤ collBound T Dig + (2T² + 2T)/|Dig|`); `wXL_of_auth`, **`laterCols_link`** (hF/hUu at the
  extracted table outside `XEv`), **`base_link`** (hD/hM: `c.d`, `c.m` are `xPair0` of the extracted data and mask
  columns outside the two roles' events). Named premises: `hq` (path queries in `A.bind V`), `8·lanes ≤ L`, roots as
  `rr (A.run G)`. FINDING on `hng` posted (Vw2J cuts under one label, the cut readers under any label; options (a)
  tower lane twins W2GoodB's consumers at `Vw2A := fun P r => xLat .. (cutAt absAny r P) r`, recommended; (b) a
  label-checked W2-root reader here; (c) an equality premise, refused).
* L35 (`LaterXJ.lean`, commit 1128e4de0; root import c56f4805f; gate j7l-g34 PASSED: 4589 jobs, 394 owned witnesses,
  AXIOMS OK 1125 modules / 42362 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g34.out` SHA-256
  `aa1d6faaf314f8a082cb49b139cbb2997d355ca459c687e77a3dd3da73e99671`):
  `folded_congr`, **`exRd_msgY`** (the next message named by `exRd` is its `w`), **`lj_link`** (at `ljRung` on
  `T.src`, at `exRd` of an accepting replay at the prover's root, with `hV : (dat x).V = xLat ..` and `hu : (dat x).u
  = xLatU ..` at the cut reader of `(A.runLog G).2 ++ Rl`, outside `XEv` at `T.src.role`: `ljCoverJ`'s `hF`/`hUu`
  EXACTLY, for every `q`; the reading's `ρ` is the fold point by `rho_rd`/`foldRounds_digs`/`foldRd_point`, its
  positions the drawn ones by `pos_rd`/`challengeIndices_idxOf`).

* L36 (`LaterXRt.lean`, commit b4b2449a3; root import e3a665415; gate j7l-g35 PASSED: 4590 jobs, 395 owned witnesses, AXIOMS OK 1126
  modules / 42376 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g35.out` SHA-256
  `c2ff949e5f017e0ddbe4836afc9eff0d94a172f1f1e72a03a91c3b8dae2d81b0`): **`w2X_root`** (on `pre ++
  (keyed trace of W2's steps ++ Z)` with `a2 = |pre| + 4`, `w2X`'s root is `w2Root`'s bytes), **`w2Dat_cut`** (W2's
  data at the cut readers `oRd` is the extractors at the prover's log cut at the named root), **`nextDat_cut`** (a
  rung's next data at `cutRdD` readers is `Vn`/`un` at its reading's next message; with `exRd_msgY` the next root),
  **`bHd_mask`** (BASE's header at `|Q| + 2` is the mask root: `ljCoverJ`'s `ℓMn` reads `xMn` at it). With L34/L35
  these are all the glue for the W2/W3 links and BASE's mask reader; what remains is the assembly below.

**Session 16 NEXT (in order).** (1) THE ASSEMBLY of the W2/W3 side events (pieces now gated: L34 `laterCols_link`, L35 `lj_link`, L36 `w2X_root` / `w2Dat_cut` / `nextDat_cut`) as extraction failures at the cover's readers: with
`P := (A.runLog G).2 ++ Rl`, `w2Root = rW (A.run G)`, `p2.nextRoot = r3 (A.run G)` (the prover's decodes; closure
B's / the tower lane's names), `¬ XEv .. s2.role A rW V G` gives `hF2`, `hUu2` by `lj_link` at `T := T2` (after `subst
hs2`), `x := w2X ..`, `dat := w2Dat U ℓVr ℓur`: `hV`/`hu` by `rfl` (`w2Dat`'s fields are `ℓVr x.2.1`, `ℓur x.2.1`),
`x.2.1 = absAt (τ.take a2) (a2 - 2) = some w2Root.toList` (`w2X`'s definition, `LaterW2E.absAt_lPre` at `pre`,
`ha2`, `hK2`; take below `a2`), then `LaterXCol.cutRdD_root`; `hF3`, `hUu3` by `lj_link` at `T := T3`, `dat := W2's
nextDat` at `x3 = some (w2X .., r2)`: `(ℓND2 x3).V = ℓVn ((ℓW2).msgY r2)` by `rfl`, `msgY r2 = p2.nextRoot.toList` by
`exRd_msgY`, `root3 = p2.nextRoot` (`lj_dec`). (2) L37, BASE: `hD`, `hM` by `base_link` at `verifyBase`'s accepted
columns (`verifyBase_eq_some_iff`, the positions `LaterBaseX.bRdC .. posB` at `bRd` = the drawn positions, as
`pos_rd`), `ℓDn ((ℓW3).msgY r3)` at `p3.nextRoot.toList = rootB.toList` (`exRd_msgY`, `lj_dec`), `ℓMn` at
`absAt (bHd ..) (aB - 1) = some pB.maskRoot.toList` (`bPre`'s third op). (3) The assembled side event for closure B:
`Xw := XEv .. s2.role A rW V ∨ XEv .. s3.role A r3 V ∨ XEv .. sB.role A rB V ∨ XEv .. .baseMask A rM V` with
`prH Xw ≤ 4·(collBound T Dig + (2T² + 2T)/|Dig|)` (`xEv_bound`, `prH` union), and the inclusion of `ljCoverJ`'s six
side events into it. (4) `hng`: per Neon's ruling on the FINDING. (5) Item 2's named inputs (posted list).

* Session 17: the coordinator's ruling (11:42:49Z) on session 16's FINDING on `hng`: option (a), the absAny-cut twin
  written by this lane in new `Later*` files; the extractors are this lane's; items 2-3 stay here, other lanes' inputs
  named. Merged `origin/perf/zk-batch-optimizations` (52cd8a38d) and `claude/lean-j7-closure` (cd82cd74c; it contains
  the tower and stages heads), clean.
* L37 (`LaterW2Any.lean`, commit a67373b1a; root import d9aff06b5; gate j7l-g36 PASSED: 4597 jobs, 402 owned witnesses,
  AXIOMS OK 1133 modules / 42486 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g36.out` SHA-256
  `12ce7bdc5668962c86e053c7e089a5e884dd12aa251d16a05abf1e924bd4515e`): **`Vw2A`** (the W2 table at the absAny cut,
  `xLat` of the extracted columns), **`vw2A_oRd`** (the cover's `oRd` reader on `(A.runLog G).2 ++ Rl` at the root's
  bytes IS `Vw2A` on the run log), **`W2GoodA`**, **`evLaterW2A`** (`W2GoodB` / `evLaterW2` at `Vw2A`; both are uniform
  in `Vw2`, so no tower file is touched), **`evLater_sub_w2A`**, **`hLater_of_w2A`**, **`hng_oRd`**,
  **`evLaterW2A_oRd`** (`hng` in `ljCoverJ`'s form, with the acceptance, hand-off and `laterChain` conjuncts),
  **`vw2A_of_auth`** (twin of `Vx.vw2J_of_auth`), **`xEvW2_iff`** / **`xEvW2_bound`** (`XEv .w2` is
  `firstW2_extract_fail`'s event at `absAny`: the W2 member of `Xw`, no new error term). Fixtures `lwa_good`,
  `lwa_fail` (`vw2A_nil`: the empty log's table is zero). ITEM 1 (hng) DONE on the later side.
  FINDING posted (same entry): `bi.W2Good` is one field, read by `evFirst` (conjunct) and `evLater` (negation); the
  tower's first-side chain is at `Vw2J` (`BatChainW.lean:268`, `FirstVJ.lean:286`, `HrecvJ.gYP_w2` against
  `FirstJ.jfJL`'s reader `gYlog (absLbl "b6b-bind-w2-before-old-positions")`). Options: (i) the tower lane moves the
  first rung's W2 reader to `absAny` (stability by `LaterFamJ.absAny_of_absK`), recommended; (ii) this lane writes those
  first-side twins; (iii) a table-agreement event, refused (new error term).
* L38 (`LaterSide.lean`): the six side events inside four extraction failures. **`side_w2`** (`hF2`, `hUu2` outside
  `XEv s2.role` at W2's root), **`side_w3`** (`hF3`, `hUu3` outside `XEv s3.role`, W3's table read at W2's next message
  `p2.nextRoot = root3`), `base_pos`, **`side_base`** (`hD`, `hM` outside `XEv sB.role` and `XEv .baseMask`),
  **`XwL`** (the union), **`xwL_bound`** (`≤ 4·(collBound T Dig + (2T² + 2T)/|Dig|)`), `side4`, **`lj_sides`** (the
  cover's disjunction gives the window's event or `XwL`). Named: the four root decodes (`rW`, `r3f`, `rBf`, `rMf` at
  `A.run G`), `root3 = p2.nextRoot`, `rootB = p3.nextRoot` (from `lj_dec`), `hq`, `8·lanes ≤ L`. Fixtures `lsd_side`,
  `lsd_fail`.
  L38: commit 8309f7551; root import 7f192875b; gate j7l-g37 PASSED: 4598 jobs, 403 owned witnesses, AXIOMS OK 1134
  modules / 42498 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g37.out` SHA-256
  `e4aa2a4c3458af39ef566e63ff789c5828d3125000ada2a1c6ad3d6f6946f7c5`. Then merged the pushed batch 43
  (`origin/perf/zk-batch-optimizations` at 04412d8ff; merge e3dfb5aeb, clean).
* L39 (`LaterCovX.lean`, commit 2c8920474; root import fd7ca64cc; gate j7l-g38 PASSED: 4600 jobs, 405 owned witnesses,
  AXIOMS OK 1136 modules / 42542 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g38.out` SHA-256
  `75e7a0a168613683a0d56a09b6ce80a02e4c674d4fe1d357c06639877be8853b`): **`ljCoverX`**, THE COVER IN `hcLater`'S SHAPE:
  `ljCoverJ`'s premises at the fixed extractors on `(Adv.runLog G).2 ++ Rl`, oracle `liftH G`, with `hng` in
  `evLaterW2A`'s form (`¬ BatchGood b2 (Vw2A .. (Adv.runLog G).2 w2Root)`) and `LaterSide`'s named premises, give
  the window's RunFS event at the log `(Adv.runLog G).2 ++ Rl` OR `XwL` (four `XEv` at the `absAny` cut;
  `xwL_bound`). Fixtures `lcx_side`, `lcx_fail`.

**Session 17 NEXT (in order).** (1) THE `hcLater` INSTANCE at `FinJH.jrun_JH`'s window `.inr (k, .later)`, from
`evLater key domain k (jcAtH (bi k) fH G) G` with `bi.W2Good := W2GoodA` (`evLater_sub_w2A`, `evLaterW2A_oRd`):
(a) the log: `evWin`'s state reads `((runF C Stp (runP Adv vOCJs) chs).runLog G).2`; `runF` is `(runP ..).bind
forestOC ..` and `runP Adv vOCJs` is `Adv.bind vOCJs` (an `abbrev`), so two `SoundRO.runLog_bind` steps make it
`(Adv.runLog G).2 ++ Rl` with `Rl` the verifier's log: `ljCoverX` at `Adv :=` the run's adversary;
(b) the block's prover `(jcAtH (bi k) fH G).A` against the forest's adversary (the XEv / reader adversary): a named
identification from the closure lanes; (c) `lj_dec` on `evLaterW2A`'s `laterChain` for `hR2`, `hR3`, `hvB`, the
parts and `root3 = p2.nextRoot`, `rootB = p3.nextRoot` (definitional there); (d) the first rung's executable facts
(`T`, `rounds`, ..., `hbt`, `hgw`, `hm`, `hr`, `hwd`, `hwb`) from `w2HandOf`'s `first.replay`
(`firstBlockReplay_eq_some_iff`, `RdAcc.firstBatchW_eq`: the tower lane's); (e) the window facts and chain split as
named inputs in their owners' forms (closure B: `hwin`, `hsh`, `hτC`, `hgd`, the positions `ha2`..`haP`, widths via
`CBRun.wRun_wJL`; tower: `pre`, `K2`, `K3`, `KB`, `ZZ`, `hτR`, `hpre`; closure lanes: `hq`, the four root decodes,
`hrd`, `hcx`). Follow the tower lane's `.first` pattern (session 33, `FirstCtCov.ctW_evWin` = `evWin` at the run's
log and output, and `ctCover`: the cover from `∀ G, Acc G → Bad G → Xw G ∨ Facts G` with a `Facts` record of the run's
chain facts at one oracle): a `LaterFacts` record of `ljCoverX`'s premises at one oracle, and the `hcLater` shape from
`∀ G, RunAcc .. G → evLater .. G → XwL .. G ∨ LaterFacts .. G`. (2) The L37 FINDING (one `bi.W2Good`): per the
coordinator's answer.

* Session 18: the coordinator's ruling (12:11:45Z) on the L37 FINDING: ONE table, `Vw2A`, for `evFirst` and `evLater`
  (`bi.W2Good := W2GoodA`); this lane writes the first-side twins in new `Later*` files, the tower lane states
  `CtFacts` (g) `hbat` and `EvFirstAH` through them. Merged `origin/perf/zk-batch-optimizations` (e521d69e1, batch 44),
  `claude/lean-j7-tower` (815a925a3; root-import conflict, both sides kept), `claude/lean-j7-stages` (383518829),
  `claude/lean-j7-closure` (a1658dc5e).
* L40-L41 (`LaterRecvA.lean`, `LaterChainA.lean`, commit a3f0e996e; root import 04382e30a; gate j7l-g39 PASSED: 4615
  jobs, 420 owned witnesses, AXIOMS OK 1151 modules / 42723 declarations, J4/J5 corpus OK, 0 warning lines,
  `zk_j7l-g39.out` SHA-256 `f10af27d8e6ff50c45b2b8f463550af625eb7275bf0957dd1916a60b4d9407f3`). Only `BatChainW`,
  `FirstVJ`, `HrecvJ` fix the table to `Vw2J`; `jfJL`'s reader `gYlog (absLbl ..) digOf? xW2` is uniform in its
  table argument, so the twins keep the reader (no stability twin: FirstCtStab / FirstNest / Adapt3 / FirstAdapt and
  every FirstCt* file apply as they are) and set the table to `xW2D .. (Vw2A ..)`, which re-cuts label-free:
  **`absAny_of_absLbl`**, **`take_findIdx_mono`**, **`cutAt_any_lbl`** (`cutAt absAny r (cutAt (absLbl l) r P) =
  cutAt absAny r P`), **`gYP_w2A`**, **`hrecv_goodA`** (HrecvJ twins); **`batChain_JWA`**, **`batChain_JVA`**
  (BatChainW / FirstVJ twins, `hW2 : W2GoodA ..`). Fixtures `lra_cut`/`lra_fail`, `lca_zero`/`lca_fail`.
* L42 (`LaterCovW.lean`, commit d1a442d28; root import c17b3dbcd; gate j7l-g40 PASSED: 4616 jobs, 421 owned
  witnesses, AXIOMS OK 1152 modules / 42730 declarations, J4/J5 corpus OK, 0 warning lines, `zk_j7l-g40.out` SHA-256
  `18ade1c91dc37df00d9e99d854e6e79fd16ec84e17a98a1c1578cf67b2310cea`): **`lj_log`** (the run's log is the block
  prover `Ar.bind (ret ∘ f)`'s log followed by the forest hashing's: two `runLog_bind` steps), **`LaterFacts`**
  (`ljCoverX`'s per-oracle premises at `a := Ar.run G`, with the log identity `hP`), **`ljCover`** (ctCover's pattern:
  `∀ G, Acc G → Bad G → Xo G ∨ LaterFacts .. G` gives `evWin .. Ar chs w G ∨ (Xo G ∨ XwL .. G)`; the fixed premises
  are the geometry, labels, `hwin`, `hsh`, `V`, the decodes `rW .. rMf`, the lane bounds). Fixtures `lcw_log`,
  `lcw_fail`. The single-file check takes about 14 minutes (the named-argument call to `ljCoverX`).

**Session 18 NEXT (in order).** (1) L43, `LaterFacts` from the later event: on `evLaterW2A` (with `bi.W2Good :=
W2GoodA`, `evLater_sub_w2A`) at the block prover `Adv = bi.A`, `LaterDecJ.lj_dec` on its `laterChain` conjunct gives
`T2 := ⟨Gg.w2, Gg.w3⟩`, `p2 := tail.second`, `root3 := tail.second.nextRoot` (`hroot3 := rfl`), `T3`, `p3`, `rootB`
(`hrootB := rfl`), `pB := tail.base`, `hR2`, `hR3`, `hvB` and the RepParts (`hf2 .. hg3`); `hng` is the event's
conjunct; `r2`, `x3`, `r3` by `rfl`. State a smaller `LaterFactsE` (the rest) and `laterFacts_of_ev`. (2) The block-`k`
form (`.inr (k, .later)` at `JWin5`, FinJ4's `hcLater`), the tower's `ctCoverJ` pattern. (3) Named inputs still open
(owners): `hP`'s prover identification `bi.A = (runP Adv vOC).bind (ret ∘ f k)` (closure, `BrVJ.hbiA` /
`FinJ4.cbA_jcProver`); the first rung's executable values `T .. hwb` (tower, from `w2HandOf`'s first replay); the c_T
split `pre`, `K2`, `K3`, `KB`, `ZZ`, `hτR`, `hpre`, `hok*` (tower, closure B for `Wf`); `hwin`, `hsh`, `hτC`, `hgd`,
`ha2 .. haP` (closure B); `hrd`, `hcx` (this lane's `LaterHrd.fL_readAll_J` given the tower's first-rung chain); the
four root decodes and `hq2c .. hqm` (closure lanes).

## Plan (remaining, in order)

1. **Weights identity for J's rungs (J5's open item; discharges `hW` of `rung_hand`/`base_hand`).** STATUS: DONE
   (L4, L5, L6: `hW_out`, `hWB_out`; the executable side, L7 `replay_outW`). Left only at the instance: the switch
   read-outs `hsrc`/`huw`/`hencS`/`hencU`. Original plan: With L3 the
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
