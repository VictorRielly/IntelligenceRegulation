# D102 step 7, lane J7 tower soundness (Claude Lean lane): record

Base: main `2a2d042d7` (same `formal/` tree as `6b1309355`), branch `claude/lean-j7-tower`. Owned files:
`formal/ZK60Formal/Lib/SegmentRun/JTowerSound.lean`, `formal/ZK60Formal/Lib/SegmentRun/JTowerSound/*.lean`, this
record. Target: the premises `hFirst`, `hLater` of `jrun_knowledge_m5` (`JRunProf.lean:553`, premises at `:643-644`)
and, through `jopen_bound_wide` (`JRunWide.lean:247`), J's own tower pair `hFirstJ`, `hLaterJ` (inside `hJ`).

## Phase 1: inventory (read 2026-12-04 at `2a2d042d7`)

### 1. The events

* `evFirst k bi G` (`JRunSound.lean:402`) = `∃ bga rs acc, JAccW .. ∧ bi.W2Good G ∧ ¬ TowerTrue U bi.jp.P (bi.csX cuts
  roots) acc`. `JAccW` (`JBlockSound.lean:72`) is the WHOLE block verifier's acceptance (header, slot loop, `M`, and
  `towerStep`, `JBlockVerify.lean:239`: `srcEval`, then `TowerExec.towerVerify` with `J.first sc`). `TowerTrue` reads
  `csX` ONLY at `.a` and `.h` (A's claims, H's claims, the LogUp claim).
* `evLater k bi G` (`:407`) = `∃ bga rs acc, JAccW .. ∧ ¬ bi.W2Good G`.
* J's tower (`jopen_bound_wide`): `hFirstJ` on `RunAcc ∧ W2GoodJ G ∧ ¬ WideOK ..`, `hLaterJ` on `RunAcc ∧ ¬ W2GoodJ G`.
  In `_m5` these sit inside `hJ` (the closure lane's C2 reduces `hJ` to them).

### 2. What the existing pieces bound (and on what)

| piece | what it proves | usable? |
|---|---|---|
| `B6bFirstSound` (M2) | first rung model: `firstRung` = `binLaterRung` on the batched table, `FirstSrcGood`, `firstDot_batch`, numeric `Rung.firstErr`, `*_provedFull_le_allowance` | yes (model + numbers) |
| `B6bFirstFS` (M3.1) | `rung_rbrWide`, `bind_rbrWide` (+ `_code`, `rungCSub_rbr`, `bindCSub_rbr`): INTERACTIVE round-by-round soundness of the bind (1 round, `1/|E|·βT`) and of a rung's `k+3` rounds (`rungErr`) | yes (interactive) |
| `B6bFirstNest` (M3.2) `fs_nest_sound`, `first_nest_sound`, `first_nest_sound_w2` | FS lift of bind+child | **NO: hypothesis `C : ChainEnc (TItem ..)`, D103-vacuous** |
| `B6bFirstExtract` (M3.3) | `towerTrue_of_claims`, `not_firstSrcGood_of_not_towerTrue` (`¬TowerTrue (firstCsX coef (decodeRows enc e V))` ⇒ `¬FirstSrcGood`); `firstAH_extract_fail` (`collBound T D + (2T²+3T)/|D|`) | yes; `V`, `coef` abstract ("Not here") |
| `B6bFirstPath` (M4) `first_path_sound(_w2)` | FS lift, worst-round charge | **NO: `ChainEnc (PItem ..)`, vacuous**; `firstPath_rbrWideT` (interactive composition) usable |
| `B6bFirstAH`, `B6bFirstTable` (M4) | opened A/H columns = extracted (`firstA/H_auth_eq_extracted`); `srcCol_folded(_tab)`: the column fold is the model's `folded` | yes |
| `B6bFirstChain` (M5) | `nestEncB` (a REAL `ChainEnc (NItB R L) (QB L) Dig`), the child/hand-off/anchor chains, `stepsN_ok` | yes |
| `B6bFirstLog` (M5) | `rungCSubLog` (code-chain sub-protocol, log-read W2 message), `rungCSubLog_rbr`, `_sk`, `gYlog_stable`, `rungSt_log_stable` | yes |
| `B6bFirstRound` (M6) `first_path_sound_round` | FS lift with per-round errors | **NO: vacuous `ChainEnc (PItem ..)`**; `rung_rbrWideT_round`, `firstPathT_rbrWideT` usable; numbers: one block's first rung `≤ 23/2^108`, J's `≤ 9/2^108`, all 27 `≤ 607/2^108 ≈ 2^-98.75` (ABOVE `2^-100` in one zone; `zone_block_first_le`: fits per-block zones) |
| `B6bFirstW2` (M7), `B6bFirstRoot` (M8), `B6bFirstJoin` (M9) | W2 root on the chain (`hroot_of_cRd`), `firstW2_auth_eq_extracted`, `w2Tab`/`w2MsgOf`, `gYlog_stable_of_cRd`, rekey side conditions | yes |
| `CodeHandoff(Step)` (M6/M11) `fs_code_handoff_log_pos_step` | the NON-vacuous FS lift of two log-reading sub-protocols with a hand-off on any real `ChainEnc` (`q·εmax + Σ n·ε + collBound(q+ℓ+1) + collBound(q+ℓ+2)`) | yes; **never instantiated for the first rung** (only its own file uses it) |
| `B6bFirstExec(Spec)` (J5) | executable `firstBlock`/`firstBlockReplay`, `firstJoint`, `jointVerifyX`; `*_eq_some_iff` acceptance unfolds; `claimBatch_target_toK`, `foldRounds_toK`, `srcCol_toK` | yes; NOT proved: outgoing W2 weights = model's `nextVal` |
| `B6bTowerSound` (J2) | later rungs W2→W3→BASE: `LaterRung.Ok`, `eps/fold/col/bat_round`, `binLaterRung_ok`; BASE `lambda_round`, `col_round`; numbers `provedLater` | yes (single rounds); no `RbrWide` for BASE; no executable↔model tie of `laterChain` |
| `FSWideRbr` `RbrWide` | the interactive structure | yes; its `fs_chain_*` lifts take vacuous `ChainEnc (PItem ..)`; replacements `FSCodec.fs_codec_sound_of_rbrWideT`, `CountW16ChainStep` |
| `JBlockFirst` | numeric only (first rung's proved sum vs. share) | yes (numbers) |

**Net: no theorem bounds `prH evFirst`, `prH evLater`, `hFirstJ` or `hLaterJ` today, and every existing FS lift of the
first rung (`first_nest_sound*`, `first_path_sound*`, `first_path_sound_round`) is D103-vacuous. The non-vacuous route
is `fs_code_handoff_log_pos_step` on `nestEncB` with `bindCSub` and `rungCSubLog`.**

### 3. Missing bridges (ESTIMATES are line counts of new Lean)

* **B1 (csX tie, ~150, this lane, now).** `evFirst ⊆ ∃ acc, JAccW ∧ W2Good ∧ ¬ FirstSrcGood enc e (towerC coef P acc)
  (towerV U P acc) (Vx cuts roots)` under the hypothesis that `bi.csX` agrees on `.a`/`.h` with `firstCsX coef
  (decodeRows enc e (Vx ..))` (weaker than fixing `csX`: `.inp`/`.out` stay free for `hcsIO`); probability transfer.
* **B2 (coef = executable terms, ~300-600).** `coef` (the claim's row table) identified with `claimTerms`/`claimBatch`
  (`B6bFirstExec`), so the bind's model statement is the executable bind's batch (target side exists:
  `claimBatch_target_toK`).
* **B3 (`Vx` from the extracted columns, ~500-1000).** The A/H column-to-row layout giving the table `Vx` from
  `extractCol` at the two roots; shared with the closure lane (`xtE` must read the same extraction for `evSc/evRel/evLk`).
* **B4 (executable first rung → chain reader, ~1000-2500).** `towerStep` (with `first := firstBlock ..`) accepting ⇒
  on `cChain nestEncB ..` the bind window entered (`tRem = 0`) and `rungCSubLog` alive at its end (`rdAlive`): each
  `advance`/U-sum/position/column/BAT check of `firstBlockReplay_eq_some_iff` read as the model's `AliveFold`/
  `AliveCol`/final state; includes "outgoing W2 weights = `nextVal`" (J5 open item).
* **B5 (FS assembly, ~300-600).** `fs_code_handoff_log_pos_step` with `c₁ = bindCSub`, `c₂ = rungCSubLog`,
  `C = nestEncB`, `StepsOK` (`stepsN_ok`), stability (`rungCSubLog_sk`, `gYlog_stable_of_cRd`, `hroot_of_cRd`),
  hand-off `hhand` (bind's output claim = child's `Good`). Gives, per block, the symbolic
  `εfirst k = q·εmax + (εbind + (kf+3)·εrung) + collBound(q+ℓ+1) D + collBound(q+ℓ+2) D + εxAH + εxW2`,
  `εx = collBound T D + (2T²+3T)/|D|` (`firstAH_extract_fail`, `firstW2_auth_eq_extracted`), needs
  `(bi k).A.Bounded q`.
* **B6 (`W2Good` defined, ~100-300).** `W2Good G :=` the W2 rung's `Good` (`Close` ∧ claim true) on the W2 table
  extracted at the W2 root (`w2MsgOf`), the first rung's final state.
* **B7 (later rungs, ~2000-4000).** `laterChain` executable ⇒ reader of W2→W3→BASE rungs; `RbrWide` for BASE (only
  `lambda_round`, `col_round` exist; ~200); a 3-4 sub-protocol schedule with hand-offs
  (`fs_code_chain_sound_sched_log_pos_step`); `generator_weights` = `nextVal` (J5 open item, as B4).
* **B8 (J's tower, +30-50% of B1-B7 by reuse).** `firstJoint`/`jointVerifyX` single-source forms; `W2GoodJ`; `JT`
  fixed to `jointVerifyX`.

### 4. Flags needing a ruling (For Gemini 4 Neon)

* **R1 (free fields make the premises meaningless or false).** `bi.W2Good` and `bi.csX` are free fields of `BlkInst`.
  With `W2Good := fun _ => True`, `evLater` is EMPTY (prob 0, `hLater` free) and `evFirst` carries the whole tower;
  with `W2Good := fun _ => False`, `evFirst` is empty and `evLater = JAccW` (bounded only by the acceptance probability).
  With `csX` arbitrary on `.a`/`.h`, `¬ TowerTrue` can hold on every acceptance. So `hFirst`/`hLater` are provable only
  for a CONSTRUCTED `bi` (`csX` on `.a`/`.h` = the claims on the decoded extracted A/H table; `W2Good` = B6). Same for
  `W2GoodJ` (free in `jopen_bound_wide`). Ruling asked: my theorems take `bi` with the two agreement hypotheses
  (B1/B6) as named premises; who owns the `bi` constructor in the final statement (this lane, the closure lane, or J8)?
* **R2 (free verifier components).** In `_m5`, `first : SrcC → FirstBlock FP`, `srcEval` and `JT` are free
  parameters: with `first.replay` accepting everything, no tower bound holds. My bounds will be stated at
  `first := firstBlock ..` (`B6bFirstExec`) and `JT := jointVerifyX`'s interface; the endpoint must be restated at
  those. Ruling asked: confirm.
* **R3 (prover bounded; overlaps the closure lane's hRp).** Every FS lift needs `(bi k).A.Bounded q`; the closure
  lane's record (section C) shows the replay `hRp` and a `q`-bounded `bi k .A` are not jointly dischargeable without
  the model change (run adversary as an oracle computation). My bounds carry `hA : (bi k).A.Bounded q` as a premise.
* **R4 (budget).** `B6bFirstRound`: the 27 first rungs in one zone `≈ 2^-98.75 > 2^-100`; per-block zones fit
  (`zone_block_first_le`). The symbolic `Σ_k εfirst k` from B5 also carries `26·q·εmax`. Numbers are not claimed here.
* Vacuity: the first rung's existing FS theorems (`first_nest_sound*`, `first_path_sound*`, `first_path_sound_round`)
  are D103-vacuous; nothing in this lane builds on them.

### 5. Plan

B1 now (no ruling needed: the agreement is a hypothesis, instantiated by a witness); then B5's assembly skeleton and
B6, with B2-B4 and B7-B8 as the long work; R1/R2 decide the final statement's shape.

## Log
* 2026-12-04 20:40Z: inventory posted. 20:44Z Neon ruled R1-R4 APPROVED: tie and `W2Good` as NAMED premises here;
  this lane defines `Vx` (B3) and `W2Good` (B6) in a form the closure lane's `bi` constructor consumes (ownership
  acyclic: JTowerSound -> JRunSoundClosure -> JRunAssembly); bounds at `first := firstBlock ..`, `JT := jointVerifyX`;
  `(bi k).A.Bounded q` explicit; error terms symbolic, per-block zones separate; `_m5` untouched.
* B1 (`Lib/SegmentRun/JTowerSound.lean`): `towerTrue_congr`, `CsTie` (witness `tieCsX`, `tieCsX_tie`, `tieCsX_io`),
  `not_src_of_not_tower`, `evFirstSrc`, `evFirst_sub_src`, `hFirst_of_src`, `hFirst_all_of_src`; fixture
  `src_fixture` (for every `P`: one A claim of value `U`, zero tables: `¬TowerTrue` and `¬FirstSrcGood`); R1 fixtures
  `evLater_empty_of_true`, `evFirst_empty_of_false` (`prH = 0`). No new probability bound (inclusion + transfer).
  Axioms: `propext`, `Classical.choice`, `Quot.sound`. Name scan: all 16 names new in the tree.
* B6 (`Lib/SegmentRun/JTowerSound/W2Good.lean`, draft): `batchClaim`, `BatchGood` (W2 rung's `Good`: `Close` and the
  batch's row-major claim true of the decoding), `w2BatchOf` (the tower's W2 batch: source split, `srcEval`,
  `decodeTower`, `bindBlock`, `first.replay`), `towerStep_w2`, **`W2GoodB`** (export for the constructor:
  `bi.W2Good := W2GoodB key domain jp A U enc e rowOf colOf Vw2`), `evLaterW2` (accept, the W2 batch not
  `BatchGood`, the later chain accepts from it: B7's event), `evLater_sub_w2`, `hLater_of_w2`; witness
  `batchGood_zero`, fixture `batchGood_fail`.
* B3 finding (for the plan): the run's cuts (`cutsOf` = `cuts3 (absOfC (chainEncB ..))` at the BYTE roots of
  `rootsOf`) and the first rung's extraction lemmas (`firstA/H_auth_eq_extracted`: `cutAt absOf' (rA ..)` with a
  `Dig`-valued `absOf'`) use different absorption readers. B3 needs (i) the cut equality between the byte reader at
  `root.toList` and a `Dig` reader at `root` (injectivity of `toList` on digests), and (ii) the A/H row layout
  (A's rows, then H's, padded to `2^kr`, `w2Tab`-style, `0` where no column is extracted). ESTIMATE 300-600.
* B6 revised after Astra's review (log 21:08:05Z): `w2BatchOf` became `w2HandOf`, returning `(b2, w2Root, tail)`
  with `w2Root = (first sc).w2Root fp` of the SAME decoded `(fp, tail)` the verifier uses; `towerStep_w2` and
  `evLaterW2` carry `w2HandOf .. = some (b2, w2Root, tail)` and the later chain's acceptance at that root and tail;
  `Vw2 : List (QB L × Dig) → Dig → R → ι → K` is read at the prover's log and THAT root (for the code: `w2Tab` of
  `w2ColX` at the root). So B7's bound is about the root the verifier actually used.
* 9f0b90d60 committed (B1, B6). Astra review 21:39:35Z: B1/B6 correct; record's `W2GoodB` signature fixed to
  `W2GoodB key domain jp A U enc e rowOf colOf Vw2` (no `hs hL`).

* B3 (`Lib/SegmentRun/JTowerSound/Vx.lean`, commit `1c566cfd9`; gate j7t-g3 PASSED: build 4226 jobs, NONVACUITY OK 35
  owned typed witnesses, AXIOMS OK 760 modules / 32,398 declarations, output SHA-256 `2cfd13bca971...`): the run's
  cuts are the first rung's extraction cuts (`cutAt_congr`, `absDigC`, `absDigC_iff`, `cutO_absOfC`, `cutsOf_a`,
  `cutsOf_h`, `cutsOf_m`); the concrete table `colXR`, `wAH` (A's words then H's: `oldCols`' `srcCol` input), `wX`,
  **`VxJ`**, `UxJ`; outside `EvFirstAH` with reader `absDigC (chainEncB ..)` an accepted A/H column pair is the table's
  column at `(cutsOf .., rootsOf ..)` (`colXR_a_of_auth`, `colXR_h_of_auth`, `wX_of_auth`) and `srcCol`'s folded and U
  values are `binLaterRung`'s `folded ρ (VxJ ..) j` and `UxJ .. j` (`vxJ_folded_of_auth`); `mapM_some_mem`,
  `oldCols_mem`; W2: `xW2J`, **`Vw2J`** (cut at the W2 root's absorb under `absLbl lbl`), `gYlog_vw2J`,
  `vw2J_of_auth`. Witness `JTowerSound.Vx.nonVacuity` (two readers, same nonempty cut; `wAH` order). No new
  probability bound (no failure fixture needed). Name scan: all new; `colX` renamed `colXR` (clash with
  `Link.colX`, `ExtractInstW16.lean`). The gate builds unimported modules, so no root-import commit; at merge add
  `import ZK60Formal.Lib.SegmentRun.JTowerSound.Vx`.
* B5 hinge (same file, commit after `1c566cfd9`; gate j7t-g4 PASSED: NONVACUITY OK 35, AXIOMS OK 760 modules /
  32,402 declarations, output SHA-256 `f0457d929650...`): `vxJ_congr`, **`vxLog`** (the table read from a log: `proverLog A P` cut at the
  roots a statement names), **`vxLog_stable`** (frozen once both roots' absorbs are logged: `hrd₁`'s table part),
  **`vxLog_run`** (on the run's log at the prover's roots, `vxLog = VxJ (cutsOf ..) (rootsOf ..)`).

* B5 assembly (`Lib/SegmentRun/JTowerSound/FirstFS.lean`, session 3, 2026-12-05): `JFam`/`JFamEq` (the step family
  and "frozen on it"); **`jfs_handoff_fam`** (`fs_code_handoff_log_pos_step` with `hst0` asked on the step family
  only: the original asks it for EVERY reading, which a log-read statement cannot meet, since a header naming a root
  never absorbed reads a different table under a longer log; same proof; the original's `hRn₁`/`hRn₂` were unused);
  `JFirst` (configuration with the log-read `datB`, `uB`, `gYP`); `bindSub` (`bindCSub` at `datB P`), `childSub`
  (`rungCSub` at `gYP P`, statement `childX` = the bind's statement and the bind's draws `bindDraws` read by the
  bind's own reader, `none` = a FALSE statement, `child_none_false`); **`hand`** (the hand-off premise PROVED, no
  hypothesis); `rd_bind`, `rd_child`, `st0_child` (the three stability premises from `hdat`: bind data and U row at
  the bind's header frozen on the family, and `hgy`: the W2 message the child's reader reads frozen on the family);
  **`first_fs`**: `prH (bind enters with ¬FirstSrcGood of the log-read data ∧ child alive at the end) ≤
  q·max(εB,εR) + (εB + (kr+3)·εR) + collBound(q+ℓ+1) Dig + collBound(q+ℓ+2) Dig`. Fixtures: `src_false_unit`
  (statement conjunct has a member), `first_fs_J_le` (at J's installed first rung: `≤ (q+kr+4)·2^-106 + 2^-100`),
  `first_fs_J_lt_one` (`< 1` for `q, kr ≤ 2^60`). OPEN: a member of the whole chain event at positive probability
  (needs a concrete chain: B4). Gate j7t-g5 PASSED (build 4227 jobs, NONVACUITY OK 36 owned typed witnesses, AXIOMS
  OK, output SHA-256 `91211efd3cbb...`). Root import to add at merge: `import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstFS`.

* B4 first piece (`Lib/SegmentRun/JTowerSound/FirstData.lean`): `uxLog`, `uxLog_stable`, `datLog`/`uLog` (the log
  table and U row read only when the bind header NAMES both roots; a log-independent zero reading otherwise: the
  partial-header case of Astra's B4 note, log 2026-12-05T01:51:55Z), **`hdat_of_roots`** (`first_fs`'s `hdat` from
  "every named root is absorbed in the logged part"). Also fixed `first_fs_J_le`'s docstring (`q + ℓ + 1 ≤ 2^77`,
  Astra's note). B4 findings for the next session: (i) the run's table (`evFirstSrc`, `cutsOf`) uses the reader
  `absDigC (chainEncB key ..)`; `first_fs`'s log-read table must use the SAME reader (`vxLog_run`), so `hroot` for
  J needs: a std absorb item of the nest chain under the block key whose bytes are the root is read by
  `absDigC (chainEncB key ..)` as that root (`chainEncB.ldec` checks `y.1 = key`, then `decodeLink`; the nest's std
  link is `(k, t.msg d)`, so the item's key must be the block key); (ii) J's `xOf₁` must read the roots only from
  the header's first `s` entries (so a named root is a chain item of the logged chain, `nest_chain_absorb_logged`
  gives a logged query, label reader `absLbl`; relate it to (i)); (iii) Astra's `block_first_le`/`blocks_le`
  (summed per-block FS terms for the 26 /2 towers) can be copied with attribution when the numeric sum is needed.
  Gate j7t-g6 PASSED (build 4228 jobs, output SHA-256 `54a853dce358...`). Root import to add at merge:
  `import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstData`.

* B4 second piece (`Lib/SegmentRun/JTowerSound/FirstNest.lean`, session 4): **`first_fs_nest`**, `first_fs` on J's
  nest chain from the block's start (`nestEncB R key domain ..`) with ALL its chain premises discharged: `hS` by
  **`stepsK_ok`**, `hdat` by **`hdat_nest`** (log table with the RUN's reader `absDigC (chainEncB key ..)`), `hgy` by
  **`hgy_nest`** (W2 message `gYlog (absLbl lbl) ..`). Reader mismatch settled: the nest's items are read WITH their
  keys (**`toTK`**: a `std` absorb's label is prefixed by `keyBytes` of its key; `toTN` forgot it, so a header could
  not tell the block transcript's root absorb from a child's); `nestK_entry_std` (an absorb of 32 bytes under
  `keyBytes k ++ lbl` is the `std` absorb keyed `k`, any label, no rekey premise), `absDigC_nest_std` (the run's
  reader reads that query as the root), `rootIn` (a statement reader taking roots from the header's first `s`
  entries; meets `hroot_nest`'s reading premises `haR`/`hhR` by `rootIn_mem`). `hgy` needed one more fact:
  `cRd_msg_sq` (a completed round's message is an absorb FOLLOWED by a squeeze) and `jfam_msgSq_mem` (on a
  step-family reading such an absorb is in the LOGGED chain: the unlogged step is all absorbs or all squeezes). Astra
  posted a parallel `root_in_log`/`headerItem` (log 02:11:14Z, /private/tmp, not imported or copied): same obligation,
  a projection keeping only reserved-root payloads keyed; `toTK` keys every `std` absorb.
  **New B4 finding (W consistency):** every `new_tagged` transcript restarts its squeeze counter at 0, and the reader
  widths `W : UInt64 → ℕ` are indexed by the counter alone, so the bind's wide round (main transcript clone, counter
  `c_b`) and a child rung round (key `K_open`, small counters) share one `W` with the block header's width-1 squeezes
  at the same counters: the step parse (`tRem`) of J's real chain fails unless the counters are separated. Fix
  (next piece, small): a counter offset per key in `toTK` (`squeeze c` under key `k` read as `squeeze (c + off k)`)
  and a matching `Steps` whose widths read `toTK` (StepsOK needs no counter arithmetic).
  Gate j7t-g7 PASSED (build 4255 jobs, NONVACUITY OK 60 owned typed witnesses, AXIOMS OK 791 modules / 34,085
  declarations, only the three standard axioms; output SHA-256 `b3b35a6c9909...`). Name scan: all 29 names new. Root
  import to add at merge: `import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNest`. Astra's `block_root_positions`
  (log 02:18:30Z: the A/H root reads at offsets 0 and 10 of `jRootOps`' 16-op header) is for the inclusion step; not
  yet copied.

* B4 offsets (same file, commit after `3b85626ab`): `toTK R L off` reads a `std` squeeze at counter `c` under key `k`
  as `squeeze (c + off k)`; **`stepsK`** (the nest's steps with widths `tWd W (toTK ..)`, distinctness as `stepsN`),
  `stepsK_ok`; every lemma above and `first_fs_nest` now take `off` and `stepsK`. `rootIn` renamed `hdrRoot`
  (base-name clash with a structure field in `RunShapeProtocol.lean`). Witness extended: the offsets read two
  transcripts' squeezes at counter `0` as `2^40` and `0`. Gate j7t-g8 PASSED (NONVACUITY OK 60, AXIOMS OK 791
  modules / 34,090 declarations; output SHA-256 `5593912fc534...`). Name scan: `stepsK`, `hdrRoot`, `hdrRoot_mem`,
  `nvOff`, `nvSq` new.

* B4 third and fourth pieces (session 5): **`NestOps.lean`**: `keyT`/`keyE` (a `std` item read as `toTK` reads it),
  `toTK_std`, `liftN` (+ `_cons_fit`, `_append`, `_val`), `fits_sq`; **`runOps_nest`** (a run of operations of a
  transcript keyed `k` from a state that is the nest chain's last digest: its state is the chain's last digest after
  the run's `std` items, and the chain's new entries read through `toTK` are `opTrace` read through `keyE`: the nest
  form of `opTrace_chainFrom`); `stepsK_items_ab/_rk/_sq`, `nHeads`, **`flatMap_nHeads`**, **`nHeads_items`** (the
  step heads `Link.stpHeads` of a run, expanded by `stepsK`, are its items when `Link.StpOK (fun c => W (c + off k))`),
  **`runSteps_nest`** (both: hashing the expanded heads of a `Link.Stp` run IS the executable run, state and trace).
  **`Adapt.lean`**: the adaptive chain prover `adaptOC` (`A`, the start query, then `n` heads each chosen by `nxt` from
  `A`'s output and the chain so far), `chainOCFrom_run`, `adaptHeads`, `adaptFrom`, **`adaptOC_run`**,
  **`adaptOC_bounded`** (`q + (1 + n·w)` queries), **`adaptHeads_next`** (every head is `nxt`'s choice on the chain of
  the heads before it), `adaptHeads_length`. Witnesses `JTowerSound.NestOps.nonVacuity`, `JTowerSound.Adapt.nonVacuity`.
  No new probability bound. Name scan: all 31 names new.
  **Findings for (a)-(b) (next session):**
  (i) **counter of the bind.** The bind draws on the main key at counter `c_b = hdrSq + 3 + |slot squeezes| + (2S + 67)`
  (`JBlockM.lean`: J's root operations squeeze 3 times, `M` `2S + 67`); `hdrSq` is the PROVER's header's squeeze count
  (`JBlockAcc` fixes only the header's length). One counter-indexed `W` serves only one `hdrSq`. Precedent:
  `JBlockM.lean` takes `hsq : ∀ G, JBlockAcc … → Link.sqN (A.run G).1.1 = pr.hdrSq` as a premise; use the same (the
  alternative, a union over `hdrSq ≤ hdrLen`, multiplies the bound by `hdrLen + 1`).
  (ii) **challenge-dependent absorbs.** J's verifier absorbs data it computes from earlier digests: `tgt`
  (`claimBatch` of the bind's draws, `firstStartT`), the fold's final target and the old columns' targets (`blockT3`,
  from the fold point and the positions), and each hand-off's `prev` (`anchorPrev`/`contextPrev`/`firstPrev`: oracle
  values). `first_fs_nest`'s heads are a function of the prover's output, so the prover must be `adaptOC A nxt n`
  (this session) with `nxt o τ` = the verifier's next step head read off `o` and the chain `τ`; its bound is
  `first_fs_nest` at `q + 1 + n·w` queries. The faithfulness proof is an induction with `adaptHeads_next`.
  (iii) **header absorbs shaped like a hand-off.** The header's operations are the prover's: an absorb with a rekey
  label and 32 bytes is decoded by the nest as a hand-off (`NIt.Fits` refuses it as a `std` item), so the chain would
  not be the executable run. Needs a premise like (i) (the header's absorbs are not rekey-shaped; true for the run's
  fixed header) or a check that `R`'s five labels never occur there.
  (iv) **widths.** main key (`off key`): `1` below `c_b`, `|va| + |vh|` at `c_b` (`drawFields`: one squeeze per draw);
  `K_open` (`off (some kOpen)`): anchor and context only absorb, so every `K_open` squeeze is the first rung's: `ε`
  (1), one per fold round (`advance`), `⌈checks/4⌉` for the positions (`idxLoop`: four indices per squeeze), the BAT
  draws; these must be `rungRdCode`'s round widths (`J.R₂`). The prefix through `M` is `JBlockM.lean`'s `vSJ pr o` (a
  `Link.Stp` list with `Link.StpOK pr.W 0`): `runSteps_nest` at `k = key`, `c = 0`, `off key = 0` puts it on the nest
  chain.

  Commit `478e4e828`, gate j7t-g9 PASSED (build 4268 jobs, NONVACUITY OK 73, AXIOMS OK 804 modules / 34,520
  declarations; output SHA-256 `25913ecd5e0e...`). Root imports to add at merge: `...JTowerSound.NestOps`,
  `...JTowerSound.Adapt`. Ruling asked (log 02:50:10Z): `hsq` as a named premise of the tower bound.
* B4 fifth piece (`NestPre.lean`): **`newKeyed_nest`** (the block's start transcript is the nest chain's start
  digest), **`blockRun_nest`** (any run of steps of the block's transcript from its start, hashed as `nHeads key 0 ss`
  expanded by `stepsK`: its state is the chain's last digest and `cChain` is `opTrace` read through `keyE`),
  **`vSJ_nest`** (the same for `JBlockM.lean`'s `vSJ pr o`, under widths with `W (c + off key) = pr.W c`). Witness
  `JTowerSound.NestPre.nonVacuity`. Also `toTK`'s docstring now states the offset (Astra 02:26:33Z). Root import to
  add at merge: `...JTowerSound.NestPre`.

* B4 sixth piece (session 6, `FirstAdapt.lean`; main line merged first at `839c2c4d9`): **`first_fs_adapt`**, the
  first rung's bound on J's nest chain for the ADAPTIVE prover `adaptOC (nestEncB ..) (stepsK ..) A₀ nxt n` (finding
  (ii)): the event's chain is `adaptHeads .. H nxt (A₀.run H) n []`, the bound is `first_fs_nest`'s at `q + (1 + n·w)`
  queries and `ℓ = n·w` (`w` bounds `J.W`). `first_fs_nest` asks `hℓ`/`hhd` for EVERY prover output, so the heads are
  read by the sanitising reader **`adHeads`** (the list if it has at most `n` heads and its first `s` heads have at
  most `s` items, else `[]`; `adHeads_len`, `adHeads_hd`), which returns exactly the adaptive heads on `adaptOC`'s
  output (**`adHeads_run`**) under the named premise `hnx` (`nxt` picks a width-1 head while the chain is shorter
  than `s`: J's header items are absorbs and width-1 squeezes); `adaptHeads_take`/`adaptHeads_hd` (the first `k ≤ s`
  adaptive heads carry exactly `k` items), `flatMap_items_le`, `stepsK_wd_le`. No new probability argument. Witness
  `JTowerSound.FirstAdapt.nonVacuity` (on `Adapt.lean`'s two-head chain `adHeads` returns `[true, true]` with `hnx`
  met at `s = 2`, and `[]` on a three-head output at `n = 2`). Rulings (Neon 02:53:00Z): `hsq` and "header absorbs not
  hand-off-shaped" are NAMED premises of the tower bound (no union over squeeze counts). Commit `c97a7e439`, gate
  j7t-g11 PASSED (4283 jobs, NONVACUITY OK 88, AXIOMS OK 819 modules / 35,028 declarations; output SHA-256
  `e64faadd9899...`); Astra J10 PASS 03:07:44Z.

* B4 seventh piece (session 6, `Widths.lean`, record item 3 (b)): **one width function `wJ`** for J's first-rung
  window: runs from `M`'s counter `cM` = `pr.ns` (M's `1, 2S+2, 64`), the bind's `wT` draws at **`cB = cM + 2S + 67`**,
  a gap run `g`, `kr + 1` width-1 runs (`ε` and the fold rounds of the rung, at offset **`oJ = cB + wT + g`**), the
  positions' `m2` and the BAT's `wB` squeezes; `offJ kOpen oJ` (`oJ` on `K_open`, `0` elsewhere). Lookups `wJ_lt`,
  `wJ_r0/_r1/_r2` (as `JMProf.W` on and below `M`), `wJ_cB`, `wJ_open`, `wJ_pos2`, `wJ_bat`, `wJ_pos`, `wJ_le` (premises
  `hp`: the four widths positive; `h64`: `oJ + kr + 1 + m2 + wB < 2^64`). Step parses: **`stpOK_vSJ_bind(_off)`** (J's
  run through `M`, any absorbs, one run of `wT` squeezes: `blockRun_nest`'s `hok` at `ss = vSJ ++ ab ++ [sq wT]`;
  premises `hsq` (NAMED, Neon 02:53:00Z) and `hsh` as `JBlockM.stpOK_vSJ`), **`stpOK_rung(_off)`** (`rungStps`:
  absorbs, `ε`, `kr` fold rounds `foldStps`, absorbs, `m2` positions, absorbs, `wB` BAT squeezes, under `wJ` at
  `c + oJ`). Facts read off the executable (`B6bFirstExec`, `B6bTowerExec`, `ExecTranscript`): `challengeFp2` is ONE
  squeeze; `advance` is one absorb then one squeeze; `challengeIndices` = `idxLoop` takes `⌈checks/4⌉` squeezes with no
  rejection (fixed count); the BAT's `draws` absorbs its label then `1 + 2·|gens|` squeezes; the anchor and context
  transcripts (key `K_open` too) only absorb. So `m2 = ⌈checks/4⌉`, `wB = 1 + 2·checks`, `wT = |va| + |vh|`. Note for B7:
  `bindBlock` draws on the block transcript ITSELF (not a clone), so the block transcript's later squeezes continue
  from `cB + wT`; the gap run `g` must then be chosen to match the later rungs' first run (or B7 uses its own `W`).
  Witness `JTowerSound.Widths.nonVacuity` (a rung run with `m2 = 2` parses under the fixture's widths, with `m2 = 3`
  it does not). No probability bound. Commit `d65576ada`, gate j7t-g12 PASSED (4284 jobs, NONVACUITY OK 89, AXIOMS OK
  820 modules / 35,085 declarations; output SHA-256 `1c361b9cf035...`).

* B4 eighth piece (session 6, `AdaptEq.lean`): **`adaptHeads_eq`** / **`adaptHeads_eq_nil`**, the converse of
  `adaptHeads_next`: the adaptive heads ARE a list `hs` (at most `n` heads) when `nxt` returns `hs[i]` on the chain of
  `hs`'s first `i` heads (`hpre`) and `none` on the chain of all of them when fewer than `n` heads are used (`hstop`).
  This is the faithfulness step for the inclusion (d): with `hs` the verifier's executable heads (a function of the
  prover's output and the oracle) and `nxt` the verifier's next-item function, `first_fs_adapt`'s chain is the
  executable run's chain. Witness `JTowerSound.AdaptEq.nonVacuity` (on `Adapt.lean`'s chain the conditions hold for
  `[true, true]` at `n = 3` and the heads are that list; `[true]` violates `hstop`). No probability bound. Commit
  `1d8d32a40`, gate j7t-g13 PASSED (4285 jobs, NONVACUITY OK 90, AXIOMS OK 821 modules / 35,090 declarations; output
  SHA-256 `387ae98b2d61...`). Root imports to add at merge: `...JTowerSound.FirstAdapt`, `...JTowerSound.Widths`,
  `...JTowerSound.AdaptEq`. Scope note (Astra 03:03:38Z, closure lane 03:11:15Z): the run chain fixes `first` independent
  of `G` while `firstBlock` takes `H`; the tower bounds are stated per oracle at `firstBlock (liftH G) ..`, so the final
  specialization must pass `first := firstBlock (liftH G) ..` (or the closure lane's OC representation of it).

* B4 ninth and tenth pieces (session 7; main line merged first at `4fc7fc377`). **`NxtDet.lean`** (item 3 (a), the
  generic half of `nxtJ`): a HEAD PROGRAM `hf o τ` (the whole head list the verifier would emit, from the prover's output
  and the digests it reads off the chain so far) gives the next-head function **`nxtOf`** (count the heads the chain
  carries with `headIdx`, unique by **`itemsLen_lt`**: every step has an item; return the following head);
  **`adaptHeads_of_stable`**: the adaptive heads of `nxtOf hf` ARE `hs` when `hf` is PREFIX-STABLE on `hs` (run on the
  chain of `hs`'s first `i` heads it agrees with `hs` on its first `i + 1` heads, every `i ≤ |hs|`), via
  `adaptHeads_eq_nil`; `stable_const`. Witness: a digest-reading program (`nvHf`: second head = first digest) is
  prefix-stable on `[true, false]` and the adaptive heads are that list; `[true, true]` is not prefix-stable.
  **`ChildW.lean`** (item 3 (b')): **`r2w_round`**: `rungRdCode`'s width of round `i ≤ kr + 2` is `wJ … (1 + 2t)` at
  `oJ + rcJ kr m2 i` (the round's first squeeze counter: `ε` 0, fold `j` at `j`, positions `kr + 1`, BAT `kr + 1 + m2`),
  so `wB = 1 + 2t` (`rungRdCode.wB`).
  **GAP FOUND (blocks item 3 (d) as planned, and B7):** `cRdStep` accepts ONE absorb per round (its message); a
  second absorb before the round's squeezes makes the reader `none`. The executable first rung absorbs, between the
  positions and the BAT draws, `blockT3`'s scalar target, two items per opened column and `draws`' BAT label (at least
  two absorbs in round `kr + 2` of `kr + 3`); the later rungs do the same (`laterT3`, `draws`, `B6bTowerExec.replay`).
  **`rdAlive_two_absorbs`** (with `cRd_two_absorbs_none`): a window that continues with two absorbs before its `n`
  rounds are read is NOT alive. So `first_fs`'s child event never contains J's accepting runs, and
  `evFirstSrc ⊆ first_fs_adapt's event ∪ …` is false with the current reader. Fix options (ruling needed, both outside
  or at the edge of this lane): (E) split the child: `rungCSub` rounds `0 … kr + 1` and a one-round BAT sub-protocol
  whose window starts at the BAT label (its message), its statement the rung's post-positions state read from its
  header; the interstitial `blockT3` absorbs then fall where the first reader is frozen and the second has not started
  (existing reader unchanged; needs an RBR split of `rung_rbrWide` and a three-sub-protocol schedule, ESTIMATE
  400-800); (F) generalise `cRdStep` (`ExecComposeFS.lean`, not owned): in a round with `hasMsg i = false`, absorbs
  before its first squeeze are passed over (state unchanged; an absorb then never revives a doomed reading, so
  `rdAlive_step`'s argument is unchanged), BAT round `hasMsg = false`; ESTIMATE 150-400 plus re-checking every
  `cRdStep` user. Witness `JTowerSound.ChildW.nonVacuity` (two-round schedule: "message, squeeze" alive; then an
  interstitial absorb and a message absorb: `none`). Commit `b07b1957a`, gate j7t-g14 PASSED (build 4310 jobs,
  NONVACUITY OK 115 owned typed witnesses, AXIOMS OK 846 modules / 36,010 declarations, standard axioms only; output
  SHA-256 `f350563cf875...`). Name scan: all 21 names new. Root imports to add at merge: `...JTowerSound.NxtDet`,
  `...JTowerSound.ChildW`. Entry posted 03:34:09Z (ruling on (E)/(F) asked; (E) recommended: the list-schedule lift
  `fs_code_chain_sound_sched_log_pos_step` exists, ESTIMATE revised 300-600).
* Fix (E) groundwork (`RbrSplit.lean`): **`rbrWide_take`** (the first `m ≤ n` rounds stay `RbrWide`), `stTail` (the
  tail's state: statement `(x, τ₀)`, doomed only when `τ₀` has `m` rounds and `x`'s state of `τ₀ ++ τ` is doomed),
  `stTail_nil` (the hand-off: the tail's start state is the head's state of its reading), **`rbrWide_tail`** (rounds
  `m … n − 1` are `RbrWide` with widths `w (m + i)`, same error). For the first rung: head = `rungCSub`'s rounds
  `0 … kr + 1` (`m = kr + 2`), tail = the BAT round with the head's reading as statement. Witness
  `JTowerSound.RbrSplit.nonVacuity` (hand-off at `m = 1` holds and is alive; a two-round continuation is doomed).
  Neon ruled (E) 03:35:30Z (do not touch `ExecComposeFS.lean`). Gate j7t-g15 PASSED (build 4311 jobs, NONVACUITY OK
  116, AXIOMS OK 847 modules / 36,019 declarations; output SHA-256 `9a2ead9e5bc5...`). Name scan: 5 names new. Root
  import to add at merge: `...JTowerSound.RbrSplit`.
* Fix (E) step E1 (`Hand3.lean`): `handCs3` (bind released by `handRel` of the rung head, the head by `handRel` of the
  BAT tail, the tail never), `allSt_three`, `sender_frame` (`CodeHandoff.handCs_frame`'s sender argument, the receiver
  released by any `r` failing at its window), **`handCs3_frame`** (premise `c₂.a ≤ c₃.a`), **`jfs_handoff3_fam`**
  (`fs_code_chain_sound_sched_log_pos_step` on `handCs3`, stability on the step family as `jfs_handoff_fam`): for a
  `q`-query prover, `prH (a₃ ≤ |ch| ∧ the three windows at step ends ∧ ¬ c₁'s start claim ∧ c₃ alive at the end) ≤
  q·εmax + Σ nᵢεᵢ + collBound (q + ℓ + 1) D + collBound (q + ℓ + 2) D`. Witness `JTowerSound.Hand3.nonVacuity`
  (windows 1, 2, 3, no rounds, three absorbs: alive with all start claims true; NOT alive with the second's false and
  the third's true). Gate j7t-g16 PASSED (build 4312 jobs, NONVACUITY OK 117, AXIOMS OK, standard axioms only; output SHA-256
  `13e6d0351465...`). Name scan: 7 names new (fixture `nvCs`, not `nvC`: base name used in `Adapt.lean`). Root import to
  add at merge: `...JTowerSound.Hand3`. NEXT: E2 (the BAT tail `c₃` and the head `c₂` with `kr + 2` rounds in `JFirst`), E3.
* Session 8 (main line merged first at `2fab45859`). Fix (E) steps E2 and E3 (`First3.lean`, `Adapt3.lean`).
  Generic split on the code's chain: `headSub c m` (`headSub_rbr` via `rbrWide_take`), `tailR`, `tailSt` (the head's
  step parse, its EXACTLY-`m`-round reading of the tail's header from the head's window, and `c`'s state of that reading
  followed by the tail's rounds; not `RbrSplit.stTail`, which is vacuously true on a reading of the wrong length and so
  cannot give the hand-off), `tailSub` (window `a₃`, never released), **`tailSub_rbr`** (`c`'s error),
  **`tail_hand`** (the tail's start claim makes the head alive on the whole chain: the head's reader is frozen after
  `m` rounds), **`split_alive`** (on `hd ++ es ++ ins ++ bat`, with ANY interstitial entries `ins`, the tail at window
  `|hd ++ es ++ ins|` is alive when `c`'s state of the two readings is: the converse of `rdAlive_two_absorbs`, i.e.
  `blockT3`'s absorbs fall where the head is frozen and the tail has not started). J's first rung: `JFirst.R₂h`
  (`kr + 2` rounds), `JFirst.R₃ labB` (one round, its message the BAT label absorb), `headJ`, `batJ a₃ labB`,
  `batSt_iff`, `childSt_eq`, `rd_head`, `bat_st_eq`, `rd_bat`, `st0_bat`, `jfam_take`; **`JFirst.first_fs3`** (event:
  the bind enters with `¬FirstSrcGood` of the log-read data, three windows at step ends, `rdAlive (batJ ..)` at the
  end; bound `q·max(εB,εR) + (εB + (kr + 3)·εR) + collBound(q+ℓ+1) + collBound(q+ℓ+2)`, `first_fs`'s, unchanged;
  premises as `first_fs` plus `a₂ ≤ a₃`, with `hgy` on the head reader `R₂h`); **`first_fs_nest3`**,
  **`first_fs_adapt3`** (`Adapt3.lean`, the same wrappers as `first_fs_nest`/`first_fs_adapt`). Fixtures:
  `first_fs3_J_lt_one` (the bound at J's installed first rung is below 1); `nvChain_bat_alive` and
  `First3.nonVacuity` (on ChildW's two-round schedule, the J-shaped chain `nvChain` = round 0, an interstitial
  absorb, the BAT label absorb, a squeeze: the tail (window 3) IS alive, the unsplit sub-protocol is NOT; statement
  conjunct member `src_false_unit`); `Adapt3.nonVacuity`. Name scan: all 28 names new (`nvC` renamed `nvC3`: the
  base name is used in `Adapt.lean`). Root imports to add at merge: `...JTowerSound.First3`, `...JTowerSound.Adapt3`.
  Commit `52d171d07`, gate j7t-g17 PASSED (build 4332 jobs, NONVACUITY OK 137 owned typed witnesses, AXIOMS OK 868
  modules / 36,326 declarations, standard axioms only; output SHA-256 `ffda1ab5d146...`); entry posted 04:00:25Z.
  **Window layout read off the executable (`B6bFirstExec.lean`, `B6bTowerExec.draws`), for `nxtJ` and the inclusion:**
  `firstT0` (new_tagged on `kOpen`, absorbs parent, A/H geometry, U-coefficient count, W2 geometry), then
  `firstStartT` (absorbs fold shape, A root, H root, mask root (= H root), target `tgt`, then the mask sum). The bind's
  window `a₁` ends before these. The head window `a₂` is AT the mask-sum absorb (round 0's message, `gM`), so the five
  earlier absorbs sit where the bind is frozen and the head has not started. `ε` is one squeeze. Each fold round is
  `advance` (one absorb, its message, then one squeeze). The positions round is the absorb
  `b6b-bind-w2-before-old-positions` of the W2 root (its message; `hlab`/`hmsg` at `kr + 1`), then `challengeIndices`
  (`m2` squeezes). Then `blockT3` (the scalar target, then per opened column an index absorb and a targets absorb), with
  the head frozen. Then `draws` absorbs its label `b6b-w2-bat-weights` (bytes `scalar,ordered-source-and-u`): this
  absorb's index is `a₃`, and its label (prefixed by `keyBytes (some kOpen)` under `toTK`) is `labB`. Then only
  squeezes (`drawField`, then `drawStep` per column: `1 + 2t`).
  Interface note (bridgeH lane, via Neon): the endpoint's `hFirst`/`hLater` are at
  `fH := fun H src => firstBlock H tags G kOpen nttLog allowZero src (BlockFirstWire.decode H tags G)` with the
  per-block parameters `jcJpH J fH G` (`BridgeH/Run.lean`, branch `claude/lean-j7-fourcut`): the final bounds must
  instantiate at that `fH`.

* Session 9 (main line merged first at `7df36648f`). Record item 3 (a), `nxtJ`, in segment form.
  **`HeadSeg.lean`**: a SEGMENTED head program (`HSeg` = a read length `k` and a function of the first `k` chain
  entries; `segProg ss τ` applies every segment to `τ` cut at its read length), its emitted heads under an oracle
  (**`segHeads`**: each segment reads the chain of the heads before it), **`SegOK`** (each read length is within the
  items of the heads before it), `segHeads_ext`, **`chainTake_pre`**, **`segProg_stable(_gen)`** (prefix-stable on
  `segHeads`), **`adaptHeads_seg`** (the adaptive heads of `nxtOf S (segProg ∘ segs)` ARE `segHeads`, given `SegOK` and
  at most `n` heads). So `nxtJ := nxtOf S (fun o τ => segProg (segsJ o) τ)` and prefix stability needs no per-head
  argument: only `SegOK` for J's segment list. Witness `JTowerSound.HeadSeg.nonVacuity` (`nvSegs`: a constant head,
  then a head equal to the first digest; adaptive heads `[true, false]`; the reading segment placed first violates
  `SegOK`). Commit `b0a770c6c`, gate j7t-g18 PASSED (build 4341 jobs, NONVACUITY OK, AXIOMS OK, standard axioms only;
  output SHA-256 `707c0445aa58...`).
  **`ChainRead.lean`** (values read off the chain, for the reading segments): `digsAt`, `drawRd`, **`drawsRd`**
  (`draw_field` on given squeeze outputs), **`drawFields_trace`** (the executable's draws are `drawsRd` of the squeeze
  outputs `opTrace` records, every oracle), **`snd_of_trace`** (chain entries matching a trace through `keyE` carry
  its digests: with `runSteps_nest`'s second conjunct, the chain's digests ARE the executable's squeeze outputs),
  **`tgtRd`**/**`tgtRd_eq`** (the batched-target reader returns `claimBatch`'s target at the executable's draws), `foldDigs`, **`foldRd`**, **`foldRounds_digs`** (the
  executable fold rounds' point and final target are `foldRd` of their squeeze outputs: `blockT3`'s `ptarget` and point).
  Commit `a9dd562f8`, gate j7t-g19 PASSED (build 4342 jobs, output SHA-256
  `d8c08b839f02...`). Then `idxCnt`, **`idxRd`**, **`idxLoop_digs`** (the executable positions are `idxRd` of the `idxCnt`
  squeeze outputs `opTrace` records), commit `aeb10dc92`, gate j7t-g20 PASSED (build 4342 jobs, NONVACUITY OK,
  AXIOMS OK, standard axioms only; output SHA-256 `5847feb78b55...`). Root imports to add at merge:
  `...JTowerSound.First3`, `...JTowerSound.Adapt3`, `...JTowerSound.HeadSeg`, `...JTowerSound.ChainRead`. Witness `JTowerSound.ChainRead.nonVacuity`. Name scan: `drawsOf` clashes (three export-check files), renamed
  `drawsRd`/`drawRd`; all other names new.
  **J's segment list `segsJ o` (plan, read off the executable, keys and counters as in the window layout above):**
  S1 `nHeads key 0 (vSJ pr o)` (reads nothing); S2 the bind: four absorbs (`b6b-source-bat-a-root`, `-h-root`,
  `-a-values`, `-h-values`) and `sq wT` at counter `cB` (reads nothing: roots and values from `o`); S3 the anchor
  hand-off: `rekey (some kOpen) prevA "b6b-outer-state"` with `prevA = (anchorPrev H kOpen key).state` from the
  WRAPPER's output (two off-chain queries: `newTagged`, the profile-key absorb), then `b6b-outer-counter`
  (`cB + wT`, by `hsq`); S4 the context (`contextPrev`, `b6b-tower-parent`, W3/W4 geometry); S5 `firstT0` (`firstPrev`,
  `b6b-native-rung-parent`, four geometry absorbs); S6 `firstStartT`'s fold shape and three roots (reads nothing); S7
  the target absorb `[tgtRd …]` (READS the bind's draw run: `k = ` the items through S2); S8 the mask sum, `ε`
  (`sq 1`), the `kr` fold rounds (`advance`: absorb, `sq 1`), the W2 root absorb, the positions (`sq m2`); S9
  `blockT3` (READS the chain through S8: `ε`, the fold challenges, the positions; has `foldRounds_digs` and `idxLoop_digs`; still
  needs `foldDigs` = the chain's fold squeeze digests (every second entry of the rounds' trace), and `gens` from `srcCol` without the Merkle checks, which only gate
  acceptance); S10 the BAT label absorb and `sq (1 + 2t)`. Then: `SegOK` (item counts of S1..S8 from `stepsK`
  widths), the chain = executable trace per segment (`runSteps_nest`, `firstT0_chain`, `context_chain`,
  `handoff_chain`, `tgtRd_eq`), and `hnx` (S1's header items have width 1).

* Session 10 (main line merged first at `e8ca46b00`). **Rulings (b) then (b') on `wAH`** (closure lane findings,
  Neon 04:21:00Z and 04:30:00Z): `22dbdd0f4` (A's words kept when H's column is missing; gate j7t-g21 PASSED,
  `4a2ff39c9de7...`), then `6b249dca2`: `wAH nA` normalizes A's words to exactly `nA` lanes (`(a ++ replicate nA 0).take
  nA`, then H's), so `VxJ`'s A rows read the A cut alone at every oracle and position; `auth_words_len` (an accepted
  column has `s.lanes` words) closes `wX_of_auth` at `nA := sA.lanes`. One argument `nA` (before `dA`) was unavoidably
  added to `wX`, `VxJ`, `UxJ`, `vxLog`, `uxLog`, `datLog`, `uLog` and their call sites (the export is now `Vx := VxJ tags
  L h64 nA dA dH pos kr rows`, `nA = G.a.lanes = G.a.rows`); reported to Neon for confirmation.
  **Items 1-2 DONE (`SegJ.lean`, `91d67d183`, gate j7t-g22 PASSED `e94de9c16883...`):** `JSegP` (fixed parameters),
  `JHd` (the wrapper prover's output: header `jo`, roots, values `va`/`vh`, `prevA`/`prevC`/`prevF`, claims `src`,
  decoded rung), `segsJ` in THREE segments (segment 1 reads nothing: S1-S6; segment 2 reads through segment 1: the
  target `tgtJ`, mask sum, `ε`, fold rounds, W2 root, positions; segment 3 reads through segment 2: `blockT3`'s absorbs
  from `ptJ`/`posJ`/`gensJ`, BAT label, `sq wB`), item counts `len_seg1` (`n1J`), `len_seg2` (`n2J`), **`segOK_J`**
  (every oracle), **`adaptHeads_J`**. Witness `JTowerSound.SegJ.nonVacuity`.
  **Item 3 parts 1-2:** `SegRun.lean` (`39a90cff5`, gate j7t-g23 PASSED `0adc789c01e4...`): `rk_run`, `seg1Tr`,
  **`seg1_state`** (segment 1's last digest is the first rung's state after `firstStartT`'s four absorbs; the block
  part's trace is the block run's). `SegRead.lean` (`0b0fbc097`, gate j7t-g24): `digs_bind` (segment 1's chain carries
  the bind's draw outputs at `i0J … i0J + wT`), **`tgtJ_seg1`** (segment 2's target is `claimBatch`'s at the
  executable's draws); gate j7t-g24 PASSED (`50957b9c06a4...`). `b5f4e558c` adds `seg1Tr_key`, `seg1Tr_counter`,
  **`seg2_state`** (segment 2 continues the executable run from `seg1Tr`: state and trace, `runSteps_nest`); gate
  j7t-g25 PASSED (`50444aec5510...`). Root imports to add at merge: `...JTowerSound.HeadSeg`, `...ChainRead`, `...SegJ`, `...SegRun`,
  `...SegRead`.
  **Design note for item 5 (reported):** `va`, `vh` and `src` come from the slot loop's claims, which depend on the slot
  challenges: the wrapper prover must compute them by replaying the verifier with queries (`JRunHdr.jOpsOC` is the
  building block; its queries add to `q`), or a further reading segment must read them off the chain.

* Session 11 (main line merged first at `054c313a9`; `claude/lean-j7-fourcut` merged at `c3ee7d32e` before 3f, clean).
  **Item 3c (`SegExec.lean`, `0900eaff7`, gate j7t-g26 PASSED `9ee5ff7c737a...`):** `foldRounds_tr`, `idxLoop_tr`,
  `challengeIndices_tr`, **`firstStart_seg`** (`firstStartT` after `firstT0` IS `seg1Tr` with `cF = newTagged
  firstOpeningProfile K_open`, then the target and mask-sum absorbs), `ops_s2`, **`exec_seg2`** (the executable after
  segment 1 is `runOps` of `s2 P o tgt`, given `m2 = idxCnt checks checks`), **`exec_seg2_chain`**.
  **Item 3d (`SegPt.lean`, `e4b8d23be`, gate j7t-g27 PASSED `318e4fb8b4d2...`):** `trace_s2`, `foldTr_odd`,
  `range_filterMap`, `mapM_mono`, **`oldCols_gens`**, **`readers_dig`**, **`readers_seg2`** (on the chain of segments
  1-2 at the executable's target: `epsJ`, `tgtJ`, `ptJ`, `posJ`, `gensJ` are the executable's), `gensJ_eq`, `tgtJ_append`.
  **Item 3e (`SegBat.lean`, `a459e34a6`, gate j7t-g28 PASSED `4c20803db273...`):** `blockT3_ops`, `draws_tr`
  (`TowerExec.foldl_drawStep_none` reused), `stpsSq_s2`, `seg2Tr_key/counter`, **`exec_seg3`**, **`seg3_chain`** (the
  executable's final first-rung transcript is the chain after segment 3, read off the chain). Segments 1-3 are now the
  executable window end to end.
  **Item 3f (`Wrap.lean`, `2342738ff`, gate j7t-g29):** `wrapG` (run `A`; block transcript `jcNewOC` + header
  `jcOpsN hdrLen`; source part `srcOC`; `anchorPre` by 2 queries, `prevC`, `prevF` by 1 each; rung `rungOC`),
  **`wrapG_run`** (`= jhdG G (A.run G)` when the header has `≤ hdrLen` operations), `wrapB hdrLen qs qr = 1 + hdrLen + qs
  + 4 + qr`, **`wrapG_bounded`** (`q + wrapB`); installed: `srcI` = closure's `jcSrcOC` (`16 + jcSlotsB (J j).P 0 (nB
  j)`), `rungI` = `jcDecTowerOC` at `F.dec` (`F : FirstOC`, budget `F.qd`; `rungI_run`), **`wrapJ`**, `wrapJ_run`,
  **`wrapJ_bounded`**. Note for (d): `jhdG`'s `va/vh/src` are `jcSrcOC`'s run; identify them with the executable's
  `jSourceClaims` of the slot loop by the closure lane's `jcSlotsLoopOC_run` (as in `SrcRep.jcSrcRep`), and `prevA` with
  `bindBlock`'s anchor needs `outer.key = some pk`. Tie finding (closure 04:54:04Z, option (a) per-role GF decoding)
  awaits Neon; impact reported (JTowerSound.lean's `CsTie`/`evFirstSrc` only).
  **Item 5, first part (`SegBind.lean`, `e8e645fe6`, gate j7t-g30 PASSED `de0a97dc3a3f...`):** `drawFields_tr`, `anchorPre_key/counter`,
  `bind_ab`, **`bind_blk`** (an accepting `bindBlock` on the block transcript after `vSJ` has transcript `blkTr` and
  draws `drawFields` after the four absorbs, `wT = |va| + |vh|`), **`bind_parent`** (its parent is `ancTr`'s state at
  `cA := anchorPre K_open pk`, block key `some pk`, named premise `hsq`: `blkTr`'s counter is `cnt`), **`context_ctx`**
  (`context` at that parent is `ctxTr`'s state at `cC := newTagged "b6b-native-tower-plan" K_open`). With
  `firstStart_seg` (`cF := newTagged firstOpeningProfile K_open`), the three `prev` digests of `wrapJ` (`jhdG`) are
  exactly the states `seg1_state` asks for (`hpA/hpC/hpF` hold by `rfl` at `liftH G`).

* Session 12. **Ruling (a) on the tie (Neon 05:05:00Z) DONE (`RoleTie.lean`, `aa339673b`, gate j7t-g31 PASSED, 4365
  jobs, NONVACUITY OK 170, AXIOMS OK 901 modules / 37,136 declarations; output SHA-256 `451f3948794f...`):** `roleDec`
  (A rows = `liftWord K` of the GF decoding of the A table, the rest of the H table's), `CsTieR`/`tieCsXR` (the new
  constructor for the closure lane's `bi.csX`; old `CsTie`/`tieCsX` kept, `AHJ4.lean` reads them), `ExtCode` (code-only
  premise: `encK ∘ liftWord = liftWord ∘ encG`, injective, `MinDist d`, `2e < d`), `RoleSplit`, **`decodeRows_role`**
  (joint `K` Close ⇒ the joint `K` decoding IS the per-role GF decoding), `not_src_of_not_towerR`, `evFirst_sub_srcR`,
  `hFirst_of_srcR`, `hFirst_all_of_srcR`; J: `isAJ`, `VxAJ` (A cut and root only, by definition), `VxHJ`,
  `vxJ_lift`, `vxJ_roleSplit`, **`hFirst_of_srcJ`**. Entry 05:15:37Z. Neon 05:16:00Z: the closure lane writes a
  generic SHARP FS lift (charge only the adversary's queries plus the sub-protocol's own squeezes); keep every first-rung
  error symbolic in the query count and apply that lemma to `first_fs_adapt3`'s chain in a new file when it lands.
  **Item 4 (`XOf.lean`, `d2b4eaf0a`, gate j7t-g32):** `SxJ`, **`xOfJ key labA labH s cl`** (roots by `hdrRoot` from
  the header's first `s` entries, claims by a reader `cl`), `aRJ`/`hRJ`, **`haR_xOfJ`/`hhR_xOfJ`** (`first_fs_adapt3`'s
  `haR`/`hhR` proved for every header), `padC`/`padV` (claims padded to the draw count `wT`, `Qc := Fin wT`),
  `firstSrcGood_unpad`, `not_pad_of_not`, `CfJ`/`vfJ`, **`datLog_xOfJ`**, **`not_src_xOfJ`** (the statement conjunct of
  item 6: `evFirstSrc`'s false tower claims of `acc` on `V` give `first_fs_adapt3`'s false bind statement at `xOfJ`
  when `cl hdr = acc`, both roots named, `vxLog .. = V` (on the run `vxLog_run`), `|towerClaims| ≤ wT`).
  **Design note for the claims reader (next session decides):** (R1) `cl` reads the slot loop's claims off the chain
  (segment readers for the header's slot squeezes, as `seg1/seg2`; large: the slot loop is `jcSlotStepX` of its
  draws); (R2, recommended, ~200-400 lines) read the claims from the log instead: the wrapper's output `src`
  (`jcSrcOC`, the slot loop replayed with queries) recovered by `OC.replay` of `A₀` on the log; frozen on the step
  family because `adaptOC` runs `A₀` to completion before any head (`OC.replay_runLog_append`); equal to the
  executable's `acc` by `wrapJ_run` and `jcSlotsLoopOC_run`. R2 needs a variant of `datLog`/`hdat_nest`/
  `first_fs_nest3`/`first_fs_adapt3` with log-read `Cf`/`vf` (new files; the existing ones are untouched).

* Session 13 (main line already contained). **FINDING on R2 (entry 05:26:19Z, Neon had approved R2 at 05:25:00Z):**
  R2's log-read claims (`(A₀.replay P).map src`) cannot meet `first_fs_adapt3`'s freeze premise `hdat`: `JFamEq`
  (`FirstFS.lean:75`) quantifies over EVERY log `P` holding the chain's first `s` queries and every extension `P'`;
  `P` need not contain `A₀`'s completed run (the block prover `A` inside `A₀` can query the header chain and the bind's
  draws first), so the replay gives the default on `P` and the real `src` on `P'`. The claims ARE fixed by the
  header's answers when the draws are first queried (the slot loop's operations `jRootOps ++ fullOps` are chain items
  inside `vSJ`, `JBlockM.lean:143`), but a replay of `A₀` cannot see them. Session 12's "frozen because `adaptOC` runs
  `A₀` first" holds only for the honest order. Options sent: **(A, recommended)** a choice reader `cl hdr :=` the
  claims of any `(o, G)` whose J head-chain reading is `hdr` (`Classical.choose`, `{}` if none): it reads the header
  only, so `first_fs_adapt3` and `xOfJ` apply unchanged; on the run it equals the executable's `acc` given (i) parse
  uniqueness (equal `vSJ` op lists give equal header ops, core roots and slot proofs: every `SlotProof` field is
  absorbed, `Fp.toBytes = le64 v` is injective without canonicity, labels separate slots from `M`: a slot is
  `squeeze^{draws j}` then `pb-slot`, `M` is one squeeze then `mask-q`) and (ii) the source part's queries are the
  header chain's queries (`OC.runLog_eq_of_agree` on `jcSrcOC`/`jcSlotsLoopOC_run`, or the W16R2 `slotsLoop` that
  `JAccW` uses); ESTIMATE 800-1200 lines; (B) a weaker freeze premise (assumption on the adversary's query order, not
  recommended); (C) segment readers of the slot loop (larger than (A)). Awaiting Neon's ruling; (A) proceeds unless
  Neon objects. Note: a "worst-case choice" reader (prefer false claims among consistent outputs) does NOT work: the
  child's statement uses `datB`'s coefficient tables `C` (`childG`), and the BAT's alive-ness on the real run needs
  the real claims' terms, so the reader must return exactly the executable's `acc`.
  **Item 5 DONE (`WinExec.lean`, `0318e3e43`, gate j7t-g33 PASSED, 4367 jobs, NONVACUITY OK 172, AXIOMS OK 903
  modules / 37,170 declarations; output SHA-256 `889f0df585ab...`):** `mapM_some_length`, `oldCols_length`,
  `firstBatchW_draws`, `WinC` (`seg3_chain`'s conclusion as a predicate), **`win_exec`**: on `towerVerify (liftH G)
  tags C (firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src expand) outer o.aRoot o.hRoot o.va o.vh bytes = some
  t'` (the bridgeH `fH` form) every executable value of the window exists (bind draws, `claimBatch` target, `ε`, fold
  rounds, positions, old-column pairs, BAT draws) and `WinC` holds at `cA := anchorPre K_open pk`, `cC :=
  new_tagged("b6b-native-tower-plan", K_open)`. Named premises: `hsq`, `hdec`, `hpA/hpC/hpF` (`rfl` on `wrapJ`),
  `hm2`, `hwB`, the profile's widths/fits. Entry 05:32:14Z. Root import to add: `...JTowerSound.WinExec`.
  **Option (A), piece A1 DONE (`SlotParse.lean`, `8039b95e4`, gate j7t-g34 PASSED, 4368 jobs, NONVACUITY OK 173, AXIOMS OK 904 modules / 37,183 declarations; output SHA-256 `c26d9eb680a4...`):** `le64_inj`, `fp2Bytes_length`,
  `fp2Bytes_inj` (no canonicity: `Fp.toBytes = le64 v`), `fp2s_inj`, `scOps_term_inj` (rounds then `pb-term` parse
  uniquely), `MHead` (`M` starts with one squeeze then `mask-q`), `slot_ne_mhead`, **`fullOps_inj`** (slot operations
  followed by `M`'s determine the slot proofs and `M`'s operations). Root import to add: `...JTowerSound.SlotParse`.
  The closure lane's sharp FS lift is designed (log 05:35:02Z: `chain_sound_wide_seq_sharp`, charge `q'` = prover
  queries whose traced-back chain reaches the window start `s`), not yet code.

* Session 14 (main line merged at the first commit boundary: 48969c6e1, clean, additions only). **Claims reader option
  (A), pieces A1b-A4 DONE** (three new files, no existing file touched; no new premise anywhere):
  `HdrParse.lean` (A1b + A2): `jRootOps_cancel`, `jRootOps_parts`, `mHead_mStps`, `mHead_append`, **`allOpsM_prefix`**
  (one output's operations through `M`'s end followed by any `Z` are another's, headers of equal length: equal
  headers, root operations, slot proofs); `opOfT`, `opTrace_ops`, `keyT_inj`, `keyE_inj`, `map_prefix_of_inj`,
  **`opTrace_prefix`**, `ab_step`/`sq_step` (equal trace entries from two transcripts of equal key and counter give
  equal transcripts), **`ops_same`**, **`ops_start`** (the start state is not a chain entry; after one operation the
  runs coincide). `TrAgree.lean` (A3, by the executable's own structure, no OC model): `runOps_agree`, `cvec_agree`,
  `scLoop_agree`, `scVerify_agree`, `scLoop_ok_tr`/`scVerify_ok_tr`/`slotStep_ok_tr` (accepting runs leave `runOps`
  of their operations, NO degree premise), **`slotStep_agree`** (through the closure lane's `jcSlotStep_eq`),
  **`slotsLoop_agree`**, **`accW_eq`** (two `JAccW` with equal header/root ops/slots, runs equal after the header and
  `absorb_source(A)`/`M`, traces equal from there through the slots: equal accumulators). `ClaimsRd.lean` (A4):
  `rdJ pr key domain off G o` (the trace of `stpsOps (vSJ pr o)` from the keyed start, through `keyE`), `rdJ_prefix`
  (prefix of the reading of `vSJ ++ Y`, e.g. through the bind), `ConsJ`, **`acc_eq_of_rd_prefix`**,
  **`consJ_acc_eq`** (uniqueness), **`clJ`** (choice; `{}` if none; reads the header only) and **`clJ_run`**:
  `JAccW key domain J k hdrLen G o bga rs acc → rdJ pr key domain off G o <+: hdr → clJ pr key domain off k hdrLen hdr
  = acc`; `not_consJ_nil`, `clJ_nil`. Witnesses: `HdrParse.nonVacuity`, `TrAgree.nonVacuity` (`slotsLoop_agree` at
  `oneSlotP` with no slots), `ClaimsRd.nonVacuity` (at the closure lane's `BlkRep.ncJP` with profile `crPr`: the empty
  header has no consistent triple, `clJ` returns `{}`). Gate j7t-g35 PASSED (4394 jobs, NONVACUITY OK 199, AXIOMS
  OK 930 modules / 37,539 declarations, advisory skipped; output SHA-256 `24c23825c734...`). Name scan: 41 new names,
  each once in the tree (`ncPr` clashed with `BridgeH/BlkM.lean` and was renamed `crPr` before the gate).
  Root imports to add: `...JTowerSound.HdrParse`, `...JTowerSound.TrAgree`, `...JTowerSound.ClaimsRd` (plus the
  pending `.WinExec`, `.SlotParse`). The A1b draft `A1b_draft.lean.txt` in this folder is superseded by `HdrParse`.
  **Item 6 preparation, the roots by position (`PosRd.lean`, gate j7t-g36 PASSED: 4395 jobs, NONVACUITY OK 200, AXIOMS OK 931 modules / 37,562
  declarations; output SHA-256 `a7e160aac64a...`; 20 new names once each):** in `JAccW` the header ops `o.1.1` are
  the prover's output (only their count is fixed), so `xOfJ`'s `hdrRoot` (the FIRST 32-byte absorb under the root's
  label in the first `s` entries) could read a header absorb instead of the root. `posRoot k lbl i hdr` reads the
  entry at a fixed position: `posRoot_mem` (among the first `s` entries when `i < s`), `posRoot_of_get`,
  `opTrace_get_absorb`, `rdJ_get`, **`rdJ_aRoot`** / **`rdJ_hRoot`** (the reading's entries `|hdr ops|` and
  `|hdr ops| + 10` absorb the output's roots), `get_of_prefix`, **`posRoot_A`** / **`posRoot_H`** (on every header of
  which an acceptance's reading is a prefix the reader returns `o.2.aRoot` / `o.2.hRoot`, no condition on the header),
  `xOfJP` (positional roots, claims by a reader), **`haR_xOfJP`**/**`hhR_xOfJP`** (`first_fs_adapt3`'s premises for every
  header, given both positions `< s`), `datLog_xOfJP`, **`not_src_xOfJP`**. Item 6 uses `xOfJP key labA labH hdrLen
  (hdrLen + 10) (clJ ..)` (`hdrLen + 10 < s` needed; `s` is J's header window). Witness `PosRd.nonVacuity`.
  Root import to add: `...JTowerSound.PosRd`.

* Session 15 (main line merged at the first boundary: 1d417a255, clean). Neon's ruling 06:01:00Z read: option (B),
  run-level Fiat-Shamir; the constant term stays symbolic pending Victor. **Item 6, statement conjunct DONE** (two new
  files, no existing file touched):
  **FINDING (closed here without a premise):** at the bridgeH interface the block parameters are `jcJpH J fH G = { J
  with first := fH (liftH G) }`, so `ClaimsRd.clJ` (consistency through `JAccW` at ONE `J`, whose tower conjunct reads
  `first`) would make `first_fs_adapt3`'s reader `J.xOf₁` depend on the oracle. `StmtJ.lean`: `JAccC` (header length,
  LogUp challenges, slot loop: nothing that reads `first`), `jAccC_of_W` (any `f`), `accC_eq` (`accW_eq`'s proof,
  which reads only the core), `accC_eq_of_rd_prefix`, `ConsC`, `consC_acc_eq`, **`clJC`**, **`clJC_run`** (returns the
  executable's accumulator on an acceptance at EVERY first rung), `not_consC_nil`, `clJC_nil`; `prefix_take_of_le`,
  **`rdJ_cChain_take`** (with `RunChainCover.cChain_prefix`, reused, not duplicated), **`log_pre`** (the step run of
  the adaptive prover of `A.bind k` logs `A`'s log first; `wrapG A ..` is `A.bind _`), **`stmt_J`**.
  `InclJ.lean`: **`evFirst_atG_src`** (the endpoint's event at `(jcAt4H bi fH G).atG .. G`, under `CsTieR` of
  `bi.csX4` at every fourth cut and root bytes, gives `JAccW` at `{ bi.jp with first := fH (liftH G) }`, the W2 event
  and the source statement false of `VxJ (cutsOf ..) (rootsOf ..)`), `seg1_split`, **`heads_seg1`** (adaptive heads
  = segment 1's block-run heads `++ r`), **`stmt_adapt`** (the statement conjunct of `first_fs_adapt3`'s event for the
  adaptive prover of `A.bind kk`, chain of `adaptHeads`, log of the step run, reader `xOfJP key labA labH hdrLen
  (hdrLen + 10) (clJC ..)`). Named premises of `stmt_adapt`: `hl`/`hok` (head count and `SegOK`, from `segOK_J`'s fit
  facts), `h1ok`/`h1fit` (segment 1's block-run widths and fits), `ha` (`a₁` covers J's operations through `M`),
  `hn` (the tower's claims fit `wT`), `hkey : P.key = key`, `ho`/`hjo` (the wrapper's run carries `A.run G`:
  `wrapJ_run`). Note for the tie: the closure lane's `jcCsAHR` (FourCut/D4R.lean:249) ignores the fourth cut and is
  `tieCsXR .. RD.isA RD.encG RD.e RD.VA RD.VH`, so `evFirst_atG_src`'s `htie` is `tieCsXR_tie` when `RD.isA = isAJ kr
  nA`, `RD.VA = VxAJ ..`, `RD.VH = VxHJ ..` and `withIO4` keeps `.a`/`.h` (to confirm with that lane).
  Witnesses: `StmtJ.nonVacuity` (no core-consistent triple for the empty header at `ncJP`/`crPr`; `clJC` returns
  `{}`), `InclJ.nonVacuity` (`seg1_split` at `SegJ`'s fixture). Name scan: 18 new names, each once in the tree
  (`cChain_prefix` clashed with `RunChainCover.lean:52` and was dropped for the existing lemma before the gate).
  Root imports to add: `...JTowerSound.StmtJ`, `...JTowerSound.InclJ` (plus pending `.SlotParse`, `.HdrParse`,
  `.TrAgree`, `.ClaimsRd`, `.PosRd`). Gate j7t-g37 PASSED (4406 jobs, NONVACUITY OK 211, AXIOMS OK 942 modules /
  37,745 declarations, advisory skipped; output SHA-256 `7b54b9286dc4...`).

**Session 15 NEXT, in order:** (1) item 6, the CHAIN conjuncts of `first_fs_adapt3`'s event on the endpoint's
event (the statement conjunct is `stmt_adapt`): (a) discharge `hl`/`hok` at `o := jhdG .. (A.run G)` from
`segOK_J` (fits: header ops have `op.len ≤ L` by `JBlockAcc`; the fixed labels and digests fit at `L`), `n ≥
|segHeads|`; (b) `tRem J.W (chain.take a₁) = some 0` with `a₁ = i0J + wT` (bind end), `a₂` (after `firstStartT`,
`n1J`), `a₃` (the BAT label absorb, `n1J + n2J + |t3Stps|`), `a₃ ≤ |chain|`, from `seg1_state`, `seg2_state`,
`exec_seg2_chain`, `seg3_chain` and `win_exec`'s `WinC` (the chain IS the executable window); (c) `rdAlive` of the BAT
on the executable's accepting BAT run, with `EvFirstAH` (opened columns = extracted table) and the W2 extraction
event; (d) the endpoint theorem `prH (fun G => evFirst .. ((jcAt4H (bi k) fH G).atG ..) G) ≤ first_fs_adapt3's bound
(symbolic in q) + prH EvFirstAH + prH W2-extraction` from `evFirst_atG_src`, `stmt_adapt`, (a)-(c), `wrapJ_run`,
`wrapJ_bounded`; s is J's header window with the named numeric premise `hdrLen + 10 < s < a₁`. (2) item 7; (3) B7,
B8; (4) apply Neon's ruling (B) (run-level FS) to the first rung's query accounting when the closure lane's run-level
theorem exists.

* Session 16 (main line merged at the first boundary: bc075ba15, clean). Coordinator notes read: the per-role tie at
  every fourth cut is `D4R.jcCsTieR_at` with `hcs := jcBi4R_hcs` (closure lane, no new lemma); ruling (B)'s design
  note (closure log 06:19:20Z): the tower lane supplies the first/later rungs' WINDOW CORES (the chain of
  `first_fs_adapt3`/`first_fs_nest3` before the FS lift: doomed predicate, per-round errors), not a q-charged bound;
  B7 moved to the "J7 later rungs" sub-lane (wt-lean-j7f, `Later*.lean`): this lane does not start B7.
  **Item 6 chain part (a) DONE: `FitJ.lean`** (gate j7t-g38): every fit and width premise of `segOK_J`,
  `adaptHeads_J`, `stmt_adapt`, `win_exec` at the installed `R := rekeyR`, `W := wJ ..`, `off := offJ ..`,
  `2^20 ≤ L < 2^64`: generic `fits_opItems`, `fits_stps`, `stpOK_left`, `stpOK_right`; labels `rekey_len`,
  `blkLbl_rk`, `jStrs_ok` (`decide +kernel`, no axiom), `vSJ_lbl`; `vSJ_fit_acc` (the run through `M` fits, from
  `JAccW` and a core of the shape); `h1fit_J`, `rk_fits`, `hcnt_J`, `hctx_J`, `hgeo_J`, `h2fit_J`, `h3fit_J`;
  `rung_s2_s3`, `rung_ok`, `h2ok_J`, `h3ok_J`; **`segOK_JI`**; head count **`nJ pr kr wB = aM + 2kr + wB + 31`,
  `hl_J`**. Named premises: `hhdr` (header absorbs not hand-off-shaped, ruling 02:53:00Z), `hv15` (`|va|+|vh| ≤
  2^15`), `hkr` (decoded rung has `kr` fold rounds), `hwB` (`wB = 1 + 2|cols|`), `hsq`, `hsh` (follows from
  `Link.slots_shape`), `hk` (block key ≠ `K_open`).
  **Item 6 chain part (b) DONE except `hc`: `CutJ.lean`** (gate j7t-g39): `tRem_cut` (a cut at a head prefix's item
  count parses as whole steps, from `tRem_steps`), `cChain_length`, `stpHeads_append`, `nHeads_append`; **`tRem_a1`**
  (`a₁ = i0J + wT`), `segHeads_J3` (J's segment heads written out), **`tRem_a2`** (`a₂ = n1J`), **`tRem_a3`**
  (`a₃ = n1J + n2J + (1 + 2c)` and `a₃ ≤ |chain|`), with `hc : |gensJ τ₃| = c` at segment 3's read `τ₃`.
  **Session 16 NEXT:** (b') `hc` at `c = |cols|` on acceptance: `win_exec` gives the executable's `gens` with
  `oldCols .. = some gens` (and `|gens| = min |pos| |cols| = |cols|` by `oldCols_length` and the positions' count
  `hlen` of `firstBlockReplay_eq_some_iff`); `readers_seg2` (SegPt:264) identifies `gensJ` on the chain
  `chainFrom (chainFrom [] seg1-items) seg2-items` at the executable's `tgt` with `gens` (its last conjunct; check);
  `τ₃` is that chain by `chainFrom_append` + `take` of the full length (`n1J + n2J` = items, `len_seg1`/`len_seg2`),
  and segment 2's target `tgtJ (take n1J ..) = tgt` by `tgtJ_seg1`; (c) `rdAlive` of the BAT with `EvFirstAH` and
  the W2 event; (d) the first rung's window core for ruling (B) (the chain of `first_fs_adapt3` before the lift) and
  the q-charged `hFirst` (symbolic), at `n := nJ pr kr wB`, `R := rekeyR`, `W := wJ ..`; (e) item 7; (f) B8.

* Session 17 (main line merged at the first boundary: 5581c47ad, clean). **Item 6 chain part (b') DONE, no new
  premise: `CutAcc.lean`** (gate j7t-g40 PASSED: 4435 jobs, NONVACUITY OK 240, AXIOMS OK 971 modules / 38,637
  declarations, advisory skipped; output SHA-256 `f70a812d2b1c...`): `tau3_eq` (segment 3's read, the chain of
  segments 1 and 2 at the target read off segment 1's chain cut at `n1J + n2J`, IS the chain at the executable's
  target: `tgtJ_seg1`, `chainFrom_append`, `len_seg1`, `len_seg2`); **`gensJ_acc`** (on `win_exec`'s premises,
  `|gensJ τ₃| = |cols|`: `readers_seg2`'s last conjunct, `oldCols_length`, the positions' count of
  `firstBlockReplay_eq_some_iff`); **`tRem_a3_acc`** (`tRem_a3` at `c := |cols|`, the cut `a₃ = n1J + n2J + wB` by
  `hwB`, with `a₃ ≤ |chain|`, at `key0 := P.key`). Witness `CutAcc.nonVacuity`. Root import to add: `.CutAcc` (and
  pending `.FitJ`, `.CutJ`).
  **CORRECTION (found this session, closed without a premise): session 16's `tRem_a1`/`tRem_a2` are at cuts that are
  NOT J's windows.** The bind's reader `bindDraws` reads `cRd J.R₁ (hdr.drop a₁)` (one round of `wT` squeezes), so
  `a₁` is the draws' START `i0J`, not their end `i0J + wT`; the head's reader admits one message absorb before round
  0's squeeze and segment 2 opens with `firstStartT`'s target absorb then the mask-sum absorb (round 0's message), so
  `a₂ = n1J + 1` (session 8's layout: the head window is AT the mask-sum absorb). Both old lemmas stay true (step parses
  at other cuts) and unused. **`CutWin.lean`**: **`tRem_a1J`** (step parse at `a₁ = i0J`: `nHeads_append` after the
  bind's absorbs, `len_ops_bind1`), **`tRem_a2J`** (at `a₂ = n1J + 1`: split of segment 2 after the target absorb,
  `len_seg1`, `len_nHeads_ab`); `a₃ = n1J + n2J + wB` (`tRem_a3_acc`) is the BAT label absorb's index, as designed.
  Witness `CutWin.nonVacuity`. Root import to add: `.CutWin`. Gate j7t-g41 PASSED (4436 jobs, NONVACUITY OK 241,
  AXIOMS OK, advisory skipped; output SHA-256 `fb007e1537b7...`).
  **Item 2 (`rdAlive` of the BAT) analysis.** `rdAlive (batJ a₃ labB P)` on the chain needs (i) the head reader
  `cRd J.R₂h` on `chain.drop a₂` to read `kr + 2` rounds (round 0 = the mask-sum message, `ε`'s squeeze; rounds
  `1..kr` = `advance`'s message + one squeeze; round `kr + 1` = the W2 root message + `m2` squeezes), the `blockT3`
  absorbs ignored (head frozen, tail not started), the tail reading the BAT label message + `1 + 2t` squeezes; and
  (ii) the FINAL rung state `rungSt` at `kr + 3` rounds: `nextVal (ε, ρ, y, J, β) = nextTgt (V, u, ρ, tgt, J, β)` of
  `firstRung` at the child's statement. (ii) splits into: (a) the reading identification (`rungRdCode`'s `eps`,
  `mask`, `rho`, `tgt` (= `foldRounds`' `ptarget` via `rp` = `advance`), `pos`, `beta` = the executable's `ε`,
  `maskSum`, point, `ptarget`, positions, `(sc, a_q, u_q)`, read in `F`); (b) the TARGET side: `draws`' target =
  `nextTgt` outside `EvFirstAH` (`vxJ_folded_of_auth`: `srcCol` = `folded ρ V (J q)`, `U(J q)`); (c) the WEIGHTS
  side: `W2GoodB` gives `batchClaim U b2 (dec Vw2) = b2.target`, and `batchClaim` of `firstBatchW`'s weights must be
  `nextVal` at `y` = the W2 message (`generatorWeights` = `Σ_q a_q·enc(src y)(z_q) + u_q·enc(upart y)(z_q)`,
  `addTerms` of the claim terms × `eq(point)` = `sc·ε·fin ρ (src y)`, `maskTargetAdd` = `sc·uEv ρ (upart y)`): the
  J5 identity, whose `generatorWeights`/`maskTargetAdd` core is the SAME as the later rungs' (`laterWeights`), which
  the later-rungs lane plans to prove; only `addTerms` (the claim terms) is first-rung specific. (c) also fixes how
  `JFirst`'s `enc`, `src`, `upart`, `uw` are instantiated for J (the W2 message layout).
  **Neon ruling 06:53:00Z: option (A)**: state the first rung's end with the later lane's purely algebraic weights
  premise `hW` (as `LaterRung.rung_hand`: receiver claim = `nextVal` on the flattening, for every table); discharge it
  at J's instance with the later lane's shared lemmas (`eqW`, `generatorWeights`, `maskTargetAdd`, to be posted, module
  like `JTowerSound/LaterWeights.lean` on `claude/lean-j7-fourcut`; merge that branch when they land; do not
  duplicate) plus this lane's `addTerms` lemma. NOTE: unlike `rung_hand`, whose receiver's target is the MODEL's
  `nextTgt`, the first rung's receiver is `W2GoodB` at the EXECUTABLE batch `b2`, so the target side (b) below must be
  proved (it is an extraction fact, not algebra).
  **Item 2 part (i) DONE: `RdRounds.lean`, `ReadJ.lean`** (gate j7t-g42 PASSED: 4438 jobs, NONVACUITY OK 243, AXIOMS OK, advisory skipped; output
  SHA-256 `b087e6e86234...`): `rdStps`/`rdOut` (a run of message rounds and
  its reading off entries), **`cRd_rdStps`** (the scheduled reader on the keyed trace of `rdStps rs` reads exactly
  `rdOut rs ..` under `StpOK` and the reader's labels/widths), `rdOut_length`, `rdOut_map_fst`, `absorb_counter`;
  **`chain_acc`** (on acceptance the event's chain IS the chain of the three segments at the executable's target,
  segment 3 at the chain of segments 1-2); `rsH`/`rsB` (the head's `kr + 2` rounds, the BAT round), `s2_rsH`,
  `batStps_rsB`, `rsH_length`, `rdStps_map1`; **`readH`** (from `a₂ = n1 + 1` the head's reader reads exactly `rdOut
  rsH` of the segment-2 entries after the target absorb, then is frozen; premises: the segment-2 trace equation
  (`exec_seg2_chain`'s second conjunct), `StpOK` (`h2ok`), the reader's `n = kr + 2`, messages, labels keyed by
  `K_open`, widths `1`/`m2`, `hkr`); **`readB`** (from `a₃ = n2 + wB` the BAT tail's reader reads exactly `rdOut rsB`;
  premises: segment 3's trace equation (`WinC`'s second conjunct), `t4.counter` (`seg2Tr_counter`), `hwB`, `StpOK`
  (`h3ok`), the tail's message/label/width). Witnesses `RdRounds.nonVacuity`, `ReadJ.nonVacuity`. Root imports to add:
  `.RdRounds`, `.ReadJ`.
  **Session 17 NEXT (item 2, in order):** (a) the reading identification on `ldr (rdOut rsH .. ++ rdOut rsB ..)`
  (`rungRdCode`'s `eps`/`rho`/`pos`/`beta` from the chain digests: `chalTheta p eF (vecOf dg0 1 [halves d])` =
  `(challengeFp2Of d).toK U` by `ExecSumcheckFS.challengeFp2Of_toK` with `eF := Equiv.ofBijective (fp2 U) hbij`;
  positions by `idxCode` vs `challengeIndices`; `beta` by `chalRows (batOrder t)` vs `draws`' `drawField` order;
  `mask` = `gM (dec₂ (fpB [maskSum]))`; `Rd.tgt rp T` = `foldRounds`' `ptarget` with `rp` = `advance`'s round
  polynomial and `T` = `claimBatch`'s target in `K` (`claimBatch_target_toK`)); the digests are the chain's
  (`SegPt.readers_seg2` reads the same positions); (b) the target side: `draws`' target (`b2.target`) = `nextTgt (V,
  u, ρ, tgt, J, β)` outside `EvFirstAH` (`Vx.vxJ_folded_of_auth`, `srcCol` values); (c) the end lemma (as `rung_hand`,
  with `hW`): on `W2GoodB`'s claim for `b2` at the W2 root the reading names, `rdAlive (batJ a₃ labB P)` on the chain
  (`First3.split_alive` with `readH`/`readB`, `tRem_a2J`, `tRem_a3_acc`). Then item 3 (window core; constant cuts on
  acceptance: `i0J`, `n1J`, `n2J`, `wB` fixed by the profile's shape), item 4, item 5.

* Session 18 (main line merged at the first boundary: 9b7a0eaaf, clean; brought `AsmJF`, `LaterBase`, `LaterRung`,
  `LaterStart`; the later lane's shared weights module has NOT landed yet, none of its names posted). **Item 2(a), the
  reading identification on digests, DONE, no new premise: `RdExec.lean`** (gate j7t-g43 PASSED: 4443 jobs, NONVACUITY
  OK 248, AXIOMS OK 979 modules / 38,885 declarations, advisory skipped; output SHA-256 `61e5701fc91c...`):
  `rdOut_trace_cons`, `rdOut_trace_append` (the reading of message rounds off their keyed trace, round by round: each
  round's message and its squeeze outputs), `fRs`/`fRd`/`rdOut_folds` (the fold rounds' reading is their messages with
  `foldDigs`), `hdRd`, **`rdH_exec`** (the head's reading after the target absorb: mask sum with `ε`'s output, fold
  rounds with `foldDigs` from `ε`'s transcript, W2 root with the `m2` outputs `sqDs` after it), **`rdB_exec`** (the
  BAT's reading: label message with the `wB` outputs); the code's reading `rungRdCode gP (Equiv.ofBijective (fp2 U)
  hbij) ..` of `dRd dec (hdRd .. ++ [BAT])`: **`eps_rd`** (`= (challengeFp2Of dε).toK U`), `mask_rd` (`gM (dec m0)`),
  `fents_rd`, **`rho_rd`** (`j < kr`: `(challengeFp2Of ds[j]).toK U`), `rho_rd_ge` (`0` beyond), `rdW2_ent`,
  `rdBat_ent`, `y_rd` (`gY (dec w2)`), **`pos_rd`** (as numbers, `idxOf (2^h) t Dp`), **`beta_rd`** (draw `o` is
  `(challengeFp2Of dB[batOrder t o]).toK U`); the executable side: **`foldRd_point`** (the accepting point is
  `challengeFp2Of` of the fold outputs), `idxCnt_bounds`, **`challengeIndices_idxOf`** (accepting positions are `idxOf`
  of the `idxCnt n n` outputs). Witness `RdExec.nonVacuity`. Root import to add: `.RdExec`.
  **Item 2(a'), the running target, DONE, no new premise: `RdTgt.lean`** (gate j7t-g44 PASSED: 4444 jobs, NONVACUITY OK 249, AXIOMS OK, advisory skipped; output SHA-256
  `881b35b9fb0a...`): J's decoders (`M₂ :=
  List UInt8`, `dec₂ := id`) **`gMJ`** (`(Fp2.fromBytes b).toK U`), **`gRJ`** (the two coefficients, the second off
  bytes `16 …`), `gMJ_fpB`, `gRJ_fpB` (they return canonical absorbed values); `canon_subJ`; **`advStep_toK`** (one
  `advance` step read in `K` is `quadRound`'s evaluation, `hU : U^2 = 7`); **`foldRd_canon`** (accepting fold messages
  are canonical); `qFold` (the `quadRound` fold of the messages at the outputs' `challenge_fp2`s in `K`);
  **`foldRd_toK`** (the accepting final target in `K` is `qFold` from the start); **`tgt_rd`** (the code's running
  target on `hdRd (fpB [m0]) d ..` with J's decoders is `qFold` from `(m0 + ε·T).toK`); **`tgt_exec`** (on the
  accepting `foldRounds` from `maskSum + ε·tgt`, the code's running target at `T := tgt.toK U` on the head's reading
  with `foldDigs` IS `ptarget.toK U`). Witness `RdTgt.nonVacuity`. Root import to add: `.RdTgt`. ReadJ's linter
  warnings (4 unused simp arguments, one no-op `unfold`) and header drift (Neon 07:00:00Z notes) fixed in the same
  commit.
  **Session 18 NEXT (item 2, in order):** (a-iv) the BAT draws vs `draws`' outputs: `beta_rd` gives draw `o` =
  `challengeFp2Of dB[batOrder t o]` with `dB = sqDs H (t.absorb label msg) (1 + 2t)` (`rdB_exec`); the executable's
  `(sc, ps)` are `drawField`s of the same outputs (`SegBat.draws_tr`, `foldl_drawStep_tr`, `ChainRead.drawsRd`,
  `drawFields_trace`): `sc = challengeFp2Of dB[0]`, `ps[q] = (pos q, challengeFp2Of dB[1+2q], challengeFp2Of
  dB[2+2q])`; (a-v) assemble on `firstBlockReplay_eq_some_iff`'s acceptance with `readH`/`readB` and `chain_acc`: the
  decoded reading `dRd id (ptr ++ ρ)` has `eps = eps.toK`, `rho j = point[j].toK` (`foldRd_point`), `pos` = the
  executable positions (`challengeIndices_idxOf`, `pos_rd`; profile shape `domain = 2^h`, `t = checks`, `m2 = idxCnt
  checks checks`), `tgt = ptarget.toK` (`tgt_exec`), `beta` = the draws; (b) `b2.target = nextTgt` outside
  `EvFirstAH` (`Vx.vxJ_folded_of_auth`); (c) the end lemma with `hW` (the later lane's shared weights module has not
  landed); then items 3-5.
  Session 18 closing: `claude/lean-j7-fourcut` merged at 4d0124845 (conflict only in the root's import lines, both
  kept), bringing the later lane's shared `LaterWeights.lean` (`dotK`, `eqP`, `eqW_eqP`, `dotK_generatorWeights`,
  `dotK_maskTargetAdd`, `dotK_addPrefix`, ...) and `LaterNext.lean` (`batchClaim_dotK`, `nextVal_exec`); gate j7t-g45 on
  the merged tree PASSED (4446 jobs, NONVACUITY OK 251, AXIOMS OK, advisory skipped; output SHA-256
  `37eed1271414...`). For (c): `hW` at J's first rung = `batchClaim_dotK` on `b2` + `dotK_generatorWeights` +
  `dotK_maskTargetAdd` + this lane's `addTerms` lemma (`dotK_addPrefix`), with the reading links from `RdExec`/`RdTgt`.
* Session 19 (main line merged at the first boundary: ec0cab618, clean; brought `RunFS`, `PosOC`). **Item 2(a-iv), the
  BAT draws, DONE, no new premise: `BatRd.lean`** (gate j7t-g46 PASSED: 4449 jobs, NONVACUITY OK 254, AXIOMS OK 985
  modules / 39,149 declarations, advisory skipped; output SHA-256 `83680a191d88...`): `psOf` (pairs read off squeeze
  outputs), `tgOf` (the batched target read off them; a `foldl` over `zip gens psOf`, NOT an accumulator recursion:
  the accumulator version's equation lemma hit a kernel deep recursion), `psOf_length`, `psOf_getElem`, `drawField_val`,
  **`foldl_drawStep_rd`**, **`draws_rd`** (scalar = `challengeFp2Of` of output 0 after the label absorb, pairs =
  `psOf` of the outputs from 1, target = `tgOf` of them from `target·scalar`), `betaX` (the executable's draws in the
  code's order), **`beta_draws`** (the code's `beta o` on `hdRd .. ++ [BAT]` IS `(betaX t sc ps o).toK U`). Witness
  `BatRd.nonVacuity`. Root import to add: `.BatRd`.
  **Item 2(a-v), the reading identification assembled, DONE, no new premise: `RdAcc.lean`** (gate j7t-g47 PASSED:
  4450 jobs, NONVACUITY OK 255, AXIOMS OK 986 modules / 39,154 declarations; output SHA-256 `9192b3f95a24...`):
  `firstW` (the BAT's outgoing weights as `firstBatchW` computes them), **`firstBatchW_eq`** (an accepting
  `firstBatchW` IS `⟨nxt.rows, nxt.width, firstW src w ts sc eps point, tg, t5, z⟩` at accepting `draws` and
  `generatorWeights`), **`rd_acc`** (at `domain = 2^h`, `checks = t`, `m2 = idxCnt checks checks`, `t = |gens|`: the
  code's `eps`, `rho j` (`j < kr`), `pos q`, `tgt` at `T := tgt.toK`, `beta o` on the head/BAT reading ARE the
  executable's `eps`, `point[j]`, `pos[q]`, `ptarget`, `betaX`, all in `K`). Witness `RdAcc.nonVacuity`. Root import
  to add: `.RdAcc`.
  **Item 2(b) target side and item 2(c) end lemma on the reading, DONE: `TgtNext.lean`** (gate j7t-g48 PASSED: 4451 jobs, NONVACUITY OK 256, AXIOMS OK, advisory skipped; output
  SHA-256 `1225eb829d38...`):
  `gd0`, **`tgOf_toK`** (`tgOf` in `K` = start + Σ_i draws·values), **`tgt_next`** (on an accepting `draws`, the
  target in `K` IS `G.nextTgt V u ρ (ptarget.toK) J (betaX ..)` for ANY `LaterRung` `G`, given the column links `hF`
  (`folded ρ V (J q)` = column `q`'s `fold`) and `hUu` (`u (J q)` = column `q`'s `U`): the extraction facts outside
  `EvFirstAH`, discharged at J's instance by `Vx.vxJ_folded_of_auth`); **`fin_of_recv`** (the rung's final state
  `rungSt` on a reading of `k + 3` rounds from `hW` (receiver claim = `nextVal` at `fl X`, EVERY table `X`), `hgY`
  (the reading's `y` = `fl Y`), `hrecv` (receiver claim of `Y` = `T2`, the `W2GoodB` claim) and `htgt` (`T2 =
  nextTgt`, from `tgt_next`)). Witness `TgtNext.nonVacuity`. Root import to add: `.TgtNext`.
  **Session 19 NEXT (item 2 assembly at J's instance, in order):** (1) J's `JFirst` instance (none exists yet):
  `p := gP`, `eF := Equiv.ofBijective (fp2 U) hbij`, `gM := gMJ U`, `gR := gRJ U`, `dec₂ := id`, `t := checks`,
  `m2 := idxCnt checks checks`, `h` with `domain = 2^h`, `a₂ := n1J + 1`, `W := wJ ..`, and `datB`/`uB`/`gYP`/`enc`/
  `src`/`upart`/`uw` for J's W2 message layout (`VxJ`/`UxJ` of `Vx.lean`; `firstRung enc e k C θ ..` IS `binLaterRung enc e k
  (firstBatch C θ) ..`, and `vxJ_folded_of_auth` holds for ANY weights `W`, so `hF`/`hUu` of `tgt_next` come from it at
  `W := firstBatch C θ`, `k = point.length = kr`); (2) `hW` at J's first rung: `batchClaim_dotK` on `b2`
  (`firstBatchW_eq`: weights `firstW`), `dotK_append`/`dotK_addPrefix` (split at `width + pads`),
  `dotK_generatorWeights`, `dotK_maskTargetAdd`, and this lane's `addTerms` lemma (planned `dotK_addTerms`: for canonical `w` and terms whose
  amounts are canonical (in `firstW` every amount is a `mul` output), `dotK U (addTerms w ts) y = dotK U w y + Σ_{j <
  |w|} (Σ_{m ∈ ts} (termAmt j m).toK U) · y j`; `addTerms` is `w.zipIdx.map` of a `foldl` of `add (termAmt j m)`, so
  induct on `ts` inside the map with `Fp2.toK_add` and `canon_add`; then `termAmt j m` in `K` = amount · `eqW pt (j −
  column)` on the span by `eqW_eqP`), modelled on the later
  lane's `LaterHw.dotK_outW`/`hW_out` (same switch read-outs `hsrc`, `huw`, `hencS`, `hencU`); (3) the chain end:
  `rdAlive (batJ a₃ labB P)` by `First3.split_alive` with `readH`/`readB` (readings `rdH_exec`/`rdB_exec`, i.e. the
  `hdRd` form of `rd_acc`), `tRem_a2J`, `tRem_a3_acc`, and `fin_of_recv` (`rungSt_fin` at `childSub`'s state with
  `childX` = `some` by the bind's cut `tRem_a1J`); then item 3 (window core, `run_chain_sound_F` per Neon 07:11:30Z),
  item 4, item 5.
* Session 20 (main line merged at the first boundary: 08cbce5bf, clean; brought Batch 14 incl. `LaterHw`, `WinCs`,
  `WinM`, `WinRun`). **Item 2(c) weights side, two pieces DONE, no new premise:**
  `FirstW.lean` (gate j7t-g49 PASSED: 4459 jobs, NONVACUITY OK 264, AXIOMS OK 995 modules / 39,410 declarations,
  advisory skipped; output SHA-256 `0742d6d2716a...`): `termAmt_canon`, `foldl_termAmt_toK`, **`dotK_addTerms`**
  (`dotK (addTerms w ts) y = dotK w y + Σ_{j<|w|} (Σ_m termAmt j m)·y j`), `addTerms_length`, `addTerms_canon`, `amtF`
  (the scaled terms), **`dotK_firstW`** (the first-rung analogue of `dotK_laterWeights`), `firstW_length`,
  `firstW_canon`, `termAmt_toK`. Witness `FirstW.nonVacuity`. Root import to add: `.FirstW`.
  `FirstNext.lean` (gate j7t-g50 PASSED: 4460 jobs, NONVACUITY OK 265, AXIOMS OK 996 modules / 39,429 declarations;
  output SHA-256 `4ad9c313f978...`): `tWt1`/`termWt` (the claim terms' table: row `rowBits kr row`, column `colOf j`,
  `j < width`), `termWt_nil`/`termWt_cons`, **`fin_tWt1`**, `termAmt_amtF_toK`, **`terms_fin`**, **`nextVal_first`**
  (an accepting first rung's `dotK (firstW src w ts sc eps point) y` IS `nextVal ε ρ Y J β` of `binLaterRung enc e kr
  (termWt ts) uw src upart`, with `nextVal_exec`'s reading links), `rowBits_ne`. Witness `FirstNext.nonVacuity`. Root
  import to add: `.FirstNext` (after `.FirstW`).
  Neon's FINDING 2 ruling (07:33Z, option 1: windows at J's steps `pr.W`) read: this lane's window uses `wJ`.
  **Session 20 NEXT (in order):** (1) **the table identity** (reported to Neon with options): `hW` needs J's first-rung
  table `firstBatch (padC (towerC coef P acc) wT) θ` to equal `termWt` of the claim batch's terms `ts` (`claimBatch k
  G.a.width .. [(0, src.a), (G.a.rows, src.h)] ws`). Generic half (no layout): `termAmt` is linear in the amount
  (`claimTerms base w` multiplies amounts by `w`: `termWt (claimTerms base w tms) = w.toK • termWt (raw tms)`),
  `termWt` of `++`/`flatMap` is the sum, so `termWt ts = Σ_i ws_i.toK • termWt (raw base_i terms_i)`; with `θ_q =
  ws_q.toK` (`bindDraws` vs `claimBatch`'s draws) and the zero padding this is `firstBatch C' θ` for `C' q := termWt (raw
  ..)`. Layout half: the closure lane's tie fixes `coef := jcCoefJ U rA rH 14 Q ρA ρH` (`FourCut/AHJ4.lean`: legacy
  claim weights `jcClaimW` through the layout maps `ρA`/`ρH`), so `C' q = towerC jcCoefJ ..` q needs, per claim `z`
  accepted by `siteClaims` (`oneSite`: `splitDyadic` + `termOf` physical row `physical / width`, column `physical %
  width`) or the balance's `dataPart`, `jcCoefOf ρ (jcClaimW ..) z = termWt (raw base (terms z))` as tables: the
  dyadic split identity `eqW (xs.take (log−c)) (i >>> c) · eq(xs.drop (log−c), ·) = eq(xs, i + ·)` summed over the
  chunks, with `ρA`/`ρH` the physical layout `termOf` uses. (2) J's `JFirst` instance (types `F := K`, `Sx := SxJ`,
  `Qc := Fin wT`, `M₂ := List UInt8`, `dec₂ := id`, `enc := encLin pts (coefForm hn)` on `μ := Fin (width + pads)`,
  `src`/`upart`/`uw` reading the W2 cells as `nextVal_first`'s `hsrc`/`huw` need, `datB := datLog .. (CfJ jcCoefJ ..)`,
  `uB := uLog ..`, `gYP` from `Vw2J`); then `hencS`/`hencU` at that `enc` by `encLin_coefForm` + `divK_eq`. (3)
  `rdAlive (batJ ..)` via `split_alive`, `readH`/`readB`, `tRem_a2J`, `tRem_a3_acc`, `fin_of_recv` with `hW` from
  `nextVal_first` + `batchClaim_dotK` + (1), `hF`/`hUu` from `vxJ_folded_of_auth`. (4) item 3 window core at `pr.W`
  (`WinM.lean`'s shape), item 4 fixture, item 5 B8.
* Session 21 (main line merged at the first boundary: 510d625cc, clean; brought `RepOC`, `SigAd`, `WinAg`, `WinF`).
  **Layout check DONE (by reading, no code)**: the closure lane's installed `ρA`/`ρH` (`FourCut/LayJ4.jcLayA`/`jcLayH` =
  `jcLay g base kr Q`: row `jcBits kr (base + φ / 2^20)`, column `φ % 2^20`, `φ = jcPhys g (jcFlat g i s)`) ARE
  `termOf`'s physical layout plus `claimTerms`' row base (A at `0`, H at `A.rows = 36`); virtual mask row `r` goes to
  `messageWords + r` (`oneSite`'s `atRe`, `atRe + 1`). **FINDING (claim alignment)** posted 07:57:48Z; **Neon ruled
  option (a)** (08:0xZ): the per-claim identity under a NAMED premise `hal` (every part of every `towerClaims P acc`
  entry aligned: `log ≥ 14 → offset % 2^14 = 0`; `log < 14 → no row straddle` and the same column key as the claim's
  first part), with MANDATORY discharge at J's installed layout (Lean `decide`/`norm_num` if feasible, else an audited
  concrete check of every installed offset), owned at J's instance assembly; if ANY installed data part is misaligned,
  STOP and escalate to Neon and Victor (protocol/layout finding).
  **J10 catch DONE**: `FirstNext.nextVal_first` takes the generator weights' mask width `(mw : ℕ)` (J's `/2` block tower
  has `maskWords = 13`, U words `15`); commit a5c91cbdc, gate j7t-g52 PASSED (`fcd6962a16e7...`); J10 PASS.
  `TermTab.lean` (5c2999bab, gate j7t-g51 PASSED: 4465 jobs, NONVACUITY OK 270, AXIOMS OK 1001 / 39,543; output
  `0a24ce4b1f07...`; J10 PASS): the GENERIC half: `rawTerms`, `scaleT`, `termWt_claimTerms`, `batchCl`,
  **`claimBatch_terms`**, `firstBatch_padC`, **`firstBatch_termWt`** (on an accepting `claimBatch` over `n ≤ wT`
  claims, `hθ` (draws read in `K`) and `hC` (each claim's table = its raw terms' table) give `firstBatch (padC C wT) θ =
  termWt ts`). Root import to add: `.TermTab`.
  `DySplit.lean` (6fc01a331, gate j7t-g53 PASSED: 4466 jobs, NONVACUITY OK 271, AXIOMS OK 1002 / 39,568; output
  `d31dc7ad78dd...`): the EXECUTABLE side (private `splitDyadic`/`boundedTz`/`termOf`/`dataPart` opened with `open
  private … from`): **`eqP_split`** (dyadic split identity), `bTz_dvd`, `chunk_props`, **`chunk_lane`**, `ptW`,
  `chunk_val`, `chunk_term`, **`split_cover`**, `dataPart_ok`, **`dataPart_cover`** (an accepting `dataPart`'s terms,
  read at row `R`, column `j < width`, sum to `coef·ptW(φ − offset)` on the cube, `φ = R·width + j`, zero outside).
  Root import to add: `.DySplit`.
  `LegW.lean` (873381e99, gate j7t-g54 PASSED: 4467 jobs, NONVACUITY OK 272, AXIOMS OK 1003 / 39,579; output
  `51aa98765adc...`): the LEGACY side: `eqPoly_bitsP` (legacy `eqPoly` over MSB bits =
  `eqP`), `legW` (a part's weight at a flat word: `coef·eqP(point, |point|, f − offset)` in its cube), `PartAl` (the
  ruling's alignment, per part), `lane_iff`, `wide_rows`, **`legacy_part`** (pointed) and **`legacy_part0`** (point-free):
  row weight times the part's OWN key's column weight at legacy cell `(i, t)` = `legW` at `i·2^N + t`. Root import to
  add: `.LegW`.
  **Session 21 NEXT (in order):** (1) `claimW_legW` (new file): for a claim whose parts all have the first part's key
  (`hkey`, from `hal`) and are aligned: `claimRw·claimCw` at `(i, t)` (`t < 2^14`) = `Σ_parts legW` at `i·2^14 + t`
  (`BlockDefineClaim.foldZip_toK` for the row fold, `cwK` zero on the `Q` pad columns; `toZClaim`/`toZPart` keep the
  fields). (2) the per-claim table identity, assembled WITHOUT injectivity: both sides equal `Σ_{φ < Φ} [cell φ = (b,
  c)]·M(φ)`, `cell φ = (jcBits kr (base + φ / W), φ % W)`, `M(φ)` = the claim's physical mass: LHS by fibering the
  legacy cells over `jcPhys` (`Finset.sum_fiberwise`; data words: one cell, `legW = cover`; mask row `r`: the whole
  legacy row, `Σ_{d<2^n} eqP(ρ, n, d) = 1` gives `re.coef`/`im.coef`), RHS by `(m.row, j) ↔ φ = m.row·W + j` per term
  and `dataPart_cover` (`R = φ / W`, `j = φ % W`) plus the two mask terms; `jcBits = rowBits` (`Nat.testBit_eq_decide_
  div_mod_eq`), `colOf j := ⟨j % 2^20, _⟩`. (3) `hC` of `TermTab.firstBatch_termWt` at `towerC (jcCoefJ ..) P acc`:
  index `q` of `towerClaims` (A, H, LogUp) = index `q` of `batchCl [(0, src.a), (36, src.h)]` (`mapBlockClaims`:
  `siteClaims` keeps the order; the balance's terms last), the balance by the point-free cover (`ev = false`). (4)
  `hW` at J's first rung from (3) + `nextVal_first` + `batchClaim_dotK`; then `JFirst`, `rdAlive` of the BAT, item 3
  window core, item 4, item 5 (as Session 20 NEXT). (5) `hal`'s discharge at J's installed layout (Neon: owned at the
  instance assembly; escalate any misaligned part).
* Session 22 (merged at the first boundary: local main line 8aef44da8 (Batch 20), `claude/lean-j7-closure`,
  `claude/lean-j7-stages`: d2fe83fbd, conflict only in `formal/ZK60Formal.lean`'s import lines, both kept; later
  `claude/lean-j7-closure` again for `AlJ`: db5ebd4f6). **Items (1)-(3) of Session 21 NEXT DONE, no premise carrying a
  conclusion:**
  `ClaimW.lean` + `ClaimTab.lean` (ad85e2791; gate j7t-g55 on db5ebd4f6 PASSED: 4484 jobs, NONVACUITY OK 289, AXIOMS OK
  1020 / 40,043; output `7925f8572cd8...`): `PartWF`, `ClaimAl`, `legacy_any`, **`claimW_legW`**, `sum_eqP`,
  `sum_grid`, `sum_listMap`, `cellJ`, `jcLay_cell`, `legTab`, **`coefOf_parts`**; `rowBits_jc`, `jcBits_rowIdx`,
  `cellJ_iff`, **`cell_iff`**, `row_lt`, `colJ`, `tWt1_at`, `termWt_at`, `legW_in`, `legW_total`, `legTab_data`,
  `split_rows`, `dataPart_pt`, **`data_tab`**, **`mask_tab`**, `zpart_key`, `key_eq`, `claimAl_of`, `mapM_mem`,
  `data_tabs`, `ClaimAlH` (= `AlJ.ClaimAlJ`'s body on `LegW.PartAl`, definitionally), **`site_tab`** (per site claim:
  `jcCoefOf (jcLay g base kr Q) (jcClaimW ..) z = termWt (rawTerms base ts)`; `PartWF` and the key equality DERIVED
  from `oneSite`'s guards + `ClaimAlH`), **`bal_tab`** (the LogUp balance, under per-part `PartAl` and `hwide`).
  The per-claim identity is proved PART BY PART (sums are linear; no injectivity needed): data parts sit at their own
  physical words (`jcPhys` is the identity below `messageWords`), a mask part's legacy row collects at one physical
  word with total weight its coefficient (`sum_eqP`).
  `ClaimHC.lean` (4c6c4e3ae; gate j7t-g56 PASSED: 4485 jobs, NONVACUITY OK 290, AXIOMS OK 1021 / 40,058; output
  `47db89154fff...`): `mapM_forall₂`, `forall₂_getD`, `siteClaims_ok`, `mapBlockClaims_ok`, **`towerC_terms`** (`hC`
  of `firstBatch_termWt` at `towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))`, groups `[(0, src.a), (36,
  src.h)]`), `logupSumW16_wide`, `jPk_bal_wide`, **`towerC_terms_J`** (at `jPk … k`: `hal` from `AlJ.jPk_tower_al`,
  `hwide` from `AlJ.logupSum_c0_al`).
  `FirstTabJ.lean` (345c9b3a0; gate j7t-g57 PASSED: 4486 jobs, NONVACUITY OK 291, AXIOMS OK 1022 / 40,063; output `e2583c6909bf...`): `batchCl_length`, **`firstTab_J`**
  (`firstBatch (padC (towerC (jcCoefJ ..) (jPk .. k) acc) wT) θ = termWt U kr shieldA.width (colJ shieldA) ts` on
  accepting `blockSlots`, `mapShieldClaims`, `claimBatch`, with `hθ`).
  Root imports to add: `.ClaimW`, `.ClaimTab`, `.ClaimHC`, `.FirstTabJ` (after `.LegW`).
  **Session 22 NEXT (in order):** (1) `hW` at J's first rung = `FirstNext.nextVal_first` with its `termWt … ts`
  rewritten by `firstTab_J` (`s := G.a` with `s.width = shieldA.width = 2^20`, `colOf := colJ shieldA`), stated inside
  J's `JFirst` instance; (2) J's `JFirst` instance (types as Session 20 NEXT (2): `F := K`, `Sx := SxJ`, `Qc := Fin wT`,
  `M₂ := List UInt8`, `dec₂ := id`, `enc := encLin pts (coefForm hn)` on `μ := Fin (width + pads)`; `datB := datLog ..
  (CfJ (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q)))`, `uB := uLog ..`, `gYP` from `Vw2J`); post its names at
  once (the later-rung lane waits, Neon 07:51:00Z option (A)); (3) `rdAlive` of the BAT (`split_alive`, `readH`/`readB`,
  `tRem_a2J`, `tRem_a3_acc`, `fin_of_recv`; `hF`/`hUu` from `Vx.vxJ_folded_of_auth`); item 3 window core on the forest
  encoding (`ForestJ`, `WinNest`'s pattern; COVER in `RelInst`'s shape); item 4; item 5 B8.
* Session 23 (main line merged after the first commit: 25cec103f (origin/perf/zk-batch-optimizations at 299b4d5ab,
  clean; brought LaterSixJ, LaterWidths, the KeySep evidence)). **Items (1) and (2) of Session 22 NEXT DONE, no premise
  carrying a conclusion:** `FirstJ.lean` (9dbff40de; gate j7t-g58 on 25cec103f PASSED: 4497 jobs, NONVACUITY OK 302, AXIOMS OK 1033 / 40,319, advisory skipped; output `4dc8ccec64c0...`): column extension `cExt` (a table on
  `Fin n` read on `Fin m`, zero past `n`), `layX` (a layout composed with `Fin.castLE`), `cExt_zero`, `cExt_add`,
  **`coefOf_layX`**, **`jcCoefJ_layX`** (the closure lane's coefficient tables through the extended layouts ARE the
  extension by zero), `padC_cExt`, `firstBatch_cExt`, `tWt1_cExt`, **`termWt_cExt`**; `jfUw` (U's word `j < mw` is
  coordinate `j`, word `mw + l` is pad coordinate `width + l`: J's block tower encodes U with `mw = 13` words while
  `maskTargetAdd` reads `1 + 2kr = 15`), **`jfUw_up`**; `jfLab`, **`jfJ`** (J's `JFirst`, built: `p = gP`, `eF =
  Equiv.ofBijective (fp2 U) hbij`, `h = s.codeLog`, `enc = encLin (ptsK codeLog) (coefForm hn)` on `μ = Fin (width +
  pads)`, `uw = jfUw`, `src = ljSrc`, `upart = ljUp`, `eQ = refl`, bind round with no message, `t = checks`, `m2 =
  idxCnt checks checks`, `gM = gMJ U`, `gR = gRJ U`, `dec₂ = id`, every head round a message, `lab₂ = jfLab kk kr`;
  chain data `W a₁ a₂ e B kr mw wT kk xOf` and log readers `datB uB gYP` parameters), **`jfJL`** (`jfJ` at
  `first_fs_adapt3`'s log readers: `datLog .. (CfJ coef P wT) (vfJ U P wT) aRJ hRJ`, `uLog`, `gYlog (absLbl
  "b6b-bind-w2-before-old-positions") digOf? xW2 (proverLog A ·)`), **`jfJ_rdH`** (`ReadJ.readH`'s reader premises),
  **`jfJ_rdB`** (`readB`'s), `digOf_toList`, **`jfJL_adapt`** (`first_fs_adapt3`'s `hdatB huB hgYP hlab hmsg hrootOf`),
  `jfJL_C`, **`jfJ_hW`** (hW at `jfJ` for every next message `Y`, given the table identity `hT` and the reading links
  `hρ hsc heps ha hu hJ`; `hsrc huw hencS hencU` discharged), **`jfJ_tabJ`** (`hT` at J's installed block
  parameters with the tables `jcCoefJ .. (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q))`), **`jfJL_hW`** (hW at
  `jfJL` with no table premise; named reading link `hx : x.2.2 = acc`). Witness `FirstJ.nonVacuity`. Root import to
  add: `.FirstJ` (after `.FirstTabJ`). Docstring hygiene (J10 note): session/timestamp references removed from
  `ClaimW`, `ClaimTab`, `ClaimHC`, `FirstTabJ`.
  **FINDING (posted to Neon, options):** the closure lane's J role data `D4R.jcRJ` fixes the source code's message
  coordinates at `Fin (2^20)` (`encG : (Fin (2^20) → GF) →ₗ ..`, `ρA := jcLayA`, `ρH := jcLayH`), but J's first-rung
  code (`firstRungV2`: width `2^20`, `275` pads, code `2^21`) encodes words AND pads (`hencS` needs `encCo .. pads`),
  so its encoder lives on `Fin (2^20 + 275)`; `RoleTie.hFirst_of_srcJ` ties `encK`/`encG` at ONE `μ`. Recommended
  (a): `jcRJ` at `μ := Fin (2^20 + 275)` with `ρA := FirstJ.layX hle (jcLayA kr Q)`, `ρH := FirstJ.layX hle (jcLayH
  kr Q)`, `encG` J's padded `GF` code; rows unchanged, column values unchanged (`Fin.val_castLE`), coefficient tables
  = extension by zero (`jcCoefJ_layX`), which is what `jfJ_tabJ`/`jfJL_hW` consume.
  **Session 23 NEXT (in order):** (1) `rdAlive (jfJL ..).batJ a₃ labB P` on J's accepting chain: `First3.split_alive`
  with `hd := chain.take a₂` (`a₂ = n1J + 1`, `tRem_a2J`), `es` = the head's entries (`ReadJ.readH` with `jfJ_rdH`;
  `P.m2 = idxCnt checks checks` at J's segment parameters), `ins` = `blockT3`'s absorbs, `bat` (`readB` with `jfJ_rdB`,
  `labB = keyBytes K_open ++ "b6b-w2-bat-weights"`, `tRem_a3_acc`); the state: `childX (chain.take a₂) = some
  (xOf₁ (chain.take a₁), θ)` (`bindDraws` at `a₁ = i0J`, `tRem_a1J`; `θ` = `chalRows` of the bind's digests =
  `claimBatch`'s draws in `K`: the `hθ` of `jfJ_tabJ`), then `TgtNext.fin_of_recv` with `hW` from `jfJL_hW` (its
  `ε ρ Jq β` = `Rd.eps/rho/pos/beta` of the reading, links from `RdExec.eps_rd`, `rho_rd`, `pos_rd`, `beta_rd`,
  `RdTgt.tgt_exec`), `hgY` (the reading's `y` = `fl Y`: choose `xW2` so `gYlog` at the W2 root is the flattened
  decoded W2 message of `W2GoodB`; `Vx.gYlog_vw2J`), `hrecv` (`W2GoodB`'s claim), `htgt` (`TgtNext.tgt_next` with
  `hF`/`hUu` from `Vx.vxJ_folded_of_auth`). (2) item 3, the first rung's window core on the forest and its plug-in +
  COVER (side events Xw: `EvFirstAH`, the W2 extraction event, bounded by their lemmas). (3) item 4 fixture; (4) B8.
* Session 24 (origin/perf/zk-batch-optimizations had nothing new at start: 299b4d5ab already merged in 25cec103f).
  Neon ruled option (a) on the `jcRJ` coordinates FINDING (08:54:00Z; closure lane's work). **Item (1) of Session 23
  NEXT DONE up to the chain's own facts, no premise carrying a conclusion:**
  `BatFinJ.lean` (44e06f909; gate j7t-g59 PASSED: 4498 jobs, NONVACUITY OK 303, AXIOMS OK 1034 / 40,325; output
  `12d1008547a0...`): `ofFn_getDL`, `binL_congr` (a binary rung's fold weights read only the first `k` points), `jfI`
  (abbrev: `jfJL` at the closure lane's tables through `layX`, at `jPk .. k`), **`batFin_J`** (the child's state
  `rungSt` HOLDS on the head's and the BAT's reading `hdRd .. ++ [BAT]` of the executable's accepting first rung, at a
  header with `childX hdr = some (x, θ)`: `fin_of_recv` + `jfJL_hW` + `rd_acc` + `y_rd` + `tgt_next`). Named links:
  `hx`, `hgp` (BAT pairs' positions = opened positions), `hTt` (`firstTarget` of the bind's values at `θ` = the
  `claimBatch` target), `hF`/`hUu` (exactly `Vx.vxJ_folded_of_auth`'s form), `hrecv` (`W2GoodB`'s claim), `hcx`.
  `BatAliveJ.lean` (adbedf888; gate j7t-g60 PASSED: 4499 jobs, NONVACUITY OK 304, AXIOMS OK 1035 / 40,329;
  output `ee52ed5dee52...`): `jfBatLab kk = keyBytes kk ++ "b6b-w2-bat-weights"`,
  **`batAlive_J`**: `rdAlive W ((jfI ..).batJ |hd ++ es ++ ins| (jfBatLab kk) Pl) (hd ++ es ++ ins ++ bat)` by
  `split_alive` with `readH` (E := hd ++ es, n1 := a₂ − 1, Z := []), `readB` (F := ins ++ bat, n2 := 0),
  `rdH_exec`/`rdB_exec` and `batFin_J`. Chain premises (the forms `tRem_a2J`, `tRem_a3_acc`, `WinC` deliver): `hhd`,
  `ha2`, `ht`, `ht₃`, `hE` (segment 2's keyed trace from counter 0), `hokS`, `hF3` (segment 3's keyed trace), `hok3`,
  `hins`, `hm2P : P.m2 = idxCnt checks checks`.
  `OldPosJ.lean` (a0f6a4b79; gate j7t-g61 PASSED: 4500 jobs, NONVACUITY OK 305, AXIOMS OK 1036 / 40,335; output
  `bd0ab75f0519...`): `mapM_zip_fst`, `oldCols_fst`, **`hgp_of_oldCols`** (`hgp` DISCHARGED from the executable's
  accepting `oldCols` at the opened positions `posE`).
  `TgtValJ.lean` (dd6536122; gate j7t-g62 PASSED: 4501 jobs, NONVACUITY OK 306, AXIOMS OK 1037 / 40,345;
  output `d355da8aa654...`): `oneSite_value`, **`towerV_batch`** (the tower's claim values
  ARE `batchCl`'s, claim by claim), `foldTg_toK`, **`claimBatch_tg`** (an accepting `claimBatch`'s target in `K` is
  `Σ w_i·value_i`), `firstTarget_padV`, `bal_value_J` (the LogUp balance claim's value at `jPk` is zero, via
  `jPk_cov`), **`hTt_J`** (`hTt` DISCHARGED at `jPk`, given `hx` and the draws' link `hθ`, both already `jfJL_hW`'s).
  Root imports to add: `.BatFinJ`, `.BatAliveJ`, `.OldPosJ`, `.TgtValJ` (in this order, after `.FirstJ`).
  **Session 24 NEXT (in order):** (1) instantiate `batAlive_J`'s chain premises on the event's chain at J's windows:
  `hd := chain.take (n1J + 1)` (`tRem_a2J` for `ht`), `es` = segment 2 after the target absorb, `ins ++ bat` = segment
  3 (`WinC`/`seg3_chain`, `tau3_eq`), `ht₃` from `tRem_a3_acc` (`a₃ = n1J + n2J + wB`), `hcx` from `bindDraws` at
  `a₁ = i0J` (`tRem_a1J`, the bind's draw run read by `cRd J.R₁`, `chalRows` = `claimBatch`'s draws: `jfJ_tabJ`'s
  `hθ`), `hx` (the claims reader's list at the bind's header is the accepting `acc`: `ClaimsRd.clJ_run`, as in
  `InclJ.stmt_adapt`; not yet discharged), `hgp` by `OldPosJ.hgp_of_oldCols`, `hTt` by `TgtValJ.hTt_J`, `hrecv`
  from `W2GoodB` with a choice of `xW2` flattening the W2 message (`Vx.gYlog_vw2J`), `hF`/`hUu` from
  `Vx.vxJ_folded_of_auth` (with `Vx.oldCols_mem`);
  (2) item 3 (first rung's window core on the forest, plug-in + COVER, per-root cap); (3) item 4 fixture; (4) B8.
* Session 25 (main line merged at the first commit boundary: ad12487d7 (origin/perf/zk-batch-optimizations at
  4046d885a, clean; brought LaterW2X, LaterW2E, D4RX, RepInstP, the Batch 30 mounts)). **Item (1) of Session 24 NEXT
  DONE up to the links that read the statement `x`, no premise carrying a conclusion:**
  `BatChainJ.lean` (2a50363ea; gate j7t-g63 PASSED: 4510 jobs, NONVACUITY OK 315, AXIOMS OK 1046 / 40,521, advisory skipped; output `5bfbeb846e2d...`): `firstBatchW_gw` (an accepting BAT has
  accepting draws AND generator weights), **`win_execX`** (`win_exec` plus the facts it dropped: `|rounds| = G.k`,
  `0 < checks`, `canon maskSum`, `|pos| = |cols|`, `generatorWeights .. = some wg`), `bdTh U wT ws` (the draws' vector
  `θ i = (ws.getD i 0).toK U`; `hθ` by `rfl`), **`batChain_J`**: on an accepting tower verifier (`win_exec`'s
  premises, plus the head count `hl` and `hrows : G.a.rows = 36`) the executable's values exist (claimBatch, draws,
  `ε`, fold, positions, old columns, BAT draws, generator weights) and for every `Pl`, `x`:
  `hx → hF → hUu → hrecv → hcx → rdAlive W ((jfI .. (i0J) (n1J + 1) (some K_open) ..).batJ (n1J + n2J + wB)
  (jfBatLab (some K_open)) Pl) chain` on the EVENT'S chain `cChain (nestEncB ..) .. (adaptHeads .. (nxtOf .. segsJ) o
  n [])`. Discharged inside: `hd/es/ins/bat` (take/drop cuts), `ht` (`tRem_a2J`), `ht₃` (`tRem_a3_acc`), `hE`
  (`seg2_state`), `hF3` (`WinC`), `hok3`, `hins`, `hc4` (`exec_seg2`, `seg2Tr_counter`), `heps`/`hfr`/`hpos`/`hbt`
  (`firstStart_seg`, `foldRounds_tr`, `blockT3_ops`), `hgl`, `wB = 1 + 2·checks` (`challengeIndices_idxOf`), `hgp`
  (`hgp_of_oldCols`), `hTt` (`TgtValJ.hTt_J`), `hθ`. Witness `BatChainJ.nonVacuity` (the cut arithmetic on a
  40-entry chain; failure: the cut at `n1J`). Root import to add: `.BatChainJ` (after `.TgtValJ`; `.TgtValJ` itself
  still pending).
  **Session 25 NEXT (in order):** (1) `hcx` at `x := xOf (chain.take i0J)`: `bindDraws` at `a₁ = i0J` (`tRem_a1J`),
  `cRd J.R₁ W (chain.drop i0J)` reads one round of `wT` squeezes = the bind's digests (`SegRead.digs_bind`; reader
  facts as `jfJ_rdH`'s), `jfReadOne_eq_some`, `chalRows` entry `i` = `fp2Field .. (halves d_i)` =
  `(challengeFp2Of d_i).toK U` (`LinkW16MaskChain.chal_toK`) = `(ws.getD i 0).toK U` (`ChainRead.drawFields_trace`,
  `drawRd`; the accepting `drawFields` of `win_execX`) — so `θ = bdTh U P.wT ws` (funext over `Fin wT`, `vecOf`);
  (2) `hx`: `(xOf (chain.take i0J)).2.2 = acc` at `xOf := xOfJP .. (clJC ..)` via `ClaimsRd.clJ_run` fed by
  `rdJ_prefix` and `seg1_state` (as `InclJ.stmt_adapt`); (3) `hF`/`hUu` from `Vx.vxJ_folded_of_auth` (with
  `Vx.oldCols_mem`) outside the extraction events, `hrecv` from `W2GoodB` with `xW2` flattening the W2 message
  (`Vx.gYlog_vw2J`); then the first rung's event conjunct `rdAlive` with no link left; (4) item 3 (first rung's window
  core on the forest, plug-in + COVER, per-root cap); (5) item 4 fixture; (6) B8.
* Session 26 (main line merged at the first commit boundary: 43a1069e7 (origin/perf/zk-batch-optimizations at
  25dfa7377, clean; brought WinBU, WinCvR, WinCvS, WinCap, the Batch 31 mounts)). **Items (1) and (2) of Session 25
  NEXT DONE, plus a form FINDING fixed in-lane, no premise carrying a conclusion:**
  `BindRdJ.lean`: `cRd_sqOnly` (the reader of a one-round message-free schedule of width `w` on the keyed trace of
  `w` squeezes, then anything, reads exactly that round), `drawsRd_getD`, `chal_bdTh` (`chalRows` of the outputs IS
  `bdTh U wT ws`, via `chal_toK`), `childX_of` (a `JFirst`'s child statement on a parsed header with one bind round
  read), `blkPre_J` (the event's chain starts with the keyed block run through the bind's draws), **`hcx_J`**
  (`childX (chain.take (n1J + 1)) = some (xOf (chain.take i0J), bdTh U wT ws)` at `jfJ`, every log reader),
  **`hx_J`** (at `xOfJP .. (clJC ..)`, the statement's claims list is `JAccW`'s accumulator; `rdJ_cChain_take`,
  `clJC_run`).
  **FINDING (form; fixed here, no ruling needed):** `batChain_J`/`batAlive_J`/`batFin_J`/`jfJL_hW`/`jfJ_tabJ`/
  `firstTab_J` take the slot phase as `blockSlots H (jPk ..) core t = .ok ..` (W16R2's header), but J's acceptance
  `JAccW` runs the slot loop on J's header (`blockSlotsJ`), so no `blockSlots` acceptance of the SAME accumulator
  exists and `hx` could not have met `hacc`. All six use it only for the tower claims' alignment. `HalJ.lean`:
  **`jPk_tower_alS`** (any accepting `slotsLoop` at `jPk .. k`, any challenges and transcript, aligns the tower's
  claims), `hal_blockSlotsJ`, `hal_blockSlots` (so `hal` is weaker than the old premise), and `firstTab_JA`,
  `jfJ_tabJA`, `jfJL_hWA`, `batFin_JA`, `batAlive_JA`, **`batChain_JA`**: the six on `hal` (old signatures kept).
  `BatChainX.lean`: **`batChain_JX`**: on `JAccW` of `o.jo` with `hP : Jp.P = jPk .. k` and the tower verifier's
  acceptance, the executable's values exist and for every `Pl`: `hF → hUu → hrecv → rdAlive` of the BAT at
  `n1J + n2J + wB` on the event's chain, at the statement `xJ = xOfJP .. (clJC ..) (chain.take i0J)` and draws
  `bdTh U wT ws` (`hcx`, `hx`, `hal` discharged). Witnesses `BindRdJ.nonVacuity` (reader on concrete entries; failure:
  width 3 leaves the schedule), `HalJ.nonVacuity` (an aligned part; failure: offset 1), `BatChainX.nonVacuity` (the
  cut arithmetic; failure: cut at 9). Root imports to add: `.BindRdJ`, `.HalJ`, `.BatChainX` (after `.BatChainJ`).
  **Session 26 NEXT (in order):** (1) `hF`/`hUu` of `batChain_JX`, in the first rung's window-core setting (the
  block prover `A`, the verifier part `V` whose queries hold the openings): `Pl = (A.runLog G).2 ++ R` (`StmtJ.log_pre`
  on the adaptive prover), `aRJ xJ = some (A.run G).2.aRoot` / `hRJ` (`PosRd.posRoot_A`/`posRoot_H` with `hp` from
  `rdJ_cChain_take`, as `StmtJ.stmt_J`), so `datLog .. Pl xJ` has `V = VxJ (cutsOf ..) (rootsOf ..)` (`vxLog_run`);
  `o.aRoot = (A.run G).2.aRoot` (the tie of the block output to `o`); per position `q`: `Vx.oldCols_mem` (from
  `win_execX`'s accepting `oldCols`) gives `authenticate` of both columns and `srcCol .. = some (fs, u)` with
  `(posE q, fs, u) ∈ gens` (with `hgp`/`hgl`, it is `gens.getD q`), then `Vx.vxJ_folded_of_auth` OUTSIDE
  `EvFirstAH` (a side event Xw) gives `fs.toK U = folded ρ (VxJ ..) j` and `u.toK U = UxJ .. j`; `folded` of
  `childG` (any `W`) agrees (`BatFinJ.binL_congr`'s pattern: `folded` reads the points only), `uLog` = `UxJ` likewise;
  the query premises `hqA`/`hqH` come from `V` running the openings. (2) `hrecv` = the W2 batch's `BatchGood` under
  `W2GoodB` with `xW2` flattening the W2 message (`Vx.gYlog_vw2J`, `vw2J_of_auth` outside W2's extraction event);
  `¬ W2Good` is the later rungs' event (`evLaterW2`), so it is a COVER case, not a premise. (3) the first rung's
  window core on the forest, its plug-in and COVER (side events `EvFirstAH`, W2's extraction event, `evLaterW2`),
  per-root cap; post exact names for the closure lane. (4) item 4 fixture; (5) B8.
* Session 27 (main line merged at the first commit boundary: f8f872786 (origin at b486906e3, clean), and
  `claude/lean-j7-closure` at 60ff03357 (e7ae6b1ec, clean; brought `RelInstB`, `LaterTgtJ`)). **Item (1) of Session 26
  NEXT DONE, item (2)'s executable-free half DONE, no premise carrying a conclusion:**
  `ColAuthJ.lean`: `mapM_getD_mem`, `oldCols_at` (pair `q` of an accepting `oldCols` from a zipped (position, column)
  at `posE[q]`, both columns authenticated, values `srcCol` of A's then H's words), `wX_congr`, `uxLog_run`
  (`vxLog_run`'s twin for U's row), **`hFU_auth`** (at `jfJL` with reader `absDigC (chainEncB ..)`, positions
  `Fin.val`, `nA = G.a.lanes`, `dA = G.a.codeLog`, `dH = G.h.codeLog`, `rows = G.a.rows + G.h.rows`; block prover
  `A : OC (α × Core)`, verifier part `V`; log `(A.runLog G).2 ++ R`; statement naming the prover's roots (`hxa`,
  `hxh`); accepting `oldCols` at those roots; OUTSIDE `EvFirstAH` (side event, `firstAH_code_extract_fail`):
  `batChain_JX`'s `hF` and `hUu` at every `(x, θ)`; query premises `hqA`/`hqH`: V's queries contain the loop's
  openings). Gate j7t-g65 PASSED, commit 18513ca4f.
  `HrecvJ.lean`: `xW2D` (the W2 message from a cut log and root, cell `n` = decoded table at row `n / wd`, column
  `n % wd`; the export for `jfJL`'s `xW2 := xW2D enc e rowOf colOf wd (xW2J tags L h64 rd pos depth)`), `gYP_w2`
  (on `(A.runLog G).2 ++ R` the message read at `r.toList` is `xW2D` of `Vw2J .. "b6b-bind-w2-before-old-positions"
  .. (A.runLog G).2 r`), **`hrecv_good`** (`BatchGood` of a batch with weights `firstW ..`, target `tg`, width `wd`,
  shape length, on that table, gives `hrecv`). `evFirst` (JRunSound.lean:402) carries `bi.W2Good G` as a conjunct, so
  the first window's cover has `W2GoodB` available; `¬ W2Good` is `evLater`'s window, not a case here.
  `HrecvJ` gated j7t-g66, commit 078bc2f63. Later-rungs lane request (relayed by Neon): (1) `hc2` DONE as
  `CtrJ.hc2_bat` (commit bc7f57295; an accepting `firstBatchW` after `blockT3` from a transcript at counter `kr + 1 + m2` returns a
  batch at counter `kr + 1 + m2 + wB`; `stpsSq_t3`, `stpsSq_batS`), gate j7t-g67. (2) the split
  `pre ++ K2 ++ K3 ++ KB ++ _` on the SAME event chain: **FINDING, not provided**: the event chain of `batChain_JX`
  (`jXC`, the adaptive chain of J's head program `segsJ`) has exactly three segments, all the first rung's (`segsJ`,
  `SegJ.lean:198`); it contains no W2/W3/BASE items, so no such split exists on it. Options: (a) this lane defines
  `segsJL := segsJ ++` W2's, W3's and BASE's segments (the later lane's `lStps`/`lPre` steps lifted under `K_open`,
  counters from `hc2_bat` and `LaterCtr.rep_ctr`), proves the longer event chain extends `jXC` (prefix, so
  `batChain_JX`'s `rdAlive` at `n1J + n2J + wB` transfers) and the split; (b) the later windows keep their own heads
  (one forest window per rung, the later lane's `IsLWin`) and need only the counter at their start, no shared split.
  Needs Neon's choice.
  **Session 27 NEXT (in order):** (1) the W2 hand-off identification: on `JAccW` of `o.jo` (its slot loop, mask check,
  bytes and `towerStep`; `W2Good.towerStep_w2`) the hand-off `w2HandOf .. = some (b2, w2Root, tail)` has `b2` =
  the accepting `firstBlockReplay`'s batch (`RdAcc.firstBatchW_eq`: weights `firstW P.G.a wg ts sc eps point`, target
  `tg`, width `P.G.w2.width`; `hl` by `LaterIncl.firstW_shp` with `hfit`) and `w2Root = o.rung.w2Root`, so
  `W2GoodB` gives `hrecv_good`'s `hbg`. NOTE: `batChain_JX` takes `JAccW` at `{ Jp with first := f }` for ANY `f`
  and the tower verifier's acceptance `hv` at `firstBlock .. o.src expand` separately; `w2HandOf` runs `f sc`, so the
  identification needs `f sc`'s `replay`/`w2Root`/`decode` to be `firstBlock`'s at `sc = o.src` (at the installed
  instance `f = fH (liftH G)`: the bridgeH tie, closure lane's `hFirst_of_srcJ` / `BridgeH`); read how `win_exec`
  obtained `hv` from `JAccW`'s `towerStep` before adding any premise;
  (2) `batChain_JX` with no link: `hF`/`hUu` by `hFU_auth` (`hxa`/`hxh` by `PosRd.posRoot_A`/`posRoot_H` as in
  `StmtJ.stmt_J`; `o.aRoot = (A.run G).2.aRoot` from the wrapper's output tie), `hrecv` by (1); the first rung's
  event conjunct `rdAlive` on `JAccW ∧ W2GoodB ∧ ¬ EvFirstAH ∧ ¬ W2 extraction event`; (3) the window core on the
  forest: the first rung's chain is the NEST chain at `P.key` with rekey items into `K_open` (not `headsF`), so the
  plug-in needs a twin of `WinBF.IsBWin` whose heads are `adaptHeads .. (nxtOf ..)` and whose state is
  `First3`'s three-sub hand-off; `hacc` for `.first` at `jwGoodB`: `evFirst → Ev ∨ EvFirstAH ∨ W2-extraction`;
  per-root cap; (4) item 4 fixture; (5) B8.
* Session 28 (main line merged at the first commit boundary: b03568410, origin at d1ca1c44d, clean). Neon's ruling
  10:07:30Z on the chain-split FINDING: option (b) (the later rungs keep their own heads on the tower's fresh root
  `c_T := (some kOpen, startMsg firstOpeningProfile)`; closure readout 10:04:39Z: the first rung's fold/positions/BAT,
  W2, W3 and BASE are ONE listed chain of `c_T`; only the bind (4 absorbs + draws) is on the block root's chain).
  **Item (1) DONE** (`W2HandJ.lean`, commit 0c569bc21, gate j7t-g68 PASSED): `splitLast_concat`, `t5_vSJ` (the
  transcript after J's accepting slot loop and `M` is `runOps .. (vSJ pr out)`, premises `hPm`, `hd1`), `w2Hand_tv`
  (an accepting `w2HandOf` is srcEval, decode, bind, replay; W2 root = the rung's), **`jAccW_tv`** (`JAccW` at
  `{ Jp with first := f }` gives `batChain_JX`'s `hv` on that transcript under the ties `hse`, `hf` (bridgeH:
  `f sc = firstBlock (liftH G) tags Gf kOpen nttLog z src expand`), `htg`, `hcf`, `hrA`/`hrH`, `hva`/`hvh`),
  **`jAccW_w2`** (`W2GoodB key domain { Jp with first := f } A ..` gives `BatchGood` of every batch the installed
  replay computes there, at its rung's W2 root). Export note: the instance's `W2Good` should be
  `fun G => W2GoodB key domain (jcJpH jp fH G) bi.A ..` (log of the BLOCK prover).
  **Item (2) DONE** (`BatChainW.lean`, commit 716708e16, gate j7t-g69): `replay_vals` (the accepting replay's batch at given accepting values,
  determinism), `pos_length`, `fold_point`, `xJ_roots` (the positional reader returns `o.jo`'s roots at the bind's
  window), **`batChain_JW`**: `batChain_JX` with `hv`/`houter` by `jAccW_tv`, `hrecv` by `jAccW_w2` + `hrecv_good`,
  `hF`/`hUu` by `hFU_auth` outside `EvFirstAH`; the remaining named links are `hqA`/`hqH` on the verifier part `V`
  (V's queries contain the opened columns' openings); the jfJL prover is the block prover `A` (`hA : A.run G = o.jo`).
  **Session 28 NEXT (in order):** (1) item 3 design on `c_T` (Neon 10:07:30Z point 2): the nest chain `jXC` reads the
  rekey query `(some kOpen, absorbMsg prevF "b6b-native-rung-parent" parent)` as a link from `parent`; the forest's
  `ChainEncF` has ONE `ldec` (link from the state `prevF = G(c_T)`), so `jXC` is not a forest chain. The first-rung
  window must sit on `c_T`'s listed chain (heads: that absorb, `geoAb ++ startAb`, `seg2`, `seg3`; counter from 0),
  and its statement (roots, claims, the bind's draws `ws`) is bound into `c_T` only through the absorbed VALUE
  `parent` (the plan chain's digest, itself absorbing the anchor chain's, itself the block chain's). Options to post
  to Neon before code: (a) a two-window split: the bind window on the block root (its draws `ws` are FS on the block
  chain), the first-rung window on `c_T` whose `St` reads the statement from the LOG at `parent` (a digest-chain
  reader: the block chain whose chain digest, through the anchor and plan absorbs, is `parent`; stability `hstab`
  needs that chain's queries inside the log prefix, the later lane's FINDING 1 is the same issue); (b) restate the
  first rung's FS bound (`first_fs_adapt3`) on a chain encoding whose `ldec` is the forest's, with the statement read
  by such a reader; check first how the closure lane's `ForestJ`/`WinSt` and the later lane's `IsLWinK` (`LaterKWin`,
  `lK_stabF` via `FirstFS.JFamEq`) read a statement through an absorbed digest, and reuse it. (2) the per-root cap;
  (3) item 4 (whole-chain fixture), B8.
* Session 29 (merged origin at 039a6d2ec, claude/lean-j7-fourcut through 49cab0dac (LaterKWin2), claude/lean-j7-stages
  through 7c33d0b0e (CBBind), claude/lean-j7-closure through 64de12d98 (TailRep); all clean). Neon 10:26:00Z ruled
  OPTION (a) on the first-rung root split (bind window on the block root, first-rung window on `c_T`; closure B's
  `CBBind`: `jwGood5`, the bind kind, `bnd k` any predicate, at assembly the bind window's event). Neon 10:33:00Z ruled
  (a') for the later lane: `LaterKWin2.IsLWinK2` (head start `sHd`, entry start `sEnt`), generic in the schedule: the
  tower lane's windows reuse it.
  **Item 1 DONE** (`FirstVJ.lean`, commit 2d0279caf, gate j7t-g70 PASSED, SHA-256 5e0c47bc..ce40d): the verifier part
  of `EvFirstAH` is fixed, `firstVJ tags L h64 Gm E n dA dH out` (decode through `jcDecTowerOC` at the expansion `E`,
  then `checkAll` of the decoded rung's first `n` old columns' A and H openings at their own positions;
  `firstVJ_bounded`: `E.q + (n(dA+2) + n(dH+2))`); `firstVJ_q` discharges `hqA`/`hqH`; **`batChain_JV`** is
  `batChain_JW` at `expand := E.expandH (liftH G)`, `V := firstVJ .. C.later E P.G.a.checks P.G.a.codeLog
  P.G.h.codeLog`, no named link.
  **Item 2(i) first piece** (`BindWin.lean`, gate j7t-g71): the bind window as `IsLWinK2` at the schedule
  `bindCs J P := [J.bindSub P]`: `bindCs_sk/and/rbr/eps/win`, `bindW_round` (hround), `bindW_e`, `bindW_stab` (hstab via
  `lK2_stabF` and `bindW_fam`: `rd_bind` + `hdat_forest`, roots logged on the forest root by `root_logged_forest`).
  **Session 29 NEXT (in order):** (1) the bind window's remaining facts at J: the constant window `a₁ := pr.hdrLen +
  |jRootOps| + (2S + 69) + 4` (= `i0J pr o` on `GoodOJ`; `vSJ_ops_length`), `sEnt := a₁ - 1`, `sHd` := heads of
  `vSJ ++` first three bind absorbs, heads `hd a := liftF P.key (stpHeads 0 (vSJ pr jo ++ bindAb o ++ [.sq wT]))` on
  good shape, `hhd`/`hhdE` (the equality `|entries of the first sHd heads| = a₁ - 1`), `haR`/`hhR` by
  `PosRd.haR_xOfJP`/`hhR_xOfJP` (positions `hdrLen`, `hdrLen + 10` below `sEnt`), and the window's EVENT `EvBindJ`
  (`lK2_ev`: start not escaped, end escaped) = closure B's `bnd k`; its cover is trivial (`bnd` IS the event).
  (2) the first-rung window on `c_T` (`IsLWinK2` at root `(some kOpen, startMsg firstOpeningProfile)`, schedule
  `[childSub', BAT]` with hand-off): the child's statement `(x, θ)` must be read from the LOG at the absorbed `parent`
  digest (c_T's first item absorbs `parent` = the plan chain's digest; plan absorbs the anchor's digest; anchor absorbs
  the block chain's state after the bind's draws). Plan: a digest-chain reader `stOfParent P parent` (the block
  header and draws whose chain digest, through the anchor and plan absorbs, is `parent`, found among the log's
  queries; `Classical.choose`, default when none), its run equation (on the actual run it returns the block chain's
  `childX`) and its family-form stability (the parent's preimage chain is asked before `c_T`'s first query, so it is
  in the logged prefix of every family reading past entry 0); then `childSub'` = `JFirst.childSub` with `childX`
  replaced by it, its `RbrWide` unchanged (`rungCSub_rbr`), the BAT from `First3`; the cover at `.first`:
  `FirstFails ∧ ¬ EvBindJ → Ev_first ∨ EvFirstAH ∨ W2 extraction`, using `batChain_JV` (BAT alive at the end on the
  accepting run) and the bind's end NOT escaped (batched claim false at the draws, i.e. the child's start dead);
  ESTIMATE 800-1500 lines; (3) item 4 (whole-chain fixture), B8.
* Session 30 (merged origin at 84f66e180, claude/lean-j7-fourcut through 2a82530cb (LaterCut), claude/lean-j7-stages
  through a49da28b2 (CBOpen, CBIO; closure through 1e884ed4b), all clean). Neon 10:50:00Z CONFIRMED the interim rulings:
  one global run rule `Wrun` (plug-in twins whose rule premise covers only the window's own counter range plus the
  header's parse under `Wrun`), and the factor 26 on c_T (`emax := max(.., 26·(eF + eL), ..)`).
  **Item 1 DONE** (`BindEvJ.lean`, commit 8b2c46dd3, gate j7t-g72 PASSED, SHA-256 39f3d3d5..0f4d): `evWin` (generic
  window event = `jrun_rel_inst5`'s `hEv` shape, `evWin_hEv`), `bndOf Ev k G` (EvBindJ; `bndOf_fin`), `bindJ_cover`
  (closure B's `hacc` at `.inr (k, .bind)` with `bnd := bndOf Ev`), `HdShape`, `hdShape_hhd/hhdE`, `bindHd_take`
  (first `|pre|` heads give `|stpsOps pre|` entries from `pre`'s parse alone), `hdShape_lift`, `bindW_start`,
  `bindW_cov` (sEnt := a₁ - 1).
  **Item 2, piece 1 DONE** (`FirstCtRd.lean`, commit add30da10, gate j7t-g73 PASSED, SHA-256 2e2c3562..54ab): the
  reader along the parent digest (`absAtR`, `trRd`, `parRd`: parent -> plan (item 0 absorbs the anchor digest) ->
  anchor (item 1 absorbs the run state after the draws) -> run chain, all by `RunFS.ChainEncF.traceBackF`), `ctMsg`,
  `ctSt` (traced in the prover's log CUT at the parent's first absorption, `LaterCut.cutRd`), `ctSt_fam` (frozen from
  entry 1, `cutRd_hdr` at position 0), `ctStJ`/`ctStJ_fam` (xr := `JFirst.childX`); `noColl_eq`, **`traceBackF_uniq`**
  (under `NoCollL Lg`, a chain whose queries are in `Lg`: its last digest traces back in any sub-log to the chain or to
  nothing). KEY POINT for the cover: `none` is a false start (`child_none_false`), so only NoColl is needed (no
  ordering event).
  **Item 2, piece 2** (`FirstCtSub.lean`, commit 8c4d55f64, gate j7t-g74 PASSED, SHA-256 b83130d6..8695): `stM`, `childT` (rungCSub at window `aT`,
  statement reader `ctMsg lbl`), `cg_ok/k/deg/e`, `childT_rbr`, `headCt`/`batCt` (First3's split), `csT`, `skT`,
  `csT_sk/and/rbr/eps/win`, **`ctW_round`** (hround via `lK2_round`), `ctW_e`.
  **Item 2, piece 3 DONE** (`FirstCtSub.lean`, commit c03b1adda, gate j7t-g75 PASSED, SHA-256 7fde7872..576e): `cutL A lbl P m := cutRd A lbl (fun Pc
  _ => Pc) [] P m` (the prover's log cut at the parent's first absorption); `childT` now reads the rung and data ON THE
  CUT (`J.childG (mo.elim [] (cutL P)) (mo.bind (stM P))`, `childDat` likewise), so the member is a function of the cut
  (frozen) and of `J.gYP P` (the W2 message); `cutL_fam` (the cut frozen from entry 1, `cutRd_hdr`). This avoids the
  forest's ldec inversion (`ldecF y = some (d, it) -> y = link d it`, not in ForestJ) that freezing `J.datB P x` at a
  traced statement would need.
  **Session 30 NEXT (in order):** (1) the stability `hstab` of the c_T window: members pairwise
  `LaterCut.LMemEq2` (`lf_fam2`), from `cutRd_hdr` (stM, cutL at position 0) and the W2 premise (as
  `First3.rd_head`/`rd_bat`/`st0_bat`), then `lK2_stabF`. (2) the run equation: strengthen `traceBackF_uniq` to "some
  -> every query of the chain is in `Pc`" (same induction: the found entry's query IS the chain's), then on the actual
  run with `NoCollL` of the run's log: `stM P m = childX` of the true run chain or `none`, and `datLog A (cutL P m) x =
  datLog A P x` (the root absorptions are queries of the true chain, in the cut; `ExtractW16Chain.cutAt_append`). The
  true run chain behind the anchor's `outer-state` is the run root's chain prefix through the draws (`Tr.state` =
  forest `lastD`: from the closure lanes' replay lemmas, `TermPos`/`BlkFull`). (3) the cover at `.first`: with `bnd :=
  bndOf (evWin ..)`, `not jwGood5 (.first)` = evFirst and not bnd; not bnd plus `bindW_start` gives the bind window NOT
  escaped at its end (guard holds on liftF heads), so the bind is dead at the draws' prefix; the hand-off contrapositive
  (a `JFirst.hand` twin with the child's statement `childX Lr3` on the traced chain) gives the c_T child's start false
  (or `none`, `child_none_false`); the end escaped from `batChain_JV` (BAT alive at the end on the accepting run);
  side events: `EvFirstAH` (FirstVJ) and NoColl of the run's log (a collBound term per window or one shared). (4) item 4
  (whole-chain fixture), B8.
* Session 31 (merged origin/perf/zk-batch-optimizations at e673b3185, claude/lean-j7-fourcut through 3a278a6eb
  (LaterMem, LaterFamJ, LaterEvJ), claude/lean-j7-stages through 86294b195 (CBRun, CBBR), claude/lean-j7-closure
  through de99b4486 (TailRepG, VSing); all clean, merge commit ab2176c15).
  **Item 1 DONE** (`FirstCtStab.lean`, commit 976daafb0): the c_T window's `hstab` in the restricted form (ruling
  (a')): `gyF_fam` (the W2 log reader `gYlog (absLbl lbl2) rootOf xW2 (proverLog A P)` frozen on the forest's step
  family when round `kr + 1`'s label is `keyBytes k ++ lbl2`; forest twin of `FirstNest.hgy_nest`; `absLbl_of_absK`),
  `childT_st_eq` (the child's state agrees under two logs given the cut readers at the parent message and the W2
  message agree), `ct_cut` (`LaterCut.cutRd_hdr` at position 0, needs `0 < |tau|`), `ct_head_mem`, `ct_bat_mem`
  (members pairwise `LMemEq2`), **`ctFam`** (`hfam` via `lf_fam2`, premise `hgy` for every squeeze width),
  `ctFam_log` (`hgy` discharged), **`ctW_stab`**, **`ctW_stab_log`** (RunFS's `hstab` at an `IsLWinK2` window with
  schedule `csT`, premise `1 <= sEnt`). KERNEL NOTE: never let the kernel compare two members at different logs
  (`(childT P).a` against `(childT P').a`, `rfl` for their `R`): the failing structure comparison unfolds the rung's
  whole state (deterministic timeout); go through the `rfl` field lemmas `childT_a`, `childT_hR`, `headCt_a/R/St`,
  `batCt_a/R/St`.
  **Item 2 DONE** (`FirstCtRun.lean`, commit c490aa4c4): `traceBackF_cut` (none, or the chain with every query in the
  sub-log), `trRd_uniq/some`, `parRd_uniq/some`, `cutL_sub`, **`stM_uniq`** (no collision in a log holding the cut:
  the statement behind a parent naming the plan's last digest is `childX` of the run chain's reading or `none`),
  **`stM_some`** (the three chains' queries in the cut, no collision there, fuel: it IS that `childX`).
  **Item 3 STOPPED: FINDING 10** (coordination entry of this session): the START of the c_T window is covered with
  NoColl only (`stM_uniq`; `none` is a false start), but the END (the BAT member alive on the accepting run) needs
  `stM` at the end log to be `some` the true statement, i.e. the plan, anchor and run chains in the cut (the log before
  the FIRST keyed absorption of the parent digest under the parent label). (i) with `A` the block prover alone a prover
  that never queries those chains gives `none` at the end: `A` must be the prover followed by the verifier
  (`runP Adv vOC`, whose replay logs the chains); (ii) an adversary query absorbing the parent digest before the plan's
  last query is logged moves the cut earlier: a GUESS. A verifier-part cut is NOT frozen (`hstab` quantifies over logs
  whose c_T queries may be the adversary's), so it does not remove (ii). Recommended option (a): a shared side event
  "guess" = `FSRbr.FreshHitQ` with targets `RunFS.tgtF` (the digest a query links from) plus the digest it absorbs
  (`LaterFamJ.absAny`), at most `2 (t + 1)` per position, bounded by `FSChain.freshHitQ_prob_le_gen`
  (`sum_{t < T} 2 (t + 1) / |Dig|`), with an `inorder` lemma (no guess: the query answering a named or absorbed digest
  is asked first, as `FSChain.inorder_step`), hence the three chains lie in the cut; then `stM_some` at the end.
  **Session 31 NEXT (after Neon's ruling on FINDING 10):** (1) under (a): `FirstCtOrd.lean`: the targets, the
  `inorder` step for absorbed digests, "no guess and NoColl: the plan/anchor/run chains of the verifier's replay lie in
  the cut" (premises: the chains' queries in the run log, `hrep`-style), the bound and its fixture; (2) the hand-off
  contrapositive on c_T (a `JFirst.hand` twin with `stM`), `datLog` on the cut equal to the full log's at the bind's
  roots (`ExtractW16Chain.cutAt_append`; the roots are absorbed before the parent), the BAT alive at the end from
  `batChain_JW` (nest chain) carried to the c_T reading; (3) the cover `hacc` at `.first` with `bnd := bndOf (evWin ..)`
  (`bindJ_cover`), side events NoColl (`SharpFS.NoCollL`, the shared `collBound` term), guess, `EvFirstAH`; (4) item 4,
  B8.
* Session 32 (merged origin/perf/zk-batch-optimizations at d40a32c7b, claude/lean-j7-stages through a228f6d58 (CBHdr,
  CBHdrJ), claude/lean-j7-closure through c8ef4402c (FinJ), claude/lean-j7-fourcut already in; all clean, merge head
  022707046). Neon 11:28:00Z RULED option (a) on tower FINDING T10 (one shared guess event, `FreshHitQ` on link and
  absorbed-digest targets, `freshHitQ_prob_le_gen`, the ordering lemma).
  **Item 1 DONE** (`FirstCtOrd.lean`, commit 6547d184a, gate j7t-g77 PASSED, SHA-256 c85f3030..33f1): `tgtLA ld ab`
  (link and absorb targets, `tgtLA_card` <= 2(|P|+1)), **`guess_prob_le`** / **`guessJ_prob_le`** (T-bounded
  computation: prH(guess) <= T(T+1)/|D|), `guessTgtJ` (at J: `ldF (forestJ ..)` and `LaterFamJ.absAny`), `tgtF_sub`
  (RunFS.tgtF inside it), **`inorder_abs`**, **`chain_before_abs`**, **`chains_in_cut`**, **`stM_run`** (on the
  whole run's log, A = prover then verifier: no guess, NoCollL, chains logged, `stM = childX τr`). Proposed place in the
  final bound: one global term `(qa+bV+nV)(qa+bV+nV+1)/|Dig|` beside the collBound terms, entering the cover as a
  disjunct of `Xw (k, .first)` (the same event for every k).
  **Item 2, piece 1** (`FirstCtHand.lean`, commit bf2193326, gate j7t-g78 PASSED, SHA-256 4f0cdc2c..5f89): `handCt_none`, `bindSub_St` (single-log `rfl`; comparing
  two logs' bind members by unification timed out, the session-31 kernel hazard again), **`handCt`** (the c_T child's start claim, the statement
  equation `stM P m = childX τ` and the data agreement `datB (cutL P m) x = datB P' x` at the bind's statement give the
  bind alive at the end of `τ` on `P'`), **`handCt_contra`** (bind dead at the end of `τ`: the c_T child's start claim
  false).
  **Session 32 NEXT (in order):** (1) the cover `hacc` at `.inr (k, .first)` with `bnd := bndOf (evWin ..)`: (a) START:
  automatic (`LaterKWin2.lK2_start` at the c_T window, as `bindW_start`); (b) END escaped = the c_T window's keyed
  escape `everSt`: the doomed point is the child's start at `aT` (from `not bnd`: the bind window's start is not
  escaped (`bindW_start`), so its END is not escaped, so the bind is dead at the run chain's draws; then
  `handCt_contra` with `hrun := stM_run` and `hdat` from the bind's roots absorbed before the parent
  (`ExtractW16Chain.cutAt_append`, `chains_in_cut`)), the alive point is the BAT member alive at the end: CARRY
  `FirstVJ.batChain_JV` (BAT alive on the NEST chain `jXC`, read at the block prover's log) to the forest c_T reading:
  the nest chain's items after the rekey `(some kOpen, absorbMsg prevF "b6b-native-rung-parent" parent)` are the c_T
  forest chain's items with the same queries and digests (the forest's c_T start is `prevF`'s start query), so the
  readings agree from the c_T start on (tool: `WinNest.cChain_rel` / `chainFrom_rel'`, generic in two encodings
  with related items whose links are the same query, applied from the rekey's digest; `liftNK_take_len` for counts); the BAT's statement `childX` on the nest prefix equals `stM` at the run's log
  (`stM_run`); its data on the block prover's log equals that on the cut (roots absorbed before the parent); (c) side
  events `Xw (k, .first)`: `EvFirstAH` (`firstAH_code_extract_fail`), `¬ NoCollL` of the run's log (the shared
  collBound term), the guess event `FreshHitQ (guessTgtJ ..)`. (2) item 4 (whole-chain fixture), B8.
* Session 33 (merged origin/perf/zk-batch-optimizations at cc66f817c, claude/lean-j7-closure through 176a11237 (WireVerifyH,
  FinJH, PosJ), claude/lean-j7-stages through d8a4b13ea (CBEvR, LaterXCol), claude/lean-j7-fourcut through 7c6b9b45d
  (LaterXJ); all clean).
  **Item 1 DONE (generic carry)** (`FirstCtCarry.lean`, commit 2e49cc1a2, gate j7t-g79 PASSED, SHA-256 17eb0585..2a19):
  `rungSt_at` (a rung's state reads rung and data only at the statement, across statement types), **`childT_St_of`**
  (the c_T child's state at the c_T header IS the nest child's state at the nest header, given `hm`, `hrun`, the rung
  and data at the statement, the W2 message), `take_shift`/`drop_shift`/`tRem_shift`, **`batCt_carry`** (nest BAT
  member alive on `τN` -> c_T BAT member alive on `τT = τN.drop d`; premises: shift `hdrop`, `hdl`, `hd0` (whole
  steps before the rekey), windows `J.a₂ = d + aT`, `a₃N = d + a₃`, `aT ≤ a₃`, `hm`, `hrun` at `childX (τN.take
  J.a₂)`, data `hd`/`hu` at the bind's statement (First3.bat_st_eq's form), W2 message `hy` on the c_T head reading),
  **`ctEnd_everSt`** (the c_T window escapes at the end: `handL_end` at `csT`, hand-off by `First3.tail_hand`).
  Kernel hazard avoided: every two-log comparison goes through single-log `show` unfoldings.
  **Item 2 REDUCED** (`FirstCtCov.lean`, commit bbe83ead7, gate j7t-g80 PASSED, SHA-256 8fdcabc2..844e): `ctDead`
  (child's start claim false: `handCt_none` / `handCt_contra`, no `hm` needed), **`ctW_ev`** (the window's event via
  `lK2_ev`), **`ctW_evWin`** (= `BindEvJ.evWin` at the run's log and output), `CtFacts` (the run's chain facts at one
  oracle), **`ctCover`** (hcFirst's shape at one block: `∀ G, Acc G → Bad G → Nb G → evWin .. w G ∨ Xw G` from
  `∀ G, Acc G → Bad G → Nb G → Xw G ∨ CtFacts .. G`). hcFirst at k := `ctCover` at `w := .inr (k, .first)`,
  `Acc := RunAcc ..`, `Bad := evFirst ..`, `Nb := ¬ bndOf (evWin ..) k`, `Xw := EvFirstAH ∨ ¬ NoCollL ∨ guess`.
  **Item 3** (`FirstCtRep.lean`, commit 9e332be88, gate j7t-g81 PASSED, SHA-256 bb0c597c..f751): `rep_chain` (a listed `(c, hds) ∈ rep` with `hrep` is a `Chain` of
  logged queries), **`stM_rep`** (`stM_run` from three `rep` memberships). The assembly's open premise is the three
  memberships `(cp, hdsP), (ca, hdsA), (cr, hdsR) ∈ rep G` (TailRepG.HListG's form for c_T) plus `hiP`, `hiA`, `hm`.
  **Session 33 NEXT (in order): discharge `CtFacts` at J off the side events**, one lemma each: (a) `hhd` (head shape
  of the c_T heads, as `BindEvJ.hdShape_hhd`); (b) the guard `hgd` at `sEnt` on c_T under `kT` (closure B's guard
  lemmas, CBEvR); (c) `a₃ < |τ|`, whole steps at `aT`, `a₃` (the c_T heads' parse, `StpOK`); (d) `hrun` at the runF
  log: `stM_rep` at `A := runP Adv vOC` plus the cut frozen from A's log to runF's (a prefix lemma for `cutRd`, as
  `LaterCut.cutRd_hdr`), side events no-guess / NoColl as `Xw`; the rep memberships of the plan/anchor chains (closure
  lane's listing); (e) `hdat` (roots absorbed before the parent: `ExtractW16Chain.cutAt_append`); (f) `hdeadB` from
  `¬ bndOf` and `bindW_start` (the bind window's member identified with `J.bindSub`, its reading with `τr`); (g) `hbat`
  = `batCt_carry` on `batChain_JV`: `hdrop` from `WinNest.cChain_rel` at the rekey's digest, `hd0`, the window
  equations, `hrun` at `τN.take J.a₂` (equal childX: the bind part of the nest reading is the run chain's), data and
  W2 premises; `EvFirstAH` as `Xw`. Then item 4 (whole-chain fixture), B8.
* Session 34 (merged origin/perf/zk-batch-optimizations (already contained), claude/lean-j7-closure (InvR, LaterW2Any,
  LaterXRt arrived), claude/lean-j7-stages, claude/lean-j7-fourcut; all clean). The closure lane's BlkInst4 twin of
  `FinJH.jrun_JH` (ruling 11:56:06Z) has NOT landed yet; the covers below are per oracle and per block, in the shape
  `∀ G, Acc G → Bad G → ¬ bndOf (evWin ..) k G → evWin .. (.inr (k, .first)) G ∨ Xw G`, so they plug into either.
  **Piece (f) DONE** (`FirstCtDead.lean`, commit 8b4421c44, gate j7t-g82 PASSED, SHA-256 2a73fe94..73ea):
  `dead_of_noEver` (one-member hand-off schedule not escaped at the end + member doomed at its start -> member dead at
  the end), **`bindDead_of_nev`** (`hdeadB` at the bind window from `¬ evWin` there, via `lK2_ev`), `BindDoom` (bind
  window facts: start bound, guard at `a₁ - 1`, `a₁ ≤ |τB|`, whole steps at `a₁`, bind's start claim false on the run's
  log), `CtFactsR` (`CtFacts` at `τr := τB`, `P' :=` run log, no `hdeadB`), `ctFacts_of`, **`ctCoverB`**, **`ctCoverJ`**
  (at `JWin5`, `Nb := ¬ bndOf (evWin ..) k`). Root imports b3bfc3715 (FirstCtCarry, FirstCtCov, FirstCtRep, FirstCtDead).
  **Piece (e) DONE** (`FirstCtDat.lean`, commit 815a925a3, gate j7t-g83 PASSED, SHA-256 117ba175..fed4): `cutL_cutAt`, `cutL_prefix`, **`hdat_run`** (FirstCtHand's open
  `hdat`: `chains_in_cut` puts the run chain in the cut, the cut is a prefix, the data frozen on the run root's family
  `hfam` (at jfJL: `BindWin.hdat_forest`)), **`hrd_run`** (`stM_run` + `hdat_run`: the per-message conjunct).
  **Pieces (d)+(e) at the run's log** (`FirstCtMsg.lean`, commit fc79e14f1, root imports 2f3da150a, gate j7t-g84 PASSED, SHA-256 44b21dc8..3569): **`hrd_cov`** (CtFactsR's per-message conjunct
  EXACTLY, at `A := runF ..`, the run chain = the bind window's chain via `chain_chainFrom`; premise `hpl`: per parent
  message, the plan and anchor chains with logged queries, `hiP`, `hiA`, `hm`, fuel).
  **Session 34 NEXT:** (1) `BindDoom`'s last conjunct (the bind's start claim false) from `evFirst` (bad statement:
  `¬ FirstSrcGood` at the bind's statement read on the run's log); (2) `hpl` from the closure lane's `rep` listing
  (`FirstCtRep.rep_chain`), `hqr` from `hrep`, `hfam` from `BindWin.hdat_forest` at jfJL; (3) pieces (a) `hhd`
  (`BindEvJ.hdShape_hhd` on the c_T heads), (b) the guard (closure B's CBEvR), (c) lengths / whole steps, (g) `hbat`
  (`batCt_carry` on `batChain_JV`, `cChain_rel`); (4) assemble `ctCoverJ` + `hrd_cov` + (1)-(3) into `hcFirst` in the
  closure lane's twin shape once posted; (5) joint witness for `handCt`'s premises (reviewer B note); item 4, B8.
  W2 TABLE RULING (coordinator, after 12:06Z, on the later-rung lane's 11:52:05Z finding): ONE table for both sides,
  `Vw2A` (the W2 table at the `absAny` cut, `LaterW2Any.W2GoodA` / `evLaterW2A`). The later lane writes the first-side
  twins as new Later* files (`batChain_JV` at `Vw2A`, FirstVJ:286's statement at `Vw2A`, HrecvJ against the `absAny`
  reader). This lane: (a)-(f) as planned (table-independent; FirstCtDead / FirstCtDat / FirstCtMsg read no W2 table);
  (g) `hbat` and `EvFirstAH` stated at `Vw2A` through those twins, their exact names kept as named inputs until they
  are gated; NOTHING new at `Vw2J`.
  TWIN SHAPE (closure lane's `FinJ4.jrun_JH4`, merged at the session's end): `hcFirst : ∀ k G, RunAcc .. G → evFirst ..
  k (jcAtH (jb4At key domain hs hL b4 G k) fH G) G → ¬ bndOf (evWin C Stp Wd (runP Adv vOCJs ..) chs) k G → evWin ..
  (.inr (k, .first)) G ∨ Xw (.inr (k, .first)) G`. `FirstCtDead.ctCoverJ` gives exactly this per `k` at `Ar := runP Adv
  vOCJs ..`, `C := forestJ R Ks L st hinj hst`, `Stp := stepsF R Ks L off J.W hW hW64`, `Acc := RunAcc ..`, `Bad :=
  evFirst .. (jcAtH (jb4At .. G k) fH G) G`, `Xw := Xw (.inr (k, .first))`; `hrd_cov` at `A := runF C Stp Ar chs`.
  Merges at the session's end: origin (batch 43/44, 4fd070106), closure (FinJ4), stages, fourcut (LaterSide, LaterCovX;
  aed7c2dfb); root-import conflicts resolved keeping both sides, no duplicate lines; merged tree gate j7t-g85 PASSED (4614 jobs, 419 owned witnesses, AXIOMS OK 1150 modules /
  42711 declarations, J4/J5 corpus OK, 0 warnings; SHA-256 441f447d..31f0).

* Session 35 (merged origin/perf/zk-batch-optimizations (abc8e3b04), claude/lean-j7-closure 7c404c2fd (ccc09c361:
  KeySepJ, VSingF), claude/lean-j7-stages ab1f0ad7b (a945dbd4c: CBStg, CBFor2), claude/lean-j7-fourcut 04382e30a
  (c0cc5eac7: LaterRecvA, LaterChainA = the later lane's first-side twins at Vw2A: `LaterChainA.batChain_JVA`,
  `LaterRecvA.hrecv_goodA`); all clean).
  **Item 1 DONE** (`FirstCtSt.lean`, commit 20458a041, root import c02b7163c, gate j7t-g86 PASSED, SHA-256
  62c949c9..4a2e): `bindSub_st_nil` (the bind's state at no rounds IS `FirstSrcGood` of its data), **`bindSt_false`**
  (`evFirst` at block `k` in `hcFirst`'s form `jcAtH (bi.atG .. G) fH G` gives the bind's start claim false at `jB :=
  FirstJ.jfJL .. (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)) .. bi.A (absDigC (chainEncB ..)) ..`, via
  `InclJ.evFirst_atG_src` and `StmtJ.stmt_J`), `runF_log_proj`, **`bindDoom_st`** (BindDoom's last conjunct exactly,
  at the log of `runF C Stp Ar chs`, under `hbiA : bi.A = Ar.bind (ret ∘ fk)`). Named inputs: `hcode` (ExtCode of
  `jB.enc`; `FourCut.D4RX.extCode_encLin`), `htie`, `hn'` (claims fit `wT` on acceptance), `hp` (below), `hbiA`.
  **Item 2 DONE + `hp`** (`FirstCtPl.lean` commit 2c9d681fb, `FirstCtHp.lean` commit ce93580f0, root imports 0c49c5ca7, gate j7t-g87 PASSED: 4623 jobs, 428 owned witnesses, AXIOMS OK 1159 modules / 42851 declarations, 0 warnings, SHA-256 2d8a1c0b..da70): `hLg_runF`, **`hqr_chs`**
  (`hrd_cov`'s `hqr` from `jrun_JH4`'s `hwin` form: a window chain whose heads prefix a listed chain has its queries in
  the run's log, `RunFS.chainOC_queries_sub_forest`), **`hpl_rep`** (`hrd_cov`'s `hpl` from two `rep` memberships per
  parent message, `FirstCtRep.rep_chain`; named: the listing's shape per message `hlist`, `hrep`, `hLg`),
  **`hfam_jB`** (`BindWin.hdat_forest` at `jB`, roots from `PosRd.haR_xOfJP`/`hhR_xOfJP`: `hdrLen + 10 < s ≤ a₁`),
  **`hrd_jB`** (CtFactsR's per-message conjunct at `jB`, `hqr` and `hfam` discharged); **`cChain_forest`** (the forest
  reading of heads `hF` at a root starting at `(key, startMsg domain)` IS the nest `cChain` of `hF.map Subtype.val`,
  `ForestJ.chainFrom_map`), **`rdJ_forest_take`** (`bindSt_false`'s `hp` from the head shape `hF.map Subtype.val =
  nHeads key 0 (vSJ pr o ++ Y) ++ r`, `StmtJ.rdJ_cChain_take`); `hc` comes from `IsLWinK2.root_eq` when the bind
  window's key and domain are the block transcript's.
  **Session 35 NEXT (in order):** (1) piece (a) `hhd` = `BindEvJ.hdShape_hhd` on the c_T and bind heads (named
  `HdShape`), (b) the guard at `sEnt` under `kT` / at `a₁ - 1` under `kB` (closure B's `CBEvR.okrb_J` / `CBBRB`), (c)
  `a₃ < |τ|`, whole steps at `aT`, `a₃`, `a₁` (the heads' parse, `StpOK`); (2) piece (g) `hbat` = `FirstCtCarry.batCt_carry`
  on `LaterChainA.batChain_JVA` (gated, at `Vw2A`: `hdrop` from `WinNest.cChain_rel` at the rekey's digest, `hd0`, window
  equations, `hrun` at `τN.take J.a₂`, data and W2 premises), `EvFirstAH` at `Vw2A` as `Xw`; (3) assemble `ctCoverJ` +
  `bindDoom_st` (with `rdJ_forest_take`, `hc` from `hwB.root_eq`) + `hrd_jB` (with `hpl_rep`) + (1)-(2) into `hcFirst`
  in `FinJ4.jrun_JH4`'s exact form; post its name and named inputs; (4) joint witnesses for `handCt`, FirstCtCarry,
  FirstCtCov, FirstCtRep; (5) item 4 (whole-chain fixture), B8, the census side event (`Xw (.inl .census)` =
  `RunAcc ∧ ¬ CensusOK`, `CBStg.cbCen_cover`): a bound from J's joint tower in the hFirstJ / hLaterJ form (ask the
  later lane for its later-rung bound in that form).
* Session 36 (merged origin/perf/zk-batch-optimizations (444acea32), claude/lean-j7-closure ed8f8ecce (BvJ, HopsJ),
  claude/lean-j7-stages 6037cd15b (CBFix, CBGrd, CBWd); claude/lean-j7-fourcut had nothing new; all clean). The
  closure lane's twin of `jrun_JH4` at `vOCJsF` (FINDING 14 ruling, 12:40:27Z) has NOT landed; `hcFirst_jB` is
  generic in the run prover `Ar` and its output type, so it ports to the twin by instantiation (no change).
  **Item 1 DONE (the assembly)** (`FirstCtAsm.lean`, commit 97d6ee34a, root import 5b48c25bc, gate j7t-g88 PASSED: 4631 jobs, 436 owned witnesses, AXIOMS OK 1167 modules / 42981 declarations, J4/J5 corpus OK, 0 warnings in the new file, SHA-256 2fcc624e..0903): `XwF X0` (guess ∨ collision in the
  run's log ∨ `X0`), **`hcFirst_jB`** (`ctCoverJ` at `J := jB`: hhd / hhdB from `HdShape`, the bind's false start claim
  by `bindDoom_st` + `rdJ_forest_take` with `hc := hwB.root_eq`, the per-message conjunct by `hrd_jB` with `hng`/`hnc`
  from `¬ XwF`), `bad_jb4At` (jrun_JH4's `evFirst` at `jb4At .. b4 G k` IS `hBad`'s form at `bi := b4 k`). Named
  per-oracle inputs (on `Acc ∧ Bad ∧ ¬ bndOf ∧ ¬ XwF`): `GdLen` (both guards, `a₁ ≤ |τB|`, `a₃ < |τT|`, whole steps at
  `a₁`, `aT`, `a₃`; owner: closure B's heads parse under `Wrun` once the two windows' heads are concrete),
  `BindHd` (bind heads = `nHeads key 0 (vSJ pr o ++ Y) ++ r`, parse, fit; owner: whoever fixes the bind window's
  heads, closure B), `MsgIn` (`hrd_jB`'s `s`, fuel, `hpl`; `hpl` via `hpl_rep` from the closure lane's `rep`),
  `hbat` (this lane, piece (g)); window-level `hw`, `hwB`, `HdShape` x2, `hwin`; `hcode`, `htie`, `hn'`, `hbiA`.
  Census request posted to the later-rung lane (hLaterJ at jrun_JH4's instance, `W2GoodJ` at `Vw2A`, joint tags).
  Coordination entries 12:52:03Z (item 1, exact name and named inputs with owners) and 12:52:04Z (census request
  to the later-rung lane: `hLaterJ_inst` at jrun_JH4's instance, `W2GoodJ` in `W2GoodA` form, joint tags).
  **Item 2, first sub-piece of (g)** (`FirstCtCx.lean`, commit 34597624a, root import 965b04230, gate j7t-g89 PASSED: 4632 jobs, 437 owned witnesses, AXIOMS OK 1168 modules / 42990 declarations, J4/J5 corpus OK, SHA-256 51871204..9220): `cRd_append_frozen` (a reader that
  has read its rounds is frozen under appending, `foldl_cRdStep_frozen`), **`childX_append`**, **`childX_prefix`**
  (`childX` is fixed once `a₁ ≤ |hdr|` and the bind reader has read its rounds on `hdr.drop a₁`). Use: `hrun` of
  `batCt_carry` = `hrd_jB`'s `stM = childX τB` + `childX_prefix` with `τB <+: τN.take J.a₂`.
  **Session 36 NEXT (in order):** (1) piece (g) `hbat` (remaining: `τB <+: τN.take J.a₂` and the bind round read on
  `τB`, then the carry itself): `FirstCtCarry.batCt_carry` at `J := jB` (= LaterChainA's
  `jJW` when `A := bi.A`, `xW2 := xW2D .. (Vw2A ..)`, `coef := jcCoefJ ..`, `bi.jp.P = jPk ..`), `τN := jXC`,
  `a₃N := n1J + n2J + wB`, `labB := jfBatLab (some kOpen)`, `P' := (bi.A.runLog G).2 ++ Rl`, `hN` from
  `batChain_JVA` (`¬ EvFirstAH` from `X0`). `hrun`: `childX` reads only `hdr.take a₁` and the bind's one round from
  `a₁` (FirstFS.lean:260), so a lemma "childX equal on two headers agreeing through the bind's round" plus
  `hrd_jB`'s `stM = childX τB` and τB, τN agreeing before the rekey (`cChain_forest` on both, same key and domain)
  gives it; `hdrop` from `WinNest.cChain_rel` at the rekey's digest; `hd`/`hu` data at the bind's statement
  (`hrd_jB`'s second conjunct, `First3.bat_st_eq` form); `hy` the W2 message on `P` vs `P'` (`gYlog` stability).
  (2) joint witnesses (`handCt`, FirstCtCarry/Cov/Rep); (3) item 4 whole-chain fixture; B8; (4) census: hFirstJ at
  jrun_JH4's instance against the later lane's posted `W2GoodJ`.

* Session 37 (merged origin/perf/zk-batch-optimizations (up to date), claude/lean-j7-closure (FinJ4F, VLogF, CBTw),
  claude/lean-j7-stages (CBPfx); claude/lean-j7-fourcut up to date; all clean, no duplicate root imports).
  **Closure B's request (12:53:12Z) answered** (`CtMark.lean`, commit 1ec50e81c, root import 59a4cc8d1, gate j7t-g90
  PASSED: 4637 jobs, 442 owned witnesses, AXIOMS OK 1173 modules / 43073 declarations, 0 warnings, SHA-256
  09540bf3..17b6): `MkTDisj`, `MkTCov` (closure B's two conditions exactly), **`mkT_none`** (two blocks' heads equal on
  some outputs past `s`: no marker), **`mkT_none_unif`** (block-uniform heads `hdT k o = g (sel k o)`); fixtures
  `fxMkT_ok` / `fxMkT_none`. J's c_T items carry no block index (shared root `(some kOpen, firstOpeningProfile)`,
  parent digest, one shape's geometry, data absorbs; `firstT0`, `firstStartT`, `blockT3`, native.rs:579-589), so the
  ruling's per-block restriction is not a fixed range. **FINDING T11** (log 13:07:29Z): `hdT k` is not definable at
  FinJ4F's output (the parent digest and the bind's draws are oracle answers inside the replay, not in `JOut`); options
  T11-a (closure lane twin recording per block `cx` and the bind's draws; then `hdT` = lifted nest steps after the
  rekey, `hdShape_lift`; RECOMMENDED), T11-b (log-reading range via `parRd`, RunFS change), T11-c (absorb the block
  index on c_T: protocol change, Victor), T11-d (keep 26x = 2^-94.3: FOR VICTOR). The coordinator's 13:05:42Z ConstJ
  condition (ii) ("tower windows stay on their own block's c_T chain") depends on T11's resolution.
  FinJ4F check: `hcFirst_jB` instantiates at `jrun_JH4F`'s `hcFirst` unchanged (generic in `Ar`, its output type; `C`,
  `Stp`, `Xw` generic in jrun_JH4F).
  **Session 37 NEXT (in order):** (1) wait for T11's ruling; with T11-a, `hdT` and `HdShape` (this lane, from the twin's
  recorded values), then (g)'s `hdrop` by `WinNest.cChain_rel`; meanwhile the (g) parts not reading `hdw`: the bind
  reading `τB` (heads from `BindHd`: `nHeads key 0 (vSJ pr o ++ Y) ++ r`) a prefix of the nest reading `τN.take J.a₂`
  (same root, related heads up to the bind's squeeze; `cChain_forest`, `WinNest.cChain_rel`), hence `hrun` by
  [NOTE: `BindHd`'s `Y` is only parse-constrained; the prefix needs `Y = bindAb o ++ [.sq wT] ++ Y'` (a named head-form
  premise for closure B's bind heads), and `τN`'s first segment is `seg1` of `segsJ` (`SegJ.lean:198`)]
  `childX_prefix`; data `hd`/`hu` (`hrd_jB`'s second conjunct), `hy` (`gYlog` stability); (2) joint witnesses
  (`handCt`, FirstCtCarry/Cov/Rep, `hcFirst_jB`); (3) item 4, B8; (4) census bound against ConstJ's `sideN` budget
  (later lane's answer to 12:52:04Z not yet posted at 13:07Z).

## Remaining plan (handoff for the next session of this lane)

**Session 14 NEXT, in order (the claims reader is DONE: `clJ`, `clJ_run` in `ClaimsRd.lean`):** (1) item 6, the
inclusion at the bridgeH `fH`, in a new file: on `evFirstSrc`'s event at `(jcAt4H (bi k) fH G).atG ..`, with `A₀ :=
wrapJ (bi.A) ..` (`wrapJ_run`), `nxt := nxtOf .. segsJ`, show `first_fs_adapt3`'s event (or `EvFirstAH` / the W2
extraction event). Parts: (a) heads = `segHeads segsJ` (`adaptHeads_J` with `segOK_J`); (b) the chain conjuncts
(`tRem .. = some 0` at `a₁`, `a₂`, `a₃`, `a₃ ≤` length, `rdAlive` of the BAT) from `win_exec`'s `WinC` and
`seg1_state`/`seg2_state`; `win_exec`'s `hv` is `JAccW`'s last conjunct (`towerStep` at the bridgeH `fH`); (c) the
statement: `not_src_xOfJ` at `cl := clJ pr key domain off k hdrLen`, `hacc := clJ_run` fed by `rdJ_prefix` (Y = the
bind's steps) and `seg1_state`'s second conjunct (the chain's block part read through `toTE (toTK ..)` IS
`(opTrace ..).map (keyE ..)`), so `rdJ <+: chain.take a₁` needs `|stpsOps (vSJ pr o)| ≤ a₁` (fixed by the profile's
shape on acceptance); `hV := vxLog_run` (the wrapper's log starts with `bi.A`'s); `hn` (the tower list fits `wT`);
the roots: use `xOfJP` (positional, `PosRd.lean`) with `posRoot_A`/`posRoot_H` (no header condition; `hdrRoot`
could read a prover-chosen header absorb); (d) the tie: `hFirst_of_srcJ`. (2) item 7 (whole-chain fixture at positive probability); (3) the sharp lift: the closure lane's
`SharpFS.chain_sound_wide_seq_sharp` landed (log 05:51:26Z, branch claude/lean-j7-closure): merge it, then sharp twins
of `first_fs3`/`first_fs_nest3`/`first_fs_adapt3` in a new file (charge `q'` = prover queries whose traced chain
reaches `s`); NOTE for its `hlong`: the closure lane's FINDING (log 05:58:57Z, item 3) that `hlong` at the "own
queries" count is not provable for its replay prover applies to our wrapper too (`wrapJ` runs `jcSrcOC` and the
rung's `F.dec`/`F.qd` queries, unconstrained `FirstOC` queries may extend a chain of the same encoding past `s`):
read Neon's ruling on that finding before writing the sharp first rung; (4) B7, B8.

Exported for the closure lane's `bi` constructor (signatures pinned in 9f0b90d60):
`CsTie coef enc e Vx csX` (`Vx : Cuts3 L → RootsO → (Fin kr → Bool) → ι → K`; witness `tieCsX coef enc e Vx io`) and
`W2GoodB key domain jp A U enc e rowOf colOf Vw2` (`Vw2 : List (QB L × Dig) → Dig → R → ι → K`, read at
`(A.runLog G).2` and the verifier's W2 root). `hFirst` reduces to `prH evFirstSrc ≤ εfirst k` (`hFirst_all_of_src`),
`hLater` to `prH evLaterW2 ≤ εlater k` (`hLater_of_w2`).

1. **B3 `Vx` concrete: DONE** (`Lib/SegmentRun/JTowerSound/Vx.lean`, see the log below). Exports for the closure
   lane: `Vx := VxJ tags L h64 dA dH pos kr rows` (A's words then H's, `srcTab`; `dA = G.a.codeLog`, `dH =
   G.h.codeLog`, `rows = G.a.rows + G.h.rows`, `kr = G.k`, `pos : ι → ℕ` the code positions) and
   `Vw2 := Vw2J tags L h64 lbl rd pos depth` (`lbl` = the W2-root label, `rekeyR_w2Root_block`).
2. **B5 first-rung FS assembly: DONE as the generic bound `first_fs`** (`FirstFS.lean`, above); what B4 must supply
   for J: `hdat` and `hgy` on `nestEncB` (J's `xOf₁` reads the roots and claims from the first `s` header entries;
   `vxLog_stable`, `gYlog_stable_of_cRd`), `StepsOK` (`stepsN_ok`), and `evFirstSrc ⊆` `first_fs`'s event ∪ the two
   extraction events. Original plan text follows. (300-600): instantiate `CodeHandoffStep.fs_code_handoff_log_pos_step` with
   `c₁ := bindCSub` (`B6bFirstFS`), `c₂ := rungCSubLog` (`B6bFirstLog`), `C := nestEncB` (`B6bFirstChain`), `hS` from
   `stepsN_ok`, `hR₁/hR₂` from `bindCSub_rbr`/`rungCSubLog_rbr`, `hsk` from `rungCSubLog_sk`, `hrd₂` from
   `rungSt_log_stable` + `gYlog_stable_of_cRd` + `hroot_of_cRd`, `hhand` from the bind's output statement = the
   child's `Good`. Result: `q·εmax + (εbind + (kf+3)·εrung) + collBound(q+ℓ+1) Dig + collBound(q+ℓ+2) Dig` on the
   chain event "bind enters with `¬FirstSrcGood`, child alive at the end". **B3 finding for B5:** the bind's and the
   rung's statements must read the source table from the LOG (`vxLog` on `proverLog A P` at the roots the header
   names; `vxLog_stable` is `hrd₁`'s table part, `vxLog_run` identifies it with `VxJ (cutsOf ..) (rootsOf ..)` on the
   run's own log). `rungCSubLog` lets only `gY` depend on the log, its `dat` (the rung's `V`, `u`, `T`) is fixed, so
   `hhand` (the rung's start `Good` = the bind's output statement on the SAME `V`) needs `rungCSub` with `dat P` and
   `gY := gYlog .. (proverLog A P)`, and `hrd₂` then combines `vxLog_stable` with `rungSt_log_stable`. Do NOT use `first_nest_sound*`,
   `first_path_sound*`, `first_path_sound_round` (D103-vacuous).
3. **B4 executable → chain** (remaining 500-1500 ESTIMATE). DONE: `first_fs_nest` (`FirstNest.lean`); tools
   `runSteps_nest`/`runOps_nest` (`NestOps.lean`), `adaptOC` (`Adapt.lean`), `vSJ_nest` (`NestPre.lean`);
   session 6: **`first_fs_adapt`** (`FirstAdapt.lean`: the bound for the adaptive prover, `q + 1 + n·w` queries),
   **`wJ`/`offJ`** with `stpOK_vSJ_bind_off`, `stpOK_rung_off` (`Widths.lean`: item (b) except the child CSub's
   `R₂` itself), **`adaptHeads_eq_nil`** (`AdaptEq.lean`: adaptive heads = a list reproduced by `nxt`).
   Session 7: **`nxtOf`/`adaptHeads_of_stable`** (`NxtDet.lean`: (a)'s generic half; `nxtJ := nxtOf S hfJ` for J's head
   program `hfJ`, the prev digests `anchorPrev`/`contextPrev`/`firstPrev` carried in the prover's output by a wrapper
   prover that queries them, so `hfJ` reads only `o` and `τ`), **`r2w_round`** (`ChildW.lean`: (b')'s widths), and the
   **BAT-round reader gap** (`rdAlive_two_absorbs`, log above): (d) waits for a ruling on fix (E) or (F).
   **Next session ((E) ruled 03:35:30Z; E1 DONE as `Hand3.jfs_handoff3_fam`):** (E1) a three-sub-protocol `jfs_handoff3_fam` (copy `jfs_handoff_fam`,
   `FirstFS.lean` 84-176, with `handCs3 := [c₁ withRel handRel c₂, c₂ withRel handRel c₃, c₃]` and a `handCs3_frame`
   modelled on `CodeHandoff.handCs_frame` (`CodeHandoff.lean:72`), via `fs_code_chain_sound_sched_log_pos_step`);
   (E2) `JFirst` gets the BAT sub-protocol: `c₂ := rungCSub` with `kr + 2` rounds (`rbrWide_take`), `c₃` one round at
   window `a₃` (the BAT label absorb, its message), statement `(childX (hdr.take a₂), the c₂ reading of hdr.drop a₂)`,
   state `stTail (kr + 2) rungSt` (`rbrWide_tail`), hand-off by `stTail_nil`; (E3) `first_fs3`, `first_fs_nest3`,
   `first_fs_adapt3` as the existing chain of wrappers (the bound gains nothing: `Σ n·ε` is unchanged,
   `(kr + 2)·εR + 1·εR`). ESTIMATE 300-600.
   **E2/E3 DONE (session 8): `first_fs3`, `first_fs_nest3`, `first_fs_adapt3` (`First3.lean`, `Adapt3.lean`). Use
   these from here on: the inclusion (d) targets `first_fs_adapt3`'s event, `rdAlive (batJ a₃ labB P)` with `a₃` the
   index of the BAT label absorb and `labB` its label; state the final `hFirst`/`hLater` so they instantiate at the
   bridgeH lane's `fH` (log above).**
   **Session 12: tie ruling (a) DONE (`RoleTie.lean`); item 4 DONE except the claims reader (`XOf.lean`; choose
   R1/R2, log above; R2 recommended). NEXT: the claims reader (R2: log-read claims variant of `first_fs_adapt3`),
   then (5) the whole-window statement at `wrapJ`, (6) the inclusion (statement part: `not_src_xOfJ`; tie part:
   `hFirst_of_srcJ`), (7) the whole-chain fixture; keep the query count symbolic for the closure lane's sharp FS lift
   (Neon 05:16:00Z) and apply it in a new file when it lands.**
   **Session 11: 3c-3f DONE (`SegExec`, `SegPt`, `SegBat`, `Wrap`, log above). NEXT, in order: (4) `xOf₁` for J
   (claims and roots from the header's first `s` entries); (5) the whole-window statement: at the wrapper `wrapJ`, on
   `evFirstSrc`'s event (JAccW at `G`), the adaptive heads `adaptHeads_J` are `segsJ`'s and the chain is the executable
   trace (`seg1_state`, `exec_seg2_chain`, `seg3_chain`; the wrapper's `prev`/`src`/`rung` values = the executable's via
   `wrapJ_run`, `rungI_run`, `jcSlotsLoopOC_run`); (6) the inclusion `evFirstSrc ⊆ first_fs_adapt3's event ∪ EvFirstAH ∪
   W2 extraction`, at the bridgeH `fH` (`jcAt4H (bi k) fH Gr`, `End4.jrun_knowledge_4cNH`), giving `hFirst`; (7) the
   whole-chain fixture; then B7, B8.**
   **Session 10: items 1-2 DONE (`segsJ`, `segOK_J`, `adaptHeads_J`, `SegJ.lean`); item 3 parts 1-2 DONE (`seg1_state`,
   `tgtJ_seg1`, `seg2_state`). NEXT, in order: (3c) the executable after segment 1 is `runOps` of `s2 P o tgt`'s operations (`firstStartT`'s target/mask absorbs, `ε` = `challengeFp2`,
   `foldRounds`'s absorbs/squeezes = `foldStps (foldAb o)`, the W2 absorb, `challengeIndices` = `idxCnt` squeezes, so
   `m2 = idxCnt checks checks`); (3d) `ptJ`, `posJ`, `gensJ` = the executable's (`foldRounds_digs`, `idxLoop_digs`,
   `oldCols` without guards = `gensJ` when every guard passes); (3e) segment 3 is the run of `blockT3` then `draws`'s
   label and `1 + 2·|gens|` squeezes; (3f) the wrapper `JHd` (a `jOpsOC` replay for `va`/`vh`/`src` and the three
   `prev` queries) and its query count; then items 4-7 as below.**
   **Session 9: (a) is now in SEGMENT form (`HeadSeg.adaptHeads_seg`; readers `ChainRead.lean`); the segment list
   S1-S10 is in the log above. Next: define `segsJ` (S1-S10), prove `SegOK`, and the per-segment executable agreement.**
   OPEN, in order: (a) **`nxtJ`**: J's verifier's next head as a function of the prover's output `out` and the chain
   so far: the heads of `vSJ pr out` (`nHeads key 0 ..`), then the bind (`bindBlock`: four absorbs, the `wT` draw run),
   the anchor and context hand-offs and their absorbs (the `prev` digests and `t.state`/`t.counter` read off the chain's
   last digest and length), `firstT0`/`firstStartT`'s absorbs (`tgt` = `claimBatch` of the draws read off the chain),
   `ε`, the fold rounds, the W2 root, positions, `blockT3`'s absorbs (from the positions and opened columns), the BAT
   label and run, as `rungStps`; then `hpre`/`hstop` of `adaptHeads_eq_nil` against the executable heads (the
   executable transcript states are the chain digests: `runOps_nest`, `absorb_std`/`squeeze_std`/`handoff_chain`),
   and `hnx` (header items width 1: `wJ_lt`); (b') the child config `J.R₂`'s round widths = `wJ` at `c + oJ`
   (`rungRdCode`), `hhd` and `s < a₁`; (c) **xOf₁** for J (claims and roots from the header's first `s` entries:
   `hdrRoot` or Astra's `block_root_positions`, copy with attribution); `Cf`/`vf` = `towerC coef`/`towerV U` recomputed
   from the header; (d) **the inclusion** `evFirstSrc ⊆ first_fs_adapt`'s event ∪ `EvFirstAH` ∪ W2's extraction event
   (`vxLog_run`, `firstBlockReplay_eq_some_iff`, outgoing W2 weights = `nextVal`, J5 open item; B2 coef =
   `claimTerms` inside (c)/(d)); premises `hsq` and "header absorbs not hand-off-shaped" NAMED (Neon 02:53:00Z);
   (e) the whole-chain-event fixture at positive probability.
4. **B7 later rungs** (2000-4000): bound `prH evLaterW2`: `laterChain_eq_some_iff`, `replay_eq_some_iff`,
   `verifyBase_ok_iff_J2` (`B6bTowerExecSpec`) read as `rung_rbrWide` for W2→W3, W3→W4 (`binLaterRung_ok`) and a new
   BASE `RbrWide` (from `lambda_round`, `col_round`); schedule with hand-offs on the child chain; the W2 root is the
   one in `w2HandOf` (Astra's requirement, kept by `evLaterW2`).
5. **B8 J's tower**: the same at `jointVerifyX`/`firstJoint` with `W2GoodJ` (single source, `tags .joint`).
* 6e661d786: gate convention `nonVacuitySpec`/`nonVacuity` in `ZK60.Lib.SegmentRun.JTowerSound` (Goldilocks, `μ = ι =
  Fin 1`, `enc = id`, zero tables, `U = 1`: `CsTie` holds and, for every `P`, `¬TowerTrue` and `¬FirstSrcGood`) and in
  `ZK60.Lib.SegmentRun.JTowerSound.W2Good` (`BatchGood` holds for the zero batch, fails for target `fp2U`);
  `src_fixture_ne`, `batchGood_fail_ne` (any `U ≠ 0`). Gate g2 (`cargo zk lean`, advisory skipped) on 6e661d786:
  PASSED; build `d06ef78c7d4e`, nonvacuity `91b3a4f351d1` (34 owned typed witnesses). The first gate g1 on 9f0b90d60
  had FAILED only for the missing `nonVacuitySpec`/`nonVacuity` exports (fixed here). Root import lines needed:
  `import ZK60Formal.Lib.SegmentRun.JTowerSound`, `import ZK60Formal.Lib.SegmentRun.JTowerSound.W2Good`.
