/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, part 1: **the first rung's
executable values on a generic acceptance, generic in the Merkle leaf rule** (the base of the leaf-rule twin of the
`hcFirst` chain `BatAccG` .. `BatFldSG`).

S's block instances carry the block parameters `jPkR lrV2`, the mask check `maskFieldR lrV2 tag 23` and the first rung
`firstBlockR lrV2` (`SBHBr.fHS`). The v1 chain states its acceptance facts at `maskField` and `firstBlock`, so it cannot
be applied at S. Here the same facts are stated for EVERY leaf rule `lr`:

* **`firstBlockReplayR_eq_some_iff`**: the twin of `B6bFirstExecSpec.firstBlockReplay_eq_some_iff` (the first rung
  accepts exactly when its guards, batch, fold, positions, column loop `oldColsR lr` and BAT accept);
* **`t5_vSJR`**: the twin of `W2HandJ.t5_vSJ` at `maskVerify = maskFieldR lr tag S` (the transcript after the slot
  loop and the mask check is `runOps` of `vSJ`; from `RtIncLJ.rt_mask_trR`);
* **`jAccWG_tvR`**: the twin of `BatAccG.jAccWG_tv` (on `JAccWG LC` the generic tower verifier accepts on the
  transcript after `vSJ`, at the installed first rung `firstBlockR lr`);
* **`acc_of_tvR`**: the twin of `BatAccG.acc_of_tvG` (the bind and the first rung's replay at `cxJ`);
* **`win_execFR`**: the twin of `BatW2G.win_execFG` (every executable value of the first rung, the column loop read
  as `oldColsR lr`).

Each conclusion is word for word the v1 one with `firstBlockReplay`, `oldCols`, `maskField` replaced by their
leaf-rule twins; the proofs are the v1 proofs. At S: `lr := lrV2`. No premise carries a conclusion; no bound is
touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatAccG`'s (an accepting generic verifier at `SBVer`'s fixture; failure
control: the refusing later chain accepts nothing), and the leaf-rule replay's own failure control `fxReplayR_none`
(without audited claims the first rung at any leaf rule refuses).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatW2G
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRA

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights Role claimBatch draws foldRounds BlockSrc canon NIt NItB
  firstT0 firstStartT drawFields blockT3 BlockCfg Batch LaterTail bindBlock context decodeTower FirstRungP
  FirstBlock FirstGeo firstBatchW guard_some_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule oldColsR firstBlockReplayR firstBlockR maskFieldR)
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (splitLast_concat)
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (firstBatchW_gw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG towerStepG JAccWG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatAccG (towerVerifyG_first)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)
open ZK60.Circuit (GF)

/-! ## 1. The first rung's replay at a leaf rule -/

section Replay

variable (lr : LeafRule) (H : HIn → Dig) (tags : Role → MTag)

/-- **The first rung accepts at leaf rule `lr`, with W2 batch `b2`, exactly when** its guards, batch, fold, positions,
column loop `oldColsR lr` and BAT accept (the twin of `firstBlockReplay_eq_some_iff`). -/
theorem firstBlockReplayR_eq_some_iff (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) (b2 : Batch) :
    firstBlockReplayR lr H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = some b2 ↔
      (src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true) ∧
      ∃ tgt ts, claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = some (tgt, ts) ∧
        p.fold.rounds.length = G.k ∧ (0 < G.a.checks ∧ G.a.checks ≤ G.a.pads ∧ G.a.pads ≤ G.a.width) ∧
        canon p.fold.maskSum = true ∧
        ∃ eps t1, (firstStartT H G (firstT0 H kOpen G parent) aRoot hRoot tgt p.fold.maskSum).challengeFp2 H
            = (eps, t1) ∧ (canon eps = true ∧ (allowZero = true ∨ eps.isZero = false)) ∧
          ∃ point ptarget t2 c', foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul tgt)) t1 []
              = some (point, ptarget, t2, c') ∧
            ∃ pos t3, (t2.absorb H (ascii "b6b-bind-w2-before-old-positions") p.w2Root.toList).challengeIndices H
                G.a.checks G.a.domain = some (pos, t3) ∧ pos.length = p.cols.length ∧
              ∃ gens, oldColsR lr H tags G aRoot hRoot point pos p.cols = some gens ∧
                firstBatchW H nttLog G.a G.uWords G.w2 (blockT3 H t3 ptarget gens) (ascii "b6b-w2-bat-weights") eps
                  ptarget point ts gens allowZero = some b2 := by
  unfold firstBlockReplayR
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Prod.exists,
    Option.some.injEq]

/-- **Failure control**: without audited claims (`src.a = []`) the first rung refuses at every leaf rule. -/
theorem fxReplayR_none (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) (src : BlockSrc)
    (hsrc : src.a = []) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    firstBlockReplayR lr H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p = none := by
  cases h : firstBlockReplayR lr H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p with
  | none => rfl
  | some b2 =>
    exact absurd hsrc ((firstBlockReplayR_eq_some_iff lr H tags G kOpen nttLog allowZero src parent ws aRoot hRoot p
      b2).mp h).1.1

end Replay

/-! ## 2. The transcript after `M` at a leaf rule -/

section Tr

variable {L : ℕ} (lr : LeafRule)

/-- **The transcript after J's accepting slot loop and the leaf-rule mask check is `runOps` of J's run through `M`**
(the twin of `W2HandJ.t5_vSJ` at `maskVerify = maskFieldR lr tag S`). -/
theorem t5_vSJR {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (key : Option Dig) (domain : List UInt8)
    (G : QB L → Dig) (out : JOut) (hPm : J.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape J.P i).2.2) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t4 t5 : Tr)
    (hWl : slotsLoop (liftH G) J.P bga.1 bga.2.1 bga.2.2 [] 0 out.2.slots {}
      (jHdr (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)) = .ok (rs, acc, t4))
    (hmv : J.P.maskVerify (liftH G) out.2.maskRoot (acc.fs ++ acc.hostFs) out.2.maskOpen t4 = .ok t5) :
    t5 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out)) := by
  have htM : t4 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH out) := by
    have := Link.slotsLoop_tr (liftH G) J.P _ _ _ out.2.slots [] 0 {} _ rs acc t4
      (fun i hi => by simpa using hd1 i hi) hWl
    rw [this, jHdr_eq, jAllOps, runOps_append, runOps_append]
  rw [hPm] at hmv
  rw [(ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ.rt_mask_trR lr pr.tag pr.S (liftH G) _ _ _ _ _ hmv).1, htM, vSJ,
    Link.stpsOps_append, Link.stpsOps_opsStps, runOps_append]

end Tr

/-! ## 3. `JAccWG` hands the tower verifier the transcript after `vSJ`, at a leaf rule -/

section Acc

variable {L : ℕ} (lr : LeafRule) (LC : (HIn → Dig) → LaterCh) {SrcC : Type} (key : Option Dig)
  (domain : List UInt8) (Jp : JParams SrcC FirstRungP) (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ)
  (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp)
  (hPm : Jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
  (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlockR lr (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags)
  (hcf : Jp.cfg = C) (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR)
  (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **On the generic acceptance the generic tower verifier accepts on the transcript after `vSJ`** at the installed
first rung `firstBlockR lr` (the twin of `BatAccG.jAccWG_tv` at leaf rule `lr`). -/
theorem jAccWG_tvR (hWa : JAccWG LC key domain { Jp with first := f } k hdrLen G out bga rs acc) :
    ∃ bytes t', out.1.2 = some bytes
      ∧ towerVerifyG (liftH G) (LC (liftH G)) tags C (firstBlockR lr (liftH G) tags Gf kOpen nttLog z src expand)
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out))) aR hR va vh bytes
        = some t' := by
  obtain ⟨-, -, t4, t5, bytes, t', hWl, -, hmv, hb, hts⟩ := hWa
  have h5 := t5_vSJR lr pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
  refine ⟨bytes, t', hb, ?_⟩
  unfold towerStepG at hts
  rw [splitLast_concat] at hts
  simp only [Option.bind_eq_bind, Option.bind_some] at hts
  rw [← h5, ← hrA, ← hrH, ← hva, ← hvh, ← hf, ← htg, ← hcf]
  revert hts
  cases hbal : balanceOk Jp.P.logupSumClaim
  · intro hts
    simp at hts
  · intro hts
    simp only [hse] at hts
    simpa using hts

end Acc

/-! ## 4. The bind and the first rung's replay at `cxJ`, at a leaf rule -/

section Cx

variable {L : ℕ} (lr : LeafRule) (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type}
  {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp)

/-- **An accepting generic tower verifier at the leaf-rule first rung accepts the first rung at `cxJ`** and the bind's
draws (the twin of `BatAccG.acc_of_tvG`). -/
theorem acc_of_tvR (lc : LaterCh) (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG (liftH Gr) lc tags C (firstBlockR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src expand)
      outer o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (t : Tr) (parent : Dig) (ws : List Fp2) (b2 : Batch),
      bindBlock (liftH Gr) P.kOpen outer o.aRoot o.hRoot o.va o.vh P.zB = some (t, parent, ws)
      ∧ firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) ws
        o.aRoot o.hRoot o.rung = some b2 := by
  obtain ⟨fp, tail, trial, parent, ws, b2, hd, hb, hf⟩ :=
    towerVerifyG_first (liftH Gr) lc tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t' hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  have hpar := bind_parent (liftH Gr) domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplayR lr (liftH Gr) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH Gr) C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx (liftH Gr) domain pr P o (anchorPre (liftH Gr) P.kOpen pk), hfp] at hf'
  exact ⟨trial, parent, ws, b2, hb, hf'⟩

end Cx

/-! ## 5. The first rung's executable values at a leaf rule -/

section Exec

variable (lr : LeafRule) (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **`BatW2G.win_execFG` at the leaf-rule first rung**: every executable value of the first rung on an accepting
`towerVerifyG lc` at `firstBlockR lr`, the column loop read as `oldColsR lr`. -/
theorem win_execFR (lc : LaterCh) (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps H (Tr.newKeyed H domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr H P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG H lc tags C (firstBlockR lr H tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (ws : List Fp2) (tb : Tr) (tgt : Fp2) (ts : List WTerm) (eps : Fp2) (t2 : Tr) (point : List Fp2)
      (ptarget : Fp2) (t3 : Tr) (c' : List Fp2) (pos : List ℕ) (t4 : Tr) (gens : List (ℕ × Fp2 × Fp2))
      (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t5 : Tr) (wg : List Fp2),
      drawFields H (runOps H (Tr.newKeyed H domain P.key)
        (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)
      ∧ claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts)
      ∧ (firstStartT H P.G (firstT0 H P.kOpen P.G
          (ctxTr domain pr H P o (anchorPre H P.kOpen pk) (Tr.newTagged H (ascii "b6b-native-tower-plan") P.kOpen)).state)
          o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 H = (eps, t2)
      ∧ foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 []
          = some (point, ptarget, t3, c')
      ∧ (t3.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
          H P.G.a.checks P.G.a.domain = some (pos, t4)
      ∧ oldColsR lr H tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens
      ∧ draws H (blockT3 H t4 ptarget gens) (ascii "b6b-w2-bat-weights") ptarget gens P.z = some (sc, tg, ps, t5)
      ∧ o.rung.fold.rounds.length = P.G.k ∧ 0 < P.G.a.checks ∧ canon o.rung.fold.maskSum = true
      ∧ pos.length = o.rung.cols.length
      ∧ generatorWeights nttLog P.G.a P.G.uWords P.G.w2 ps = some wg := by
  obtain ⟨fp, tail, trial, parent, ws, b2, hd, hb, hf⟩ :=
    towerVerifyG_first H lc tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t' hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  obtain ⟨-, hws⟩ := bind_blk H domain pr P o outer houter hwT P.kOpen P.zB trial parent ws hb
  have hpar := bind_parent H domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplayR lr H tags P.G P.kOpen nttLog P.z o.src
      (context H C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx H domain pr P o (anchorPre H P.kOpen pk), hfp] at hf'
  obtain ⟨-, tgt, ts, hcb, hkr, ⟨hch, -, -⟩, hm0, eps, t2, heps, -, point, ptarget, t3, c', hfr, pos, t4, hpos, hlen,
    gens, hold, hbat⟩ := (firstBlockReplayR_eq_some_iff lr H tags P.G P.kOpen nttLog P.z o.src _ ws o.aRoot o.hRoot
      o.rung b2).mp hf'
  obtain ⟨sc, tg, ps, t5, wg, hbt, hgw⟩ := firstBatchW_gw H nttLog _ _ _ _ _ eps ptarget point ts gens P.z b2 hbat
  exact ⟨ws, trial, tgt, ts, eps, t2, point, ptarget, t3, c', pos, t4, gens, sc, tg, ps, t5, wg, hws, hcb, heps, hfr,
    hpos, hold, hbt, hkr, hch, hm0, hlen, hgw⟩

end Exec

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatAccG`'s (an accepting generic verifier at `SBVer`'s fixture;
failure control: the refusing later chain accepts nothing); the leaf-rule replay's own failure control is
`fxReplayR_none`. No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatAccG.nonVacuitySpec.Fixture
  premises x := BatAccG.nonVacuitySpec.premises x
  honestAccepts x := BatAccG.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatAccG.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRA
