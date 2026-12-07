/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (ruling J7b-2 (a): the block verifier generic in the later chain `lc`),
the first step of the `evFirstG` restatement of `hcFirst`: **the first rung's part of a tower-generic acceptance**.

The forest-native `hbat` (`BatFstJ.hbat_jBF`) and the record prefix (`BatRecT.termT_tow`) read J's acceptance only
through the tower verifier's decode, bind and first rung replay. At the generic verifier `SBVer.towerVerifyG lc` these
three steps are the same as at v1; only the later chain differs. This file gives them for every `lc`:

* **`towerVerifyG_first`**: an accepting `towerVerifyG lc` decodes, binds and accepts the first rung (the later chain's
  value is not read);
* **`jAccWG_tv`**: on `SBVer.JAccWG LC` (the bundle's acceptance in `evFirstG`) the generic tower verifier accepts on
  the transcript after `vSJ` at the installed first rung (the twin of `W2HandJ.jAccW_tv`);
* **`acc_of_tvG`**: an accepting `towerVerifyG lc` accepts the first rung at `BatTwJ.cxJ` and the bind's draws (the
  twin of `BatRecT.acc_of_tv`, the `hacc` premise of `BatRecT.termT_tow`);
* `towerVerifyG_first_v1`: at `lc := laterChain` the statement is the v1 one (`SBVer.towerVerify_eqG`).

No premise carries a conclusion; no bound is touched; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `SBVer`'s fixture the generic tower verifier at the toy leaf rule's
later chain accepts (J7b's S acceptance fixture is reused through `SBVer.nonVacuity`'s spec); failure control: a
verifier whose later chain refuses everything returns `none` on every input, so the first-rung extraction is not the
whole acceptance.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRecT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatAccG

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Batch LaterTail decodeTower bindBlock context laterChain towerVerify FirstBlock firstBlock
  firstBlockReplay FirstRungP BlockSrc BlockCfg Role absorbTerminal)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.W2HandJ (t5_vSJ splitLast_concat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG towerStepG JAccWG towerVerify_eqG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (cxJ)

/-! ## 1. The first rung's part of `towerVerifyG` -/

section First

variable (H : HIn → Dig) {FP : Type}

/-- **An accepting generic tower verifier decodes, binds and accepts the first rung.** -/
theorem towerVerifyG_first (lc : LaterCh) (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) (t' : Tr)
    (h : towerVerifyG H lc tags C first outer aRoot hRoot va vh bytes = some t') :
    ∃ (fp : FP) (tail : LaterTail) (trial : Tr) (parent : Dig) (ws : List Fp2) (b2 : Batch),
      decodeTower C.later (first.decode aRoot hRoot) bytes = some (fp, tail)
      ∧ bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero = some (trial, parent, ws)
      ∧ first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp = some b2 := by
  unfold towerVerifyG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨fp, tail⟩, hd, ⟨trial, parent, ws⟩, hb, b2, hr, -⟩ := h
  exact ⟨fp, tail, trial, parent, ws, b2, hd, hb, hr⟩

/-- At `lc := laterChain` the generic verifier is v1's (so `towerVerifyG_first` covers v1's acceptance too). -/
theorem towerVerifyG_first_v1 (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    towerVerify H tags C first outer aRoot hRoot va vh bytes
      = towerVerifyG H (laterChain H) tags C first outer aRoot hRoot va vh bytes :=
  towerVerify_eqG H tags C first outer aRoot hRoot va vh bytes

end First

/-! ## 2. `JAccWG` hands the tower verifier the transcript after `vSJ` -/

section Acc

variable {L : ℕ} (LC : (HIn → Dig) → LaterCh) {SrcC : Type} (key : Option Dig) (domain : List UInt8)
  (Jp : JParams SrcC FirstRungP) (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut)
  (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp)
  (hPm : Jp.P.maskVerify = maskField pr.tag pr.S) (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : ZK60.B6b.TowerExec.FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlock (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags) (hcf : Jp.cfg = C)
  (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR) (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **On the generic acceptance the generic tower verifier accepts on the transcript after `vSJ`** at the installed
first rung (the twin of `W2HandJ.jAccW_tv` at every `LC`). -/
theorem jAccWG_tv (hWa : JAccWG LC key domain { Jp with first := f } k hdrLen G out bga rs acc) :
    ∃ bytes t', out.1.2 = some bytes
      ∧ towerVerifyG (liftH G) (LC (liftH G)) tags C (firstBlock (liftH G) tags Gf kOpen nttLog z src expand)
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out))) aR hR va vh bytes
        = some t' := by
  obtain ⟨-, -, t4, t5, bytes, t', hWl, -, hmv, hb, hts⟩ := hWa
  have h5 := t5_vSJ pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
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

/-! ## 3. The first rung's acceptance at `cxJ` -/

section Cx

variable {L : ℕ} (Gr : QB L → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp)

/-- **An accepting generic tower verifier accepts the first rung at `cxJ`** and the bind's draws (the twin of
`BatRecT.acc_of_tv` at every later chain). -/
theorem acc_of_tvG (lc : LaterCh) (tags : Role → MTag) (P : JSegP) (o : JHd) (C : BlockCfg) (nttLog : ℕ)
    (expand : Dig → Dig → List UInt8 → Option FirstRungP) (outer : Tr) (bytes : List UInt8) (t' : Tr)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (houter : outer = runOps (liftH Gr) (Tr.newKeyed (liftH Gr) domain P.key) (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo)))
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH Gr) P o).counter = UInt64.ofNat P.cnt)
    (hdec : ∀ fp tail, decodeTower C.later (expand o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hv : towerVerifyG (liftH Gr) lc tags C (firstBlock (liftH Gr) tags P.G P.kOpen nttLog P.z o.src expand) outer
      o.aRoot o.hRoot o.va o.vh bytes = some t') :
    ∃ (t : Tr) (parent : Dig) (ws : List Fp2) (b2 : Batch),
      bindBlock (liftH Gr) P.kOpen outer o.aRoot o.hRoot o.va o.vh P.zB = some (t, parent, ws)
      ∧ firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src (cxJ (liftH Gr) domain pr P o pk) ws o.aRoot
        o.hRoot o.rung = some b2 := by
  obtain ⟨fp, tail, trial, parent, ws, b2, hd, hb, hf⟩ :=
    towerVerifyG_first (liftH Gr) lc tags C _ outer o.aRoot o.hRoot o.va o.vh bytes t' hv
  have hfp : fp = o.rung := hdec fp tail hd
  rw [hkO, hzB] at hb
  have hpar := bind_parent (liftH Gr) domain pr P o outer houter hwT pk hpk P.zB trial parent ws hb hsq
  have hf' : firstBlockReplay (liftH Gr) tags P.G P.kOpen nttLog P.z o.src
      (context (liftH Gr) C.kOpen C.later parent) ws o.aRoot o.hRoot fp = some b2 := hf
  rw [hkO, hGg, hpar, context_ctx (liftH Gr) domain pr P o (anchorPre (liftH Gr) P.kOpen pk), hfp] at hf'
  exact ⟨trial, parent, ws, b2, hb, hf'⟩

end Cx

/-! ## Non-vacuity -/

section NonVac

/-- A later chain that refuses every batch. -/
def lcNone : LaterCh := fun _ _ _ _ _ _ => none

/-- **Failure control**: at the refusing later chain the generic verifier accepts nothing, whatever the first rung
does; so `towerVerifyG_first`'s conclusion (first-rung facts only) is strictly weaker than acceptance. -/
theorem fxNone {FP : Type} (H : HIn → Dig) (tags : Role → MTag) (C : BlockCfg) (first : FirstBlock FP) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    towerVerifyG H lcNone tags C first outer aRoot hRoot va vh bytes = none := by
  unfold towerVerifyG lcNone
  simp only [Option.bind_eq_bind]
  rcases decodeTower C.later (first.decode aRoot hRoot) bytes with _ | ⟨fp, tail⟩
  · rfl
  · simp only [Option.bind_some]
    rcases bindBlock H C.kOpen outer aRoot hRoot va vh C.allowZero with _ | ⟨trial, parent, ws⟩
    · rfl
    · simp only [Option.bind_some]
      rcases first.replay (context H C.kOpen C.later parent) ws aRoot hRoot fp with _ | b2 <;> rfl

/-- The component's non-vacuity (gate convention): J7b's S acceptance fixture (`SBVer.nonVacuity`) witnesses an
accepting generic verifier; failure control `fxNone` at a concrete header. No probability bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer.nonVacuitySpec.Fixture
  premises x := ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer.nonVacuitySpec.premises x
    ∧ ∀ (H : HIn → Dig) (C : BlockCfg) (first : FirstBlock FirstRungP) (outer : Tr),
      towerVerifyG H lcNone (fun _ => MTag.legacy) C first outer zeroDig zeroDig [] [] [] = none
  honestAccepts x := ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer.nonVacuity
  exact ⟨x, ⟨h1, fun H C first outer => fxNone H _ C first outer _ _ _ _ _⟩, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatAccG
