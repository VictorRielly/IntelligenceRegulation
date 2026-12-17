/- Guarded anchor and plan query coverage for the recording terminal computation. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWFnA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungChJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosTermJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosAqJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA bndA bndA_eq ancA plnA ancA_some plnA_some anc_pfx ctx_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)


open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (anchorOps ctxOps)

/-- Inclusion of log entries also includes their query projections. -/
theorem sub_map {Q D α β : Type} (H : Q → D) (A : OC Q D α) (B : OC Q D β)
    (h : RungLogJ.Sub H A B) {z : Q} (hz : z ∈ (A.runLog H).2.map Prod.fst) :
    z ∈ (B.runLog H).2.map Prod.fst := by
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨q, h q hq, he⟩

/-- The refused bind case requests no anchor or plan coverage. -/
theorem aqAPg_of_none (H : QB L → Dig) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig)
    (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2) (cfg : BlockCfg)
    (F : TwTerm.FirstOCT L BlockSrc FP) (hkO : Ks (some cfg.kOpen))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (P : List (QB L × Dig)) (ca cp : ι)
    (hb : bndA H J bdig0 nB d0 cfg F.toFirstOC j fr t = none) :
    SWFnA.AqAPg (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H ca cp
      (fun k => ancA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t)
      (fun k => plnA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t) j P := by
  apply SWFnA.aqAPg_nil
  · unfold ancA
    rw [hb]
  · unfold plnA
    rw [hb]

/-- All nonempty anchor and plan listings have their queries in the actual terminal log. -/
theorem termT_aqAPg_lst (H : QB L → Dig) (au : TwRung.AuOC L) (tags : Role → MTag)
    (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (cfg : BlockCfg) (F : TwTerm.FirstOCT L BlockSrc FP) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (P : List (QB L × Dig))
    (c : ι) (hds : List (ItF R Ks L)) (key : Dig) (m : ℕ)
    (hk : (tmA H J bdig0 nB d0 j fr t).2.key = some key)
    (hs : (tmA H J bdig0 nB d0 j fr t).2.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H []
        ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)))
    (hpfx : (opItems (tmA H J bdig0 nB d0 j fr t).2.counter
        (bindOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1
          (tmA H J bdig0 nB d0 j fr t).1.2.2 ++ List.replicate
            ((tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length) Op.squeeze)).map
        (NIt.std (some key)) <+:
      ((hds.flatMap (stepsF R Ks L off W hW hW64).items).drop m).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC
      ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)), z ∈ P.map Prod.fst)
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩)) :
    SWFnA.AqAPg (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H ca cp
      (fun k => ancA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t)
      (fun k => plnA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t) j
      (P ++ ((TwPrim.prj (TwTerm.jcTermOCHT au tags cfg F nB j fr
        (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).runLog H).2) := by
  by_cases hv : (tmA H J bdig0 nB d0 j fr t).1.2.1.length +
      (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j
  swap
  · apply aqAPg_of_none R Ks off W hW hW64 H J bdig0 nB d0 cfg F hkO j fr t _ ca cp
    unfold bndA
    rw [ite_eq_right hv]
  cases hd : (jcDecTowerOC cfg.later (F.dec (tmA H J bdig0 nB d0 j fr t).1.1
      fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run H with
  | none =>
    apply aqAPg_of_none R Ks off W hW hW64 H J bdig0 nB d0 cfg F hkO j fr t _ ca cp
    unfold bndA
    rw [ite_eq_left hv, hd]
  | some d =>
    cases hr : (jcBindBlockOC (L := L) cfg.kOpen (tmA H J bdig0 nB d0 j fr t).2
      fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1
        (tmA H J bdig0 nB d0 j fr t).1.2.2 cfg.allowZero).run H with
    | none =>
      apply aqAPg_of_none R Ks off W hW hW64 H J bdig0 nB d0 cfg F hkO j fr t _ ca cp
      rw [bndA_eq H J bdig0 nB d0 cfg F.toFirstOC j fr t hv d hd, hr]
    | some r =>
      have hb : bndA H J bdig0 nB d0 cfg F.toFirstOC j fr t = some r := by
        rw [bndA_eq H J bdig0 nB d0 cfg F.toFirstOC j fr t hv d hd, hr]
      have hkey : (tmA H J bdig0 nB d0 j fr t).2.key.getD zeroDig = key := by
        rw [hk]
        rfl
      have hAi := SWAnL.anc_items R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO key r.1
      have hPi := SWAnL.ctx_items R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO cfg.later r.2.1
      have hAQ := (RungChJ.jcBindBlockOC_chains (st := st) (hinj := hinj) (hst := hst)
        off H c ca (hds.flatMap (stepsF R Ks L off W hW hW64).items)
        ((liftF R Ks L (some cfg.kOpen) hkO (opItems 0 (anchorOps key r.1))).flatMap
          (stepsF R Ks L off W hW hW64).items)
        cfg.kOpen key (tmA H J bdig0 nB d0 j fr t).2 fr.1.aRoot fr.1.hRoot
        (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
        cfg.allowZero m P hk hs hpfx hpre hLA hcstA r hr hAi).2.2.1
      have hPQ := (RungChJ.jcContextOC_chain (st := st) (hinj := hinj) (hst := hst)
        off H cp ((liftF R Ks L (some cfg.kOpen) hkO (opItems 0 (ctxOps cfg.later r.2.1))).flatMap
          (stepsF R Ks L off W hW hW64).items) cfg.kOpen cfg.later r.2.1 hLP hcstP hPi).1
      have hsub := RungLogJ.jcTermOCHT_sub H au tags cfg F nB j fr
        (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2 hv d hd r hr
      constructor
      · intro _ z hz
        dsimp only at hz
        rw [ancA_some R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t r hb, hkey] at hz
        have hz' := sub_map H _ _ hsub.1 (hAQ z hz)
        rw [TwPrim.prj_log] at hz'
        rw [List.map_append]
        exact List.mem_append_right _ hz'
      · intro _ z hz
        dsimp only at hz
        rw [plnA_some R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t r hb] at hz
        have hz' := sub_map H _ _ hsub.2 (hPQ z hz)
        rw [TwPrim.prj_log] at hz'
        rw [List.map_append]
        exact List.mem_append_right _ hz'

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWFnA.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWFnA.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosAqJ
