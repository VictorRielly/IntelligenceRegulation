/- The block triple from its actual listing prefixes and guarded terminal proof. -/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosAqJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SolPosPrefixJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBlockJ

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


open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (Trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcTermOCHT jcBlkOCT)

/-- The complete recording block needs tail position only on its successful cap branch. -/
theorem blkT_trp_lst (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L)))
    (au : TwRung.AuOC L) (tags : Role → MTag)
    (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (cfg : BlockCfg) (F : TwTerm.FirstOCT L BlockSrc FP) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (pre : List Op) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (key : Dig)
    (h : AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep c hds (some key) P t pre)
    (hcap1 : (jcPreOps J (fun _ => 23) j fr).length ≤ nB j)
    (hcap2 : (jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
      ((prj (jcTermOCHT au tags cfg F nB j fr (tmA H J bdig0 nB d0 j fr t).1
        (tmA H J bdig0 nB d0 j fr t).2)).run H)).length ≤ nB j)
    (hl : (opItems 0 (pre ++ (jStageOps j (bdig0 j) ++ (jcPreOps J (fun _ => 23) j fr
      ++ jTowerOps fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
        ((prj (jcTermOCHT au tags cfg F nB j fr (tmA H J bdig0 nB d0 j fr t).1
          (tmA H J bdig0 nB d0 j fr t).2)).run H))))).map (NIt.std (some key))
      <+: (hds.flatMap (stepsF R Ks L off W hW hW64).items).map (fun x => x.1.1))
    (ca : ι) (hLA : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ L)
    (hcstA : st ca = (some cfg.kOpen, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), hLA⟩))
    (hmA : (ca, ancA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t) ∈ rep)
    (cp : ι) (hLP : (startMsg (ascii "b6b-native-tower-plan")).length ≤ L)
    (hcstP : st cp = (some cfg.kOpen, ⟨startMsg (ascii "b6b-native-tower-plan"), hLP⟩))
    (hmP : (cp, plnA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t) ∈ rep)
    (htail : (tmA H J bdig0 nB d0 j fr t).1.2.1.length +
      (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j →
      SWBkT.TailPosT (hinj := hinj) (hst := hst) (stepsF R Ks L off W hW hW64) H rep au tags cfg F
        (tmA H J bdig0 nB d0 j fr t).1 fr (tmA H J bdig0 nB d0 j fr t).2) :
    Trp (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep 0
      (fun P' z => AtP st hinj hst (stepsF R Ks L off W hW hW64) H rep c hds (some key) P' z.2 (pre ++ z.1) ∧
        SWFnA.AqAPg (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H ca cp
          (fun k => ancA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t)
          (fun k => plnA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t) j P') P
      (prj (jcBlkOCT J (fun _ => 23) bdig0 nB (jcSrcOCs J nB d0) (jcTermOCHT au tags cfg F nB) j fr t)) := by
  apply SWBkT.blk_trpT (stepsF R Ks L off W hW hW64) H rep c hds (some key) J bdig0 nB d0
    (jcTermOCHT au tags cfg F nB) j fr t pre P
    (SWFnA.AqAPg (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H ca cp
      (fun k => ancA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t)
      (fun k => plnA R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO k fr t) j)
    (fun P P' => SWFnA.aqAPg_mono _ _ H ca cp _ _ j P P') h hcap1 hcap2 hl
  intro P' hM
  have hps := SolPosPrefixJ.tower_prefixes key (hds.flatMap (stepsF R Ks L off W hW hW64).items)
    (tmA H J bdig0 nB d0 j fr t).2.counter
    (pre ++ jStageOps j (bdig0 j) ++ jcPreOps J (fun _ => 23) j fr)
    fr.1.aRoot fr.1.hRoot (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2
    ((prj (jcTermOCHT au tags cfg F nB j fr (tmA H J bdig0 nB d0 j fr t).1
      (tmA H J bdig0 nB d0 j fr t).2)).run H) hM.2.2.1
    (by simpa only [List.append_assoc] using hl)
  constructor
  · refine ⟨∅, by simp, ?_⟩
    exact SolPosTermJ.termT_posOK_lst R Ks off W hW hW64 H rep au tags J bdig0 nB d0 cfg F hkO hR hL
      j fr t P' hdec c hds hM.1 key _ hM.2.1 hM.2.2.2.1 hps.2.1 hps.2.2 hM.2.2.2.2
      ca hLA hcstA hmA cp hLP hcstP hmP htail
  · exact SolPosAqJ.termT_aqAPg_lst R Ks off W hW hW64 H au tags J bdig0 nB d0 cfg F hkO hR hL
      j fr t P' c hds key _ hM.2.1 hM.2.2.2.1 hps.1 hM.2.2.2.2 ca hLA hcstA cp hLP hcstP

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWBkT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWBkT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosBlockJ
