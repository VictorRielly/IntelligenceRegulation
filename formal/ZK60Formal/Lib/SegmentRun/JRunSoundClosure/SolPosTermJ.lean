/-
The recording terminal computation at its path-pinned anchor and plan
listings. The tail-position premise is needed only under the actual cap guard.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWAnL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBkT

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTermJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VPos (PosOK posOK_nil)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWAnL (tmA bndA bndA_eq ancA plnA ancA_some plnA_some anc_pfx ctx_pfx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungFitJ (RmPins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)

variable {L : ℕ} {FP : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
variable (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

theorem termT_posOK_lst (H : QB L → Dig) (rep : List (ι × List (ItF R Ks L))) (au : TwRung.AuOC L) (tags : Role → MTag)
    (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ) (d0 : BlockSrc × List Fp2 × List Fp2)
    (cfg : BlockCfg) (F : TwTerm.FirstOCT L BlockSrc FP) (hkO : Ks (some cfg.kOpen)) (hR : RmPins R) (hL : 256 ≤ L)
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (P : List (QB L × Dig))
    (hdec : ∀ s a h b, AllQ (fun z : QB L => ¬ Ks z.1) (F.dec s a h b))
    (c : ι) (hds : List (ItF R Ks L)) (hc : (c, hds) ∈ rep) (key : Dig) (m : ℕ)
    (hk : (tmA H J bdig0 nB d0 j fr t).2.key = some key)
    (hs : (tmA H J bdig0 nB d0 j fr t).2.state = ((forestJ R Ks L st hinj hst).toEnc c).lastD H
      (((forestJ R Ks L st hinj hst).toEnc c).chainFrom H []
        ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)))
    (hpfx1 : (ZK60.Exec.opItems (tmA H J bdig0 nB d0 j fr t).2.counter (bindOps fr.1.aRoot fr.1.hRoot
        (tmA H J bdig0 nB d0 j fr t).1.2.1 (tmA H J bdig0 nB d0 j fr t).1.2.2)).map (NIt.std (some key))
      <+: ((hds.flatMap (stepsF R Ks L off W hW hW64).items).drop m).map (fun x => x.1.1))
    (hpfx2 : (ZK60.Exec.opItems (tmA H J bdig0 nB d0 j fr t).2.counter (List.replicate
        ((tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length) .squeeze)).map
        (NIt.std (some key))
      <+: ((hds.flatMap (stepsF R Ks L off W hW hW64).items).drop (m + 4)).map (fun x => x.1.1))
    (hpre : ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc c).chainOC
      ((hds.flatMap (stepsF R Ks L off W hW hW64).items).take m)), z ∈ P.map Prod.fst)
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
    PosOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64) H rep ∅ P
      ((TwPrim.prj (TwTerm.jcTermOCHT au tags cfg F nB j fr (tmA H J bdig0 nB d0 j fr t).1 (tmA H J bdig0 nB d0 j fr t).2)).runLog H).2 := by
  by_cases hv : (tmA H J bdig0 nB d0 j fr t).1.2.1.length + (tmA H J bdig0 nB d0 j fr t).1.2.2.length ≤ nB j
  swap
  · rw [SWBkT.prj_termT_eq, if_neg hv]
    exact posOK_nil _ _ H rep ∅ P
  have hkey : ((tmA H J bdig0 nB d0 j fr t).2.key).getD zeroDig = key := by
    rw [hk]
    rfl
  refine SWBkT.termT_posOK (stepsF R Ks L off W hW hW64) H rep au tags cfg F nB j fr _ _ P hdec c hds hc key m hk
    hs hpfx1 hpfx2 hpre ca hLA hcstA (fun d hd r hr => ⟨_, hmA, ?_⟩) cp hLP hcstP (fun d hd r hr => ⟨_, hmP, ?_⟩)
    (htail hv)
  · have hb : bndA H J bdig0 nB d0 cfg F.toFirstOC j fr t = some r := by
      rw [bndA_eq H J bdig0 nB d0 cfg F.toFirstOC j fr t hv d hd]
      exact hr
    rw [ancA_some R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t r hb, hkey]
    exact anc_pfx R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO key r.1
  · have hb : bndA H J bdig0 nB d0 cfg F.toFirstOC j fr t = some r := by
      rw [bndA_eq H J bdig0 nB d0 cfg F.toFirstOC j fr t hv d hd]
      exact hr
    rw [plnA_some R Ks H J bdig0 nB d0 cfg F.toFirstOC hkO j fr t r hb]
    exact ctx_pfx R Ks off W hW hW64 hR hL (some cfg.kOpen) hkO cfg.later r.2.1


def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWBkT.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWBkT.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SolPosTermJ
