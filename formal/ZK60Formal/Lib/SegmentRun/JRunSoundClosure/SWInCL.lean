/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 27: **`hcInLk` AT S** (the bundle field
`BundleSG.J7DataTQS.hcInLk` with the bundle's `lkIn := SWInCS.lkInS`): IN-C's LogUp event at the window prover is the
LogUp window's event (`WinStL.stLkPlug_ev`), so the cover needs no side event (`Xw (.inl .inLk)` may be empty).

Named inputs, none a conclusion: the window system's `hwl : IsStLkWin` at S's objects (stage header `12`, LogUp
predicate `SWLam.jcsi_ΛIG` at S's extractor and J's matrix reading, root position `9`, the run rule `wRunJ cIn tl`,
offset `0`), its start `s2 < 16`, `hoff`, `2^20 ≤ Lq < 2^64`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `WinStL.IsStLkWin` is inhabited at S's deployed key and domain
(`WinStL.stLkWd_is`) with the start `13 < 16`; control: `16 < 16` fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCL

open ZK60 ZK60.Exec ZK60.Sound ZK60.ProtocolClassify ZK60.StageX
open ZK60.Exec.StageV
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin stLkPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam (jcsi_ΛIG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS xJSS lkInS)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`hcInLk` AT S**: IN-C's LogUp event at the window prover gives the LogUp window's event. -/
theorem hcInLk_S (hL64 : Lq < 2 ^ 64) (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn : ℕ) (tl : List ℕ)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (eI s2 emax : ℕ) (hs2 : s2 < 16)
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hwl : IsStLkWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0 (wRunJ cIn tl) 15 12 eI
      (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
        (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2 emax Wd
      (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq))) :
    ∀ G : QB Lq → Dig, lkInS Lq hL20 R cfg hs hL U sJ0 decOut d0 o0 s0 A cIn tl eI s2 f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst) (stepsF (fun _ => false) Ks Lq off (wRunJ cIn tl) hW hW64)
        Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) chs w G := by
  intro G hlk
  unfold evWin
  exact stLkPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hL64 hoff (by omega) hwl chs G hlk

end AtS

/-! ## Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fx_hsS fx_hLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (stLkWd stLkWd_is)

/-- S's deployed run root, as the LogUp window's root. -/
def fxStS : Unit → QB (2 ^ 20) := fun _ => (fxCfgS.key, ⟨startMsg fxCfgS.domain, fx_hLS⟩)

/-- Premises: the LogUp start `13` is below the stage header plus four. Honest: the LogUp window premise is inhabited at
S's deployed run key and domain, stage header `12`, start `13`; control: `16 < 16` fails. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (13 : ℕ) < 16
  honestAccepts _ :=
    IsStLkWin (K := GF) 0 (fun _ => false) (· = fxCfgS.key) fxStS fxCfgS.key rfl fxCfgS.domain fx_hsS fx_hLS
        (fun _ => 0) 0 (fun _ => 1) 15 12 0 (fun _ _ => True) 13 5
        (stLkWd (K := GF) 0 (fun _ => false) (· = fxCfgS.key) fxCfgS.key rfl fxCfgS.domain fx_hsS fx_hLS
          (fun _ => 0) 0 (fun _ => 1) 15 12 0 (fun _ _ => True) 13 5 (OC.ret ()) (fun _ => ()) (fun _ => []) ())
        (OC.ret ()) (fun _ => ()) (fun _ => []) ()
      ∧ ¬ (16 : ℕ) < 16

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by norm_num : (13 : ℕ) < 16),
    stLkWd_is (K := GF) 0 (fun _ => false) (· = fxCfgS.key) fxStS fxCfgS.key rfl fxCfgS.domain fx_hsS fx_hLS
      (fun _ => 0) 0 (fun _ => 1) 15 12 0 (fun _ _ => True) 13 5 (OC.ret ()) (fun _ => ()) (fun _ => []) () rfl,
    by norm_num⟩

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCL
