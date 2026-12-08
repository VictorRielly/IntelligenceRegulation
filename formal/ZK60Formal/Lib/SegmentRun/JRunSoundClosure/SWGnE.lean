/-
Profile J v2 (D109): the generic window prover `Ap` of `SWGnI` / `SWGnO` / `WinSGnO` / `SWGnW` INSTANTIATED at both
final provers (the coordinator's ruling on J7-rep1): `SWPassE.ApSE` (over `vOCSE`) and `OpnOutE2.ApSE2` (over
`RDSe2.vOCSE2`, the final instance's pass).

* **`hAl_SE`**, **`hAl_SE2`**: the log fact `hAl` (`SWPassE.apSE_log`; `OpnOutE2.apSE2_log` then `apSE_log`);
* **`hAr_SE2`**: the run fact `hAr` at `ApSE2` (`OpnOutE2.apSE2_run`; at `ApSE` it is `fun _ => rfl`);
* **`hAk_SE`**, **`hAk_SE2`**: the log fact with a key-off tail (`OpnOutW.hlogE_SE`, `OpnOutE2.hlogE_SE2`; the latter's
  `hkO` holds at S's `kO = cfg.P₀.blockKey` by `OpnOutE2.kO_offS`);
* **`xinSdSE_bound`**, **`xinSdSE2_bound`**: item 3's IN-C half, `Pr[XinSdG … Ap …] ≤ OpnInBS.epsInS … qa` at the
  IN-C reader (`SWOpsI.opsIS` under `CBGrd.gOps`, `f := id`) at `ApSE` and at `ApSE2`;
* **`xoutSdFVE2_bound`**: the OUT-C half at `ApSE2`, `Pr[XoutSdFVG … ApSE2 …] ≤ OpnOutBS.epsOutS … qa`.

Constants unchanged. Remaining premises public (those of `SWOpsI.hopsA_SE`, `SWBndO.xoutSdFV_bound`, the reduction
lane's (C) bounds) plus `hkO` for `ApSE2` (met at S). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a log that extends another meets `hAl` with the tail as witness; failure
control: a shorter log does not extend a longer one.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnW
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOutE2
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE apSE_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_run apSE2_log hlogE_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutW (hlogE_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OkOApp (KeyOff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (epsInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS (epsOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (pOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PfVS (hvOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI (XinSdG xinSdG_bound hopsA_G)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnW (XoutSdFVG xoutSdFVG_bound)

/-! ## 1. The prover facts at `ApSE` and `ApSE2` -/

section Facts

variable {Hdr PB Θ : Type} (Lq : ℕ) (R : ClassifyRunPublicP shieldS0) (cfg : JDeployedConfigS Hdr PB Θ R)
variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **`hAl` at `ApSE`.** -/
theorem hAl_SE (G : QB Lq → Dig) :
    ∃ V, ((ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).runLog G).2
      = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V :=
  ⟨_, apSE_log Lq cfg sJ0 decOut d0 o0 nE s0 A G⟩

/-- **`hAl` at `ApSE2`.** -/
theorem hAl_SE2 (G : QB Lq → Dig) :
    ∃ V, ((ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).runLog G).2
      = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V := by
  obtain ⟨V, hV⟩ := hAl_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A G
  rw [apSE2_log, hV, List.append_assoc]
  exact ⟨_, rfl⟩

/-- **`hAr` at `ApSE2`.** -/
theorem hAr_SE2 (G : QB Lq → Dig) :
    (ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A).run G = (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G :=
  apSE2_run Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A G

/-- **`hAk` at `ApSE`.** -/
theorem hAk_SE (G : QB Lq → Dig) :
    ∃ V, ((ApSE Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE s0 A).runLog G).2
      = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V ∧ KeyOff cfg.P₀.stageTag Lq V := by
  obtain ⟨V, hV, hk⟩ := hlogE_SE Lq cfg sJ0 d0 o0 nE s0 A G
  exact ⟨V, (runLog_bindRet G _ id).symm.trans hV, hk⟩

/-- **`hAk` at `ApSE2`** (`hkO`: `kO` off the stage tag's leaf and node keys; at S `OpnOutE2.kO_offS`). -/
theorem hAk_SE2 (hkO : some kO ≠ cfg.P₀.stageTag.leaf ∧ some kO ≠ cfg.P₀.stageTag.node) (G : QB Lq → Dig) :
    ∃ V, ((ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A).runLog G).2
      = ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).runLog G).2 ++ V ∧ KeyOff cfg.P₀.stageTag Lq V := by
  obtain ⟨V, hV, hk⟩ := hlogE_SE2 Lq cfg sJ0 d0 o0 nE kO nT dT dA dP hkO s0 A G
  exact ⟨V, (runLog_bindRet G _ id).symm.trans hV, hk⟩

end Facts

/-! ## 2. The side-event bounds at the final provers -/

section Bnd

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
variable (sJ0 : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)
  (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
  (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key) (N M : ℕ)

include hhf hU in
/-- **ITEM 3, IN-C HALF, AT `ApSE`**: `Pr[XinSdG … ApSE …] ≤ epsInS` at the IN-C reader. -/
theorem xinSdSE_bound (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (n0 : ℕ) (hkey : cfg.key ≠ some kO) (h64c : cIn + 1091 < 2 ^ 64)
    (hc : (jIncPart (pDS cfg)).sq ≤ cIn + 822) (hM : M = 10 + (jIncPart (pDS cfg)).len) (hN : M ≤ N)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (XinSdG Lq hL20 R cfg hhf hs hL U s0 A (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A) n0
        (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id
        (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N
          (opsIS M cIn)))
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  xinSdG_bound Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A _
    (hAl_SE Lq R cfg sJ0 decOut d0 o0 nE s0 A) hcan n0 id _
    (fun G T => hopsA_G Lq hL20 R cfg hhf sJ0 decOut d0 o0 nE s0 A _ (fun _ => rfl) kO cIn gO kr m2 wB lat hW hW64
      hk N M hL64 hkey h64c hc hM hN G T) qa hA hq

include hhf hU in
/-- **ITEM 3, IN-C HALF, AT THE FINAL PROVER `ApSE2`**: `Pr[XinSdG … ApSE2 …] ≤ epsInS` at the IN-C reader. -/
theorem xinSdSE2_bound (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (n0 : ℕ) (hkey : cfg.key ≠ some kO) (h64c : cIn + 1091 < 2 ^ 64)
    (hc : (jIncPart (pDS cfg)).sq ≤ cIn + 822) (hM : M = 10 + (jIncPart (pDS cfg)).len) (hN : M ≤ N)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (XinSdG Lq hL20 R cfg hhf hs hL U s0 A (ApSE2 Lq cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A) n0
        (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S id
        (gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N
          (opsIS M cIn)))
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  xinSdG_bound Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A _
    (hAl_SE2 Lq R cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A) hcan n0 id _
    (fun G T => hopsA_G Lq hL20 R cfg hhf sJ0 decOut d0 o0 nE s0 A _
      (hAr_SE2 Lq R cfg sJ0 decOut d0 o0 nE kO nT dT dA dP s0 A) kO cIn gO kr m2 wB lat hW hW64
      hk N M hL64 hkey h64c hc hM hN G T) qa hA hq

include hhf hU in
/-- **ITEM 3, OUT-C HALF, AT THE FINAL PROVER `ApSE2`**: `Pr[XoutSdFVG … ApSE2 …] ≤ epsOutS` (the bundle's OUT-C
side event at the guarded reader). -/
theorem xoutSdFVE2_bound (hkey : cfg.key ≠ some kO)
    (hkO : some kO ≠ cfg.P₀.stageTag.leaf ∧ some kO ≠ cfg.P₀.stageTag.node)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45)
    (hcIn : cIn = (jIncPart (pDS cfg)).sq) (hgO : (jIncPart (pOS cfg)).sq ≤ gO) (h64c : cIn + 28366 + gO < 2 ^ 64)
    (n0 : ℕ) (h6 : 6 < n0) (hN0 : hlS cfg sJ0 + (jIncPart (pOS cfg)).len ≤ N)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (XoutSdFVG Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 s0 A
        (ApSE2 Lq cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A) n0 N)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 (hvOS cfg sJ0) qa :=
  xoutSdFVG_bound Lq hL20 R cfg hhf hs hL kO cIn gO kr m2 wB lat hW hW64 U sJ0 d0 o0 nE s0 A _ hL64 hU hbij hK hkey
    (hAk_SE2 Lq R cfg sJ0 d0 o0 nE kO nT dT dA dP s0 A hkO)
    (hAr_SE2 Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 nE kO nT dT dA dP s0 A) hd0 hcIn hgO h64c n0 h6 N hN0 qa hA hq

end Bnd

/-! ## Non-vacuity -/

/-- Premises: the log `[1, 2]` extends `[1]` (witness `[2]`), as `hAl` asks. Failure control: `[1]` does not extend
`[1, 2]`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises V := [1, 2] = [1] ++ V
  honestAccepts _ := ¬ ∃ V : List ℕ, [1] = [1, 2] ++ V

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[2], rfl, fun ⟨V, h⟩ => by simp at h⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE
