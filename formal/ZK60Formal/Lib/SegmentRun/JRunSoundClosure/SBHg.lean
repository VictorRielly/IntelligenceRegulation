/-
Profile J v2 (D109), the J7 bundle at S: **the helper start claims `HGd` of the bundle's `hlp` at S** (work item 3).

The bundle's `hlp k G` is the helpers' event `SBRc.EvHlpJG` at block `k`'s oracle-indexed instance with start claims
`HGd k` (`SBRg.hlpS`). The start claims are the SAME predicate the per-outcome facts read: `FourCut.D4R.jcBlk4NH_R`'s
`HGd` field, `HGdU1` over the algebra data `dtU1 … (xcU1 … D4 …) (pwcU1 … D4 …)` at the committed-data family
`D4 := fun cu rt => jcDof4R P hlc RD rE QE XE4 cu [] none rt` (the per-role reading of the instance's tables).

* **`HGdS4`**: that predicate at any four-cut block instance with W16R2's draws (`hdr`) and row log `14` (`hlc`), at
  the per-role data `RD` and the endpoints' `rE`, `QE`, `XE4`;
* **`b4SSw_hdr`** (the draws of S's block parameters are W16R2's: `SBHs2.jPkR_draws`), **`HGdSS`** (`HGdS4` at
  `SBLs.b4SSw`'s block `k`, at the bundle's `RD`, `rE`, `QE`, `XE4`: with J7's interface `RD := BatRS.jcRJS ..`), and
  **`hlpSS`** (the bundle's `hlp` at S: `SBRg.hlpS` at `laterChainR lrV2`, `b4SSw`, `fHS`, `HGdSS`), `hlpSS_eq`
  (`rfl`: the unfolded event).

No premise. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): W16R2's draws over the `23` slots total `426`; failure control:
the first `22` slots do not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHs2
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHg

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (HGdU1)
open ZK60.Layout (W16Layout)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRg (hlpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)

/-! ## 1. The start claims at a four-cut block instance -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
variable {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The helper start claims at a four-cut block instance** (`D4R.jcBlk4NH_R`'s `HGd` field): `HGdU1` over the
algebra data at the committed-data family `D4 := jcDof4R … cu [] none rt`. -/
noncomputable def HGdS4 (U : K) (bi : BlkInst4 K L SrcC FP S Lay)
    (hdr : bi.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : bi.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog bi.jp.P cm + QE cm) → K) :
    Cuts3 L → RootsO → Fp2 × Fp2 × Fp2 → Prop :=
  HGdU1 U bi.jp.P (algShapeU1 bi.jp.P hdr) (dtU1 bi.Pb Lay bi.Bp bi.jp.P hdr bi.xtE
    (xcU1 U bi.jp.P (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) bi.Pb Lay bi.Bp)
    (pwcU1 U bi.jp.P (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) bi.Pb Lay bi.Bp))
    (fun cu rt => jcDof4R bi.jp.P hlc RD rE QE XE4 cu [] none rt) bi.Pb S.nG

end Gen

/-! ## 2. At S's block instances -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- S's block parameters have W16R2's draws. -/
theorem b4SSw_hdr (k : ℕ) :
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).jp.P.draws
      = ZK60.Exec.Block.W16R2.shieldDraws := by
  show (jpS cfg sJ k).P.draws = _
  rw [SBPar.jpS_P]
  exact SBHs2.jPkR_draws lrV2 _ _ _ _ _ k

/-- **The helper start claims at S's block `k`** (`HGdS4` at `b4SSw`'s block `k`, the bundle's `RD`, `rE`, `QE`,
`XE4`). -/
noncomputable def HGdSS (k : ℕ) : Cuts3 Lq → RootsO → Fp2 × Fp2 × Fp2 → Prop :=
  HGdS4 U (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k)
    (b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k) (jpS_hlc cfg sJ k)
    RD (rE k) (QE k) (XE4 k)

/-- **The bundle's `hlp` at S**: the helpers' event at S's oracle-indexed block instances with start claims
`HGdSS`. -/
noncomputable def hlpSS (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) :
    ℕ → (QB Lq → Dig) → Prop :=
  hlpS U (laterChainR lrV2) cfg.key cfg.domain hs hL
    (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) (fHS cfg sJ)
    (HGdSS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2)

theorem hlpSS_eq (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq) (k : ℕ)
    (G : QB Lq → Dig) :
    hlpSS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hs hL k G
      = EvHlpJG U (laterChainR lrV2) cfg.key cfg.domain hs hL k
        (jcAtH (jb4At cfg.key cfg.domain hs hL
          (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k) (fHS cfg sJ) G)
        (HGdSS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k) G := rfl

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity: W16R2's draws over S's `23` slots total `426` (the draws `b4SSw_hdr` names);
failure control: the first `22` slots do not (slot `22` draws). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 23
  honestAccepts n := ((List.range n).map ZK60.Exec.Block.W16R2.shieldDraws).sum = 426
    ∧ ¬ ((List.range (n - 1)).map ZK60.Exec.Block.W16R2.shieldDraws).sum = 426

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(23 : ℕ), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHg
