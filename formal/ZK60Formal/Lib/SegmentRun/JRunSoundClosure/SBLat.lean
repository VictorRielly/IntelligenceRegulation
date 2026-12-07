/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3, item 1: **the later-rungs field `hcLater` at S's block
instances.**

The block later-rungs event at the later chains `LC` is `SBVer.evLaterG LC … k bi G = ∃ bga rs acc, JAccWG … ∧ ¬
bi.W2Good G`. S's block instances (`SBInst.b4FS`, hence `SBInst.b4S` and `SBVd.b4SS`) fix `W2Good := fun _ => True`,
exactly as J v1's instances (`AsmJ.jrun_knowledge_J`'s `hbi`): the joint tower's later rungs are charged in the census
(the reduction lane's `CenLaterAS.hLaterJ_AS` at `CenLatXSJ.ljCoverXS`), not per block. So the block event is empty and
the field holds for every conclusion.

* `jcAtH_jb4At_W2Good`: the oracle-indexed instance keeps the four-cut instance's `W2Good` (`rfl`);
* **`not_evLaterG_of_good`**: for any later chains and any block family whose `W2Good` holds everywhere, `evLaterG`
  at the oracle-indexed instance is false;
* **`hcLater_of_good`**: the bundle field's shape (`BundleSG.J7DataTQS.hcLater`, every guard), for any conclusion;
* `b4SS_W2Good`, **`hcLater_b4SS`**: at S's block instances `SBVd.b4SS`.

No premise carries a conclusion; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on the event's shape `∃ _, ¬ W2Good`, the instance's `W2Good` (true) makes
it empty; failure control: at a `W2Good` that fails the event is inhabited, so the field's content is the instance's
choice of `W2Good`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVdS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLat

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evLaterG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)

/-! ## 1. The generic statement -/

section Gen

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
  {Ct Cw Cg Cj Cd Cf : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- The oracle-indexed instance keeps the four-cut instance's `W2Good`. -/
theorem jcAtH_jb4At_W2Good (G : QB L → Dig) (k : ℕ) :
    (jcAtH (jb4At key domain hs hL b4 G k) fH G).W2Good = (b4 k).W2Good :=
  rfl

/-- **The block later-rungs event is empty** when the instances' `W2Good` holds everywhere. -/
theorem not_evLaterG_of_good (hW : ∀ k G, (b4 k).W2Good G) (k : ℕ) (G : QB L → Dig) :
    ¬ evLaterG LC key domain k (jcAtH (jb4At key domain hs hL b4 G k) fH G) G := by
  rintro ⟨_, _, _, _, hng⟩
  exact hng (hW k G)

/-- **`hcLater` in the bundle field's shape**, for every guard and every conclusion. -/
theorem hcLater_of_good (hW : ∀ k G, (b4 k).W2Good G) (nB : ℕ) (Acc Gs Nc : (QB L → Dig) → Prop)
    (C : Fin nB → (QB L → Dig) → Prop) :
    ∀ (k : Fin nB) G, Acc G → Gs G → Nc G →
      evLaterG LC key domain k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G → C k G :=
  fun k G _ _ _ hev => absurd hev (not_evLaterG_of_good LC key domain hs hL b4 fH hW k.1 G)

end Gen

/-! ## 2. At S's block instances -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVd (b4SS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)

/-- S's block instances fix `W2Good := fun _ => True` (`SBInst.b4FS`). -/
theorem b4SS_W2Good (k : ℕ) (G : QB Lq → Dig) :
    (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX k).W2Good G :=
  trivial

/-- **`hcLater` AT S'S BLOCK INSTANCES** (the field `J7RestS.hcLater` / `J7DataTQS.hcLater`, every guard, every
conclusion, every later chain). -/
theorem hcLater_b4SS (LC : (HIn → Dig) → LaterCh) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP) (nB : ℕ)
    (Acc Gs Nc : (QB Lq → Dig) → Prop) (C : Fin nB → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin nB) G, Acc G → Gs G → Nc G →
      evLaterG LC cfg.key cfg.domain k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX)
          G k.1) fH G) G → C k G :=
  hcLater_of_good LC cfg.key cfg.domain hs hL _ fH
    (b4SS_W2Good Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX) nB Acc Gs Nc C

end AtS

/-! ## 3. Non-vacuity -/

/-- The event's shape `∃ _, ¬ W2Good` is empty at the instance's `W2Good` (`b = true`) and inhabited at a failing one
(the failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := ¬ (∃ _ : Unit, ¬ (b = true)) ∧ (∃ _ : Unit, ¬ (false = true))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fun ⟨_, h⟩ => h rfl, ⟨(), Bool.false_ne_true⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLat
