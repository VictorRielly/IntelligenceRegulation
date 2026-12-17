/-
Route (b1), D110: **assembly of the admissible-input witness `ZkSAWit.JDeployedB1WitnessSA`** from its pieces.

* `pOC` / `hrun` / `hbd`: `QLTop.pOC`, `QLTop.pOC_run`, `QLTopB.pOC_bounded` (gated, no premise).
* Piece [B] (`FM`, `hk`, `hP`, `expSpec`): a `ZkSAInst.BPartA`; at the deployed protocol `ZkSAInst.bPartA`, whose
  premises `hdom` / `hfit` come here from the seal's public premises (`hdomS`, `hfitS`): `bPartS`.
* Piece [C] (`rJv tJv rBv tBv hJc hBc ks qs hc`): the parameter library (`AstParams`): the joint / block first rung
  and tail chain built from the draw records `jdOf W v`, `bdOf W v k` (`astJointRung`, `astJointTail`, `astBlkRung`,
  `astBlkTail`), the host coefficients from `hdOf W v` (`astHostCoeffs`), `ks = astKs`, `qs = astQs`, `hJc` / `hBc`
  from `astJoint_coins_eq` / `astBlk_coins_eq` (equalities of the coin types at every parameter).
* Piece [D] (`DPartA`): the draw readers `jdOf bdOf hdOf` (the run's draws at the answer vector `v`; the library
  leaves them to the consumer) and the four fields `D1 D2 build hdecomp_some`, typed exactly as the witness needs them
  at the [C] objects above. `DPartA` is a NAMED input: it carries no conclusion of the seal; `hdecomp_some` is the
  two-level decomposition of the model's output, the piece the decomposition lane proves.

`assembleSA B Dp` / `assembleS .. Dp : JDeployedB1WitnessSA ..`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the header and domain fits `hfitS` / `hdomS` produce, at `Lq = 2 ^ 20`
(`64 + 88 + 2,469 + 56 + 84 = 2,761` and `86` bytes); failure control (`nonVacuity_discriminates`): `Lq = 2,000`
breaks the header fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSAWit
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSAInst
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTopB
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstParams
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm

open scoped ENNReal BigOperators
open Finset
open ZK60 ZK60.Block ZK60.Circuit ZK60.D76 ZK60.Exec ZK60.Hiding ZK60.HonestShield
open ZK60.ZKW16
open ZK60.B6b
open ZK60.J ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.Privacy
open ZK60.Lib.SegmentRun.JPrivacy.Leakage hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.Schedule hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JPointCountingBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SaltAwareHiding hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1Exposure hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1FSSpec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (JNativeL1DataB jNativeTwoLevelSaltB_hHV)
open ZK60.Lib.SegmentRun.JPrivacy.B1Witness hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAWit (JDeployedB1WitnessSA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA bPartA)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes jHdrShapeBytes jHdrParamsBytes jHdrChunkBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS hdrLensS hL_of_domS)

section Asm

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **Piece [D] of the admissible-input witness at the parameter library's objects**: the draw readers and the four
decomposition fields, typed exactly as `JDeployedB1WitnessSA` needs them for `rJv W v = astJointRung (jdOf W v)` etc. -/
structure DPartA (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    where
  jdOf : (W : Unit) → (Fin (B.FM W).k → Dig) → JointTowerDraws
  bdOf : (W : Unit) → (Fin (B.FM W).k → Dig) → Fin blocks → BlkTowerDraws
  hdOf : (W : Unit) → (Fin (B.FM W).k → Dig) → HostDraws
  D1 : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    JNativeL1DataB (AdmissibleFor R verdict) jInstalledEpSpec astKs (astJointRung (jdOf W v))
      (astJointTail (jdOf W v)) (fun k => astBlkRung (bdOf W v k)) (fun k => astBlkTail (bdOf W v k))
  D2 : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
    ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
      (JNativeL1Coins jInstalledEpSpec (astJointRung (jdOf W v)) (astJointTail (jdOf W v))
        (fun k => astBlkRung (bdOf W v k)) (fun k => astBlkTail (bdOf W v k)))
      (JNativeL1View jInstalledEpSpec astKs (astJointRung (jdOf W v)) (fun k => astBlkRung (bdOf W v k)))
      (D1 W v verdict).view (shdSegKind s) (shdSegHosts (astHostCoeffs (hdOf W v)) s) shdP_U (7 : GF)
      (shdP_L2Spec s) (astQs s)
  build : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) →
    (JNativeL1View jInstalledEpSpec astKs (astJointRung (jdOf W v)) (fun k => astBlkRung (bdOf W v k)) ×
      ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s))) × JTowerSaltCoins →
    Option (ClsStmt Hdr) × Except Unit JFrames
  hdecomp_some : ∀ W v verdict (x : JAdmInput R) (hx : classifySpecP R x.1 = some verdict)
      (cs : JFullSaltedCoins rJ tJ rB tB),
    (B.FM W).out x cs v =
      build W v verdict
        (((D1 W v verdict).view ⟨x.1, hx⟩
            (jL1CoinsEquiv (astJoint_coins_eq rJ (astJointRung (jdOf W v)) tJ (astJointTail (jdOf W v)))
              (fun k => astBlk_coins_eq (rB k) (astBlkRung (bdOf W v k)) (tB k) (astBlkTail (bdOf W v k)))
              cs.1.1),
          fun s => (D2 W v verdict s).view ⟨x.1, hx⟩
            (jL1CoinsEquiv (astJoint_coins_eq rJ (astJointRung (jdOf W v)) tJ (astJointTail (jdOf W v)))
              (fun k => astBlk_coins_eq (rB k) (astBlkRung (bdOf W v k)) (tB k) (astBlkTail (bdOf W v k)))
              cs.1.1) (cs.1.2 s)),
         cs.2)

/-- **The admissible-input witness from pieces [B] and [D]** ([C] and the prover fields are filled here). -/
noncomputable def assembleSA
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (Dp : DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB B) :
    JDeployedB1WitnessSA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB where
  pOC := QLTop.pOC Lq hL20 R hR hWeights hIn hOut cfg dBase
  hrun W H x c := QLTop.pOC_run Lq hL20 R hR hWeights hIn hOut cfg dBase W H x c
  hbd W x c := QLTopB.pOC_bounded Lq hL20 R hR hWeights hIn hOut cfg dBase W x c
  FM := B.FM
  hk := B.hk
  hP := B.hP
  rJv W v := astJointRung (Dp.jdOf W v)
  tJv W v := astJointTail (Dp.jdOf W v)
  rBv W v k := astBlkRung (Dp.bdOf W v k)
  tBv W v k := astBlkTail (Dp.bdOf W v k)
  hJc W v := astJoint_coins_eq rJ (astJointRung (Dp.jdOf W v)) tJ (astJointTail (Dp.jdOf W v))
  hBc W v k := astBlk_coins_eq (rB k) (astBlkRung (Dp.bdOf W v k)) (tB k) (astBlkTail (Dp.bdOf W v k))
  ks := astKs
  qs := astQs
  hc W v := astHostCoeffs (Dp.hdOf W v)
  D1 := Dp.D1
  D2 := Dp.D2
  build := Dp.build
  hdecomp_some := Dp.hdecomp_some
  expSpec := B.expSpec

include hL20 in
/-- The run domain's start message fits (`86 ≤ 2 ^ 20 ≤ Lq`), from the seal's public `hdom`. -/
theorem hdomS (hdom : cfg.domain = jRunDomainBytes) : (startMsg cfg.domain).length ≤ Lq :=
  hL_of_domS hdom hL20

include hL20 in
/-- The pinned header fits (`64 + (88 + 2,469 + 56 + 84) = 2,761 ≤ 2 ^ 20 ≤ Lq`), from the seal's public `hp`. -/
theorem hfitS (hp : JHdrPinS cfg.hw) :
    64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length + (cfg.hw cfg.hdr).chunk.length + 84)
      ≤ Lq := by
  obtain ⟨h1, h2, h3⟩ := hp cfg.hdr
  obtain ⟨l1, l2, l3⟩ := hdrLensS
  rw [h1, h2, h3, l1, l2, l3]
  omega

/-- **Piece [B] at the seal's public premises** (`hPins`, `hdom`, `hp`). -/
noncomputable def bPartS (hPins : JConfigPinsS R cfg) (hdom : cfg.domain = jRunDomainBytes) (hp : JHdrPinS cfg.hw) :
    BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB :=
  bPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins (hdomS Lq hL20 R cfg hdom)
    (hfitS Lq hL20 R cfg hp)

/-- **The admissible-input witness at the seal's public premises and piece [D]**. -/
noncomputable def assembleS (hPins : JConfigPinsS R cfg) (hdom : cfg.domain = jRunDomainBytes)
    (hp : JHdrPinS cfg.hw)
    (Dp : DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB
      (bPartS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hdom hp)) :
    JDeployedB1WitnessSA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB :=
  assembleSA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB _ Dp

end Asm

/-! ## Non-vacuity -/

section NonVac

/-- Premise: `2 ^ 20 ≤ Lq`; honest: the header fit and the domain fit at the pinned lengths. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises Lq := 2 ^ 20 ≤ Lq
  honestAccepts Lq := 64 + (88 + 2469 + 56 + 84) ≤ Lq ∧ 86 ≤ Lq

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(2 ^ 20 : ℕ), le_rfl, by decide, by decide⟩

/-- Failure control: `Lq = 2,000` breaks the header fit. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (2000 : ℕ) := by
  show ¬ (64 + (88 + 2469 + 56 + 84) ≤ 2000 ∧ 86 ≤ 2000)
  decide

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm
