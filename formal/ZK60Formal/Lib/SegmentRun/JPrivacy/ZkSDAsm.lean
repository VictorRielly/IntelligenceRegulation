/-
Route (b1), piece [D]: the tower side of the piece-[D] input `ZkSAsm.DPartA`, at its exact types.

* `TowSide Vs Dts`: the draw readers `jdOf` / `bdOf` (answer vector to the parameter library's joint and block draw
  records) and, at every answer vector and every verdict, the joint census and the 26 block censuses at the library's
  rungs (`AstParams.astJointRung (jdOf W v)` etc.).
* **`TowSide.D1`**: with any endpoint family it gives `JNativeL1DataB (Dts verdict) E ks (astJointRung (jdOf W v))
  (astJointTail (jdOf W v)) (fun k => astBlkRung (bdOf W v k)) (fun k => astBlkTail (bdOf W v k))` at every `W`, `v`,
  `verdict` (`ZkSDTow.TowData.ofAst` joined by `withEp`); `TowSide.D1_view` (rfl).
* `TowSide.idle`: the tower side with idle censuses at any draw readers (every `v`, every verdict, also verdicts with
  no admissible input).
* **`dPartA_of`**: a tower side, the host draw reader, an endpoint family, `D2`, `build` and `hdecomp_some` (typed at
  `TowSide.D1`) give `DPartA` for any `BPartA`, with `D1 := S.D1 ep`; `dPartA_of_D1`, `dPartA_of_jdOf` (rfl).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the idle tower side at fixed draw records exists at every answer vector
and verdict and its joint tower law is equal at two inputs; failure control: the block census of
`ZkSDTow.bad_census_fails` breaks the claim identity.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDTow
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSAsm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm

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
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAsm (DPartA)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (OneBlkSourceFill)
open ZK60.Lib.SegmentRun.JPrivacy.B1Shear (basePad)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (execTerminals)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (liftB padsCoinsVia)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow

/-! ## 1. The tower side -/

/-- **The tower side of piece [D]** over an answer-vector family `Vs` and a per-verdict input family `Dts`. -/
structure TowSide (Vs : Unit → Type) (Dts : ℕ → Type) where
  jdOf : (W : Unit) → Vs W → JointTowerDraws
  bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws
  J : (W : Unit) → (v : Vs W) → (verdict : ℕ) →
    JointCensus (Dts verdict) (astJointRung (jdOf W v)) (astJointTail (jdOf W v))
  Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
    BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k))

section Side

variable {Vs : Unit → Type} {Dts : ℕ → Type}

/-- **D1 from the tower side and an endpoint family.** -/
noncomputable def TowSide.D1 {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (verdict : ℕ) → JEndpointPcsData (Dts verdict) E ks)
    (W : Unit) (v : Vs W) (verdict : ℕ) :
    JNativeL1DataB (Dts verdict) E ks (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
      (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k)) :=
  (TowData.ofAst (S.jdOf W v) (S.bdOf W v) (S.J W v verdict) (S.Bk W v verdict)).withEp (ep W v verdict)

theorem TowSide.D1_view {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (verdict : ℕ) → JEndpointPcsData (Dts verdict) E ks)
    (W : Unit) (v : Vs W) (verdict : ℕ) (d : Dts verdict)
    (ω : JNativeL1Coins E (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
      (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k))) :
    (S.D1 ep W v verdict).view d ω =
      ((ep W v verdict).view d ω.1,
        (TowData.ofAst (S.jdOf W v) (S.bdOf W v) (S.J W v verdict) (S.Bk W v verdict)).view d ω) := rfl

theorem TowSide.D1_cosetHb {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (verdict : ℕ) → JEndpointPcsData (Dts verdict) E ks)
    (W : Unit) (v : Vs W) (verdict : ℕ) : (S.D1 ep W v verdict).cosetHb = 7 := rfl

/-- **The idle tower side** at any draw readers. -/
noncomputable def TowSide.idle (jdOf : (W : Unit) → Vs W → JointTowerDraws)
    (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws) : TowSide Vs Dts :=
  ⟨jdOf, bdOf, fun _ _ _ => JointCensus.idle, fun _ _ _ _ => BlkCensus.idle⟩

end Side

/-! ## 2. The piece-[D] input from the tower side -/

section Asm

variable {Hdr PB Θ : Type} {Lq : ℕ} {hL20 : 2 ^ 20 ≤ Lq}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hWeights : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Θ R}
  {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`DPartA` from the tower side**: `D1 := S.D1 ep`, the draw readers from `S`; the host reader, the endpoint
family, `D2`, `build` and `hdecomp_some` are the other inputs. -/
noncomputable def dPartA_of
    (B : BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB)
    (S : TowSide (fun W => Fin (B.FM W).k → Dig) (AdmissibleFor R))
    (hdOf : (W : Unit) → (Fin (B.FM W).k → Dig) → HostDraws)
    (ep : (W : Unit) → (Fin (B.FM W).k → Dig) → (verdict : ℕ) →
      JEndpointPcsData (AdmissibleFor R verdict) jInstalledEpSpec astKs)
    (D2 : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) → (s : Fin 28) →
      ShdSegL2Data GF shdP_K (AdmissibleFor R verdict)
        (JNativeL1Coins jInstalledEpSpec (astJointRung (S.jdOf W v)) (astJointTail (S.jdOf W v))
          (fun k => astBlkRung (S.bdOf W v k)) (fun k => astBlkTail (S.bdOf W v k)))
        (JNativeL1View jInstalledEpSpec astKs (astJointRung (S.jdOf W v)) (fun k => astBlkRung (S.bdOf W v k)))
        (S.D1 ep W v verdict).view (shdSegKind s) (shdSegHosts (astHostCoeffs (hdOf W v)) s) shdP_U (7 : GF)
        (shdP_L2Spec s) (astQs s))
    (build : (W : Unit) → (v : Fin (B.FM W).k → Dig) → (verdict : ℕ) →
      (JNativeL1View jInstalledEpSpec astKs (astJointRung (S.jdOf W v)) (fun k => astBlkRung (S.bdOf W v k)) ×
        ((s : Fin 28) → SegL2View GF shdP_K (shdP_L2Spec s) (astQs s))) × JTowerSaltCoins →
      Option (ClsStmt Hdr) × Except Unit JFrames)
    (hdecomp_some : ∀ W v verdict (x : JAdmInput R) (hx : classifySpecP R x.1 = some verdict)
        (cs : JFullSaltedCoins rJ tJ rB tB),
      (B.FM W).out x cs v =
        build W v verdict
          (((S.D1 ep W v verdict).view ⟨x.1, hx⟩
              (jL1CoinsEquiv (astJoint_coins_eq rJ (astJointRung (S.jdOf W v)) tJ (astJointTail (S.jdOf W v)))
                (fun k => astBlk_coins_eq (rB k) (astBlkRung (S.bdOf W v k)) (tB k) (astBlkTail (S.bdOf W v k)))
                cs.1.1),
            fun s => (D2 W v verdict s).view ⟨x.1, hx⟩
              (jL1CoinsEquiv (astJoint_coins_eq rJ (astJointRung (S.jdOf W v)) tJ (astJointTail (S.jdOf W v)))
                (fun k => astBlk_coins_eq (rB k) (astBlkRung (S.bdOf W v k)) (tB k) (astBlkTail (S.bdOf W v k)))
                cs.1.1) (cs.1.2 s)),
           cs.2)) :
    DPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB B where
  jdOf := S.jdOf
  bdOf := S.bdOf
  hdOf := hdOf
  D1 := S.D1 ep
  D2 := D2
  build := build
  hdecomp_some := hdecomp_some

end Asm

/-! ## 3. Non-vacuity -/

/-- The idle tower side at the fixed draw records of `ZkSDTow`, over `Bool` answer vectors and `Bool` inputs. -/
noncomputable def zkdFixSide : TowSide (fun _ => Bool) (fun _ => Bool) :=
  TowSide.idle (fun _ _ => zkdFixJ) (fun _ _ _ => zkdFixB)

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ (v : Bool) (verdict : ℕ),
    (zkdFixSide.J () v verdict).batWJ = 0 ∧ zkdFixSide.jdOf () v = zkdFixJ
  honestAccepts _ :=
    ((PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons (astJointRung zkdFixJ) (astJointTail zkdFixJ)).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U ((zkdFixSide.J () true 0).tsJ false) z.2.1,
            (z.2.2.1.2, (ChainAt.cons (astJointRung zkdFixJ) (astJointTail zkdFixJ)).view
              (liftB ((zkdFixSide.J () true 0).buildJ false z.2.1 z.1))
              (padsCoinsVia basePad (astJointRung zkdFixJ) (astJointTail zkdFixJ) z.2.2)))))
      = (PMF.uniformOfFintype ((Fin pairFillerCount → GF) ×
        ((Fin sites → GF × GF) × (ChainAt.cons (astJointRung zkdFixJ) (astJointTail zkdFixJ)).Coins))).map
        (fun z => (z.1,
          (execTerminals shdP_U ((zkdFixSide.J () true 0).tsJ true) z.2.1,
            (z.2.2.1.2, (ChainAt.cons (astJointRung zkdFixJ) (astJointTail zkdFixJ)).view
              (liftB ((zkdFixSide.J () true 0).buildJ true z.2.1 z.1))
              (padsCoinsVia basePad (astJointRung zkdFixJ) (astJointTail zkdFixJ) z.2.2)))))) ∧
    ∀ fB : OneBlkSourceFill, ¬ ((ChainAt.cons (astBlkRung zkdFixB) (astBlkTail zkdFixB)).claim
      (liftB ((fun (_ : Bool) (_ : Fin blkTowerSites → GF × GF)
        (_ : OneBlkSourceFill) (_ : Fin firstRungV2.foldShape.r) (_ : Fin firstRungV2.foldShape.n) => (0 : GF))
        true 0 fB)) =
      ∑ i : Fin blkTowerSites, (fun j : Fin blkTowerSites => if j = zkdSite0 then (1 : shdP_K) else 0) i *
        compactTerminals (F := GF) shdP_U 1 1 (fun _ => 1) 0 i)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), fun _ _ => ⟨rfl, rfl⟩,
    (TowData.ofAst zkdFixJ (fun _ => zkdFixB) (zkdFixSide.J () true 0) (zkdFixSide.Bk () true 0)).joint_law_eq
      false true,
    fun fB => bad_census_fails (astBlkRung zkdFixB) (astBlkTail zkdFixB) fB⟩

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm
