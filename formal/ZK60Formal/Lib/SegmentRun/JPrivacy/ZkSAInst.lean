/-
Route (b1), D110, ruling on the refused-input route, piece [B]: **the admissible-input fields of the witness twin
`ZkSAWit.JDeployedB1WitnessSA` at the deployed protocol** (`bPartA`): `FM`, `hk`, `hP`, `expSpec`.

With an admissible input (`Nonempty (JAdmInput R)`): `FM := B1FSModel.jB1FM`, `hk` by `rfl` (`k = jZKShape.pts`),
`hP := B1FSModel.jB1FM_prove`, `expSpec := B1ExpSpec.jB1ExpSpec`, all gated and unchanged (nS / nD / nH / depF and the
caps are `jB1ExpSpec`'s). Without one: `FM` is the model over the empty input type (`emptyFM`; `hP` and `expSpec` are
vacuous). Premises: the public `hPins`, `hdom`, `hfit` of `jB1FM_prove` (all from FinSl12's public premises, see the
lane record).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty-input model over `Empty` has `jZKShape.pts` points;
failure control (`nonVacuity_discriminates`): not `jZKShape.pts + 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ExpSpec

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst

open ZK60 ZK60.Exec ZK60.ZKW16 ZK60.HonestShield
open ZK60.J (blocks)
open ZK60.ProtocolClassify (ClsStmt abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS jDeployedShieldProtocolS)
open ZK60.Lib.SegmentRun.JPrivacy.B1DepFS (FSModelD)
open ZK60.Lib.SegmentRun.JPrivacy.B1HidJoint (JB1SpecJ)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1FSModel (jB1FM jB1FM_prove)
open ZK60.Lib.SegmentRun.JPrivacy.B1ExpSpec (jB1ExpSpec)

/-! ## 1. The model over an empty input type -/

section Empty

variable {Q D X C Out : Type}

/-- A model with `jZKShape.pts` points over an input type with no element (every field is vacuous). -/
def emptyFM [IsEmpty X] (pad : Q) : FSModelD Q D X C Out where
  k := jZKShape.pts
  dep _ _ _ := ∅
  pts x := isEmptyElim x
  out x := isEmptyElim x
  vis _ _ := False
  vp _ _ _ _ := pad
  causal x := isEmptyElim x
  dep_sep _ _ _ _ _ := rfl
  sep x := isEmptyElim x
  vis_pts x := isEmptyElim x

end Empty

/-! ## 2. The fields of piece [B] -/

section BPart

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws)
  (rJ : JJointFirstRung) (tJ : JJointTailChain)
  (rB : Fin blocks → JBlkFirstRung) (tB : Fin blocks → JBlkTailChain)

/-- **The admissible-input fields of the witness twin**, exactly as `JDeployedB1WitnessSA` types them. -/
structure BPartA where
  FM : Unit → FSModelD (QB Lq) Dig (JAdmInput R) (JFullSaltedCoins rJ tJ rB tB)
    (Option (ClsStmt Hdr) × Except Unit JFrames)
  hk : ∀ W, (FM W).k = jZKShape.pts
  hP : ∀ W H (x : JAdmInput R) c,
    (jDeployedShieldProtocolS Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB).prove H W x.1 c =
      (FM W).prove H x c
  expSpec : ∀ W x H, JB1SpecJ (FM W) x H

/-- `jB1FM` at the deployed protocol (an admissible input exists). -/
noncomputable def bPartAdm (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
      (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq)
    (hx0 : Nonempty (JAdmInput R)) :
    BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB where
  FM _ := jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom
    (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase hx0 rJ tJ rB tB
  hk _ := rfl
  hP _ H x c := (jB1FM_prove Lq hL20 R hR hWeights hIn hOut cfg hPins hdom hfit dBase hx0 H x c).symm
  expSpec _ x H := jB1ExpSpec Lq hL20 R hR hWeights hIn hOut cfg hdom
    (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase hx0 x H

/-- The empty-input case (no admissible input). -/
noncomputable def bPartEmpty (hx0 : ¬ Nonempty (JAdmInput R)) :
    BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB :=
  haveI : IsEmpty (JAdmInput R) := not_nonempty_iff.mp hx0
  { FM := fun _ => emptyFM ((none, ⟨[], Nat.zero_le _⟩) : QB Lq)
    hk := fun _ => rfl
    hP := fun _ _ x _ => isEmptyElim x
    expSpec := fun _ x _ => isEmptyElim x }

open Classical in
/-- **Piece [B] of the witness twin at the deployed protocol**, by cases on an admissible input. -/
noncomputable def bPartA (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
      (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq) :
    BPartA (Hdr := Hdr) (PB := PB) (Θ := Θ) Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB :=
  if hx0 : Nonempty (JAdmInput R) then bPartAdm Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit hx0
  else bPartEmpty Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hx0

open Classical in
/-- With an admissible input, the model of piece [B] is `jB1FM` (the model piece [D]'s `hdecomp_some` reads). -/
theorem bPartA_FM_adm (hPins : JConfigPinsS R cfg) (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hfit : 64 + ((cfg.hw cfg.hdr).shape.length + (cfg.hw cfg.hdr).params.length +
      (cfg.hw cfg.hdr).chunk.length + 84) ≤ Lq) (hx0 : Nonempty (JAdmInput R)) (W : Unit) :
    (bPartA Lq hL20 R hR hWeights hIn hOut cfg dBase rJ tJ rB tB hPins hdom hfit).FM W =
      jB1FM Lq hL20 R hR hWeights hIn hOut cfg hdom
        (by have : abLabShape.length ≤ 100 := (by decide); omega) dBase hx0 rJ tJ rB tB := by
  unfold bPartA
  rw [dite_eq_left hx0]
  rfl

end BPart

/-! ## 3. Non-vacuity -/

section NonVac

/-- Premise: a point count; honest: it is the empty-input model's. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = jZKShape.pts
  honestAccepts n := (emptyFM (Q := ℕ) (D := Bool) (X := Empty) (C := Unit) (Out := Unit) 0).k = n

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨jZKShape.pts, rfl, rfl⟩

/-- Failure control: `jZKShape.pts + 1` points is not the empty-input model's count. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts (jZKShape.pts + 1) := by
  show ¬ jZKShape.pts = jZKShape.pts + 1
  omega

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst
