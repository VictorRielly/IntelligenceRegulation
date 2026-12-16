/-
Route (b1), piece [D]: the tower side (`ZkSDAsm.TowSide`) with the ACTUAL joint census on the accepting set.

* `JointReaders Vs Dts`: the readers the joint census needs, as functions of the answer vector only: the acceptance
  predicate `good`, the answer reader `u`, the 54 site selections `Sel` (`ZkSDJCen.SiteSel`), their code checks on
  `good` (`hsel`), and the input messages `msg` of every verdict's inputs with their lengths.
* **`TowSide.ofReaders`**: `jdOf W v := jointDrawsAt (u W v) jointBase (jTerms (Sel W v))` and, at every answer vector
  and verdict, the joint census `JointCensus.pick (good W v) (jointCensusOf ..)`: the actual census where `good` holds,
  the idle census elsewhere; the block draw readers and censuses are the other inputs.
* `ofReaders_J_pos`, `ofReaders_J_neg`, `ofReaders_tsJ` (on `good`, the terminals are `selTerm` of the site's
  selection on the input's plane), `ofReaders_jdOf` (rfl).

So at S, with `good W v := jAccepts .. v`, every `v` outside `good` is refused (`SolB1DRefusal.model_refused_at`), and
on `good` the only obligations left on the joint side are the readers `Sel` / `msg` and `hsel` (the acceptance
transfer of the site checks).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): readers with one good answer vector (every site selects the one-word
table of `ZkSDJCen`) give a tower side whose terminal there is the selection's (one slice); failure control: at the
other answer vector the census is the idle one (no slice, zero batching weights).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDJCen

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSide

open ZK60 ZK60.Exec ZK60.J
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (JointTowerDraws BlkTowerDraws astJointRung astJointTail astBlkRung
  astBlkTail)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTow (JointCensus BlkCensus)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDAsm (TowSide)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDRead (jointDrawsAt jointBase)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk selTerm planeOf jTerms jointCensusOf nvSel nvSel_ok)

/-- **The joint readers**: functions of the answer vector only (and the input messages of each verdict). -/
structure JointReaders (Vs : Unit → Type) (Dts : ℕ → Type) where
  good : (W : Unit) → Vs W → Prop
  u : (W : Unit) → Vs W → ℕ → Dig
  Sel : (W : Unit) → Vs W → Fin sites → SiteSel
  hsel : ∀ W v, good W v → ∀ i, SelOk (Sel W v i)
  msg : (verdict : ℕ) → Dts verdict → List Fp
  hmsg : ∀ verdict d, (msg verdict d).length = planes * width

section Side

variable {Vs : Unit → Type} {Dts : ℕ → Type}

/-- The joint draw reader of the readers. -/
noncomputable def JointReaders.jdOf (R : JointReaders Vs Dts) (W : Unit) (v : Vs W) : JointTowerDraws :=
  jointDrawsAt (R.u W v) jointBase (jTerms (R.Sel W v))

/-- **The joint census at an answer vector and verdict**: the actual one on `good`, the idle one elsewhere. -/
noncomputable def JointReaders.census (R : JointReaders Vs Dts) (W : Unit) (v : Vs W) (verdict : ℕ) :
    JointCensus (Dts verdict) (astJointRung (R.jdOf W v)) (astJointTail (R.jdOf W v)) :=
  JointCensus.pick (R.good W v) fun h =>
    jointCensusOf (R.u W v) jointBase (R.Sel W v) (R.hsel W v h) (R.msg verdict) (R.hmsg verdict)

/-- **The tower side from the joint readers** and the block draw readers and censuses. -/
noncomputable def TowSide.ofReaders (R : JointReaders Vs Dts) (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws)
    (Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
      BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k))) : TowSide Vs Dts :=
  ⟨R.jdOf, bdOf, R.census, Bk⟩

theorem ofReaders_jdOf (R : JointReaders Vs Dts) (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws)
    (Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
      BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k))) (W : Unit) (v : Vs W) :
    (TowSide.ofReaders R bdOf Bk).jdOf W v = jointDrawsAt (R.u W v) jointBase (jTerms (R.Sel W v)) := rfl

theorem ofReaders_J_pos (R : JointReaders Vs Dts) (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws)
    (Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
      BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k)))
    (W : Unit) (v : Vs W) (verdict : ℕ) (h : R.good W v) :
    (TowSide.ofReaders R bdOf Bk).J W v verdict =
      jointCensusOf (R.u W v) jointBase (R.Sel W v) (R.hsel W v h) (R.msg verdict) (R.hmsg verdict) :=
  JointCensus.pick_pos _ h

theorem ofReaders_J_neg (R : JointReaders Vs Dts) (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws)
    (Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
      BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k)))
    (W : Unit) (v : Vs W) (verdict : ℕ) (h : ¬ R.good W v) :
    (TowSide.ofReaders R bdOf Bk).J W v verdict = JointCensus.idle :=
  JointCensus.pick_neg _ h

/-- On `good`, the joint terminals are the selections' terminals on the input's planes. -/
theorem ofReaders_tsJ (R : JointReaders Vs Dts) (bdOf : (W : Unit) → Vs W → Fin blocks → BlkTowerDraws)
    (Bk : (W : Unit) → (v : Vs W) → (verdict : ℕ) → (k : Fin blocks) →
      BlkCensus (Dts verdict) (astBlkRung (bdOf W v k)) (astBlkTail (bdOf W v k)))
    (W : Unit) (v : Vs W) (verdict : ℕ) (h : R.good W v) (d : Dts verdict) (i : Fin sites) :
    ((TowSide.ofReaders R bdOf Bk).J W v verdict).tsJ d i = selTerm (R.Sel W v i) (planeOf (R.msg verdict d) i.val) := by
  rw [ofReaders_J_pos R bdOf Bk W v verdict h]
  rfl

end Side

/-! ## Non-vacuity -/

/-- Readers over `Bool` answer vectors (`true` good) and one-message inputs: every site selects the one-word table. -/
noncomputable def nvReaders : JointReaders (fun _ => Bool) (fun _ => Unit) where
  good _ v := v = true
  u _ _ _ := zeroDig
  Sel _ _ _ := nvSel
  hsel _ _ _ _ := nvSel_ok
  msg _ _ := List.replicate (planes * width) Fp.zero
  hmsg _ _ := List.length_replicate

/-- The fixed block draw record of `ZkSDTow`, idle block censuses. -/
noncomputable def nvSide : TowSide (fun _ => Bool) (fun _ => Unit) :=
  TowSide.ofReaders nvReaders (fun _ _ _ => ZkSDTow.zkdFixB) (fun _ _ _ _ => BlkCensus.idle)

/-- A site. -/
def nvSite : Fin sites := ⟨0, by decide⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := nvReaders.good () true ∧ ¬ nvReaders.good () false
  honestAccepts _ := ((nvSide.J () true 0).tsJ () nvSite).slices = [(0, ZK60.J.Blk.w2 Fp2.one)] ∧
    ((nvSide.J () false 0).tsJ () nvSite).slices = [] ∧ (nvSide.J () false 0).batWJ = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hn : ¬ nvReaders.good () false := Bool.false_ne_true
  have hneg : nvSide.J () false 0 = JointCensus.idle := by
    unfold nvSide
    exact ofReaders_J_neg nvReaders _ _ () false 0 hn
  refine ⟨(), ⟨rfl, hn⟩, ?_, ?_, ?_⟩
  · unfold nvSide
    rw [ofReaders_tsJ nvReaders _ _ () true 0 rfl () nvSite]
    rfl
  · rw [hneg]
    rfl
  · rw [hneg]
    rfl

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSide
