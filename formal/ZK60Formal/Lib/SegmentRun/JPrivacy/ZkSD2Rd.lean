/-
Route (b1), D110, piece [D], `D2`: the per-segment readers of the public half, at the whole run's fixed answer
positions, and the public half `SegPub` at every accepted answer vector.

* `segP s`: segment `s`'s slot parameters at the fixed schedule (`jIncP0`, `cBlkP`, `cCfg.output.bp`);
  `segSlotPos s t`: the start of slot `t`'s step in the whole run (IN-C at `jInBase`, block `k` at
  `jBlkBase + jBlkLen * k`, OUT-C at `jOutBase`; `ZkSD2Stg`'s slot bases plus `slotsFixedLen`).
* **`segCs u s t`**, **`segRhos u s t`**: slot `t`'s CFS challenge and its `slotN` sumcheck challenges read from the
  answers `u` (`ZkSD2Acc.slotCPos`, `slotRhoFull`); `segP_slotN`: `slotN (segP s) t = (shdP_L2Spec s).n t + 1`
  (J's slot geometry is `shdP_L2Spec`'s), so `segRhos_length`.
* `segMaskBase s`: the start of segment `s`'s mask opener (`zkBMaskFixedProg`: IN-C at `jInOpenBase`, block `k` at
  `jBlkBodyBase k + 1258`, OUT-C at `jOutOpenBase`), with `S = shdSegNS s` masks; **`segTheta`**, **`segRs`**
  (`2 S + 2` row coefficients), **`segIdx`** (the `256` column indices `idxOf mDom mQ` of the `64` squeezes, in order,
  repeats kept): the positions of `HonestShield.zkBMaskFixedProg_res_eq`.
* **`segChecks`**: `jAccepts .. v` gives `SlotChecks (segP s) (extend v) (segSlotPos s t) t` at every segment and
  slot (from `ZkSD2Run.jAccepts_checks`), so **`segCs_ok`**: every `segCs` is canonical and not zero.
* **`segPubAt`**: the deployed public half `ZkSD2Code.SegPub.spec` at these readers; **`pubOfAcc`**: the public half of
  every segment at every accepted answer vector (no further condition).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the all-one answers every `segCs` is a canonical nonzero word;
failure control (`nonVacuity_discriminates`): at the all-zero answers it is zero.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.HonestShield
open ZK60.HonestClassify (slotN)
open ZK60.Exec.Link (idxOf)
open ZK60.ProtocolClassify (shdP_K shdP_U abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (jInBase jBlkBase jOutBase JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jBlkLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jInOpenBase jOutOpenBase jBlkBodyBase)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Pub (SegPub)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (SlotChecks slotCPos slotRhoFull slotRhoFull_length)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (incSlotBase blkSlotBase outcSlotBase)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-! ## 1. Segment geometry at the fixed schedule -/

/-- The block of a middle segment. -/
def segBlk (s : Fin 28) (_h0 : s.val ≠ 0) (h27 : s.val ≠ 27) : Fin blocks :=
  ⟨s.val - 1, by have := s.isLt; show s.val - 1 < 26; omega⟩

/-- Segment `s`'s slot parameters at the fixed schedule. -/
def segP (s : Fin 28) : BlockParams :=
  if s.val = 0 then jIncP0 else if s.val = 27 then cCfg.output.bp else cBlkP

/-- The start of segment `s`'s slot loop in the whole run. -/
def segSlot0 (s : Fin 28) : ℕ :=
  if h0 : s.val = 0 then incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase
  else if h27 : s.val = 27 then outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase
  else
    blkSlotBase (.inr (.blkA (segBlk s h0 h27)))
      (.inl (.segM ⟨(segBlk s h0 h27).val + 1, by
        have := (segBlk s h0 h27).isLt; change (segBlk s h0 h27).val < 26 at this; omega⟩))
      (.inr (.blkH (segBlk s h0 h27))) (jBlkBase + jBlkLen * (segBlk s h0 h27).val)

/-- The start of slot `t`'s step in the whole run. -/
def segSlotPos (s : Fin 28) (t : ℕ) : ℕ := segSlot0 s + slotsFixedLen (segP s) 0 t

/-- **Slot `t`'s CFS challenge** read from the answers. -/
def segCs (u : ℕ → Dig) (s : Fin 28) (t : Fin (shdSegNS s)) : Fp2 :=
  challengeFp2Of (u (slotCPos (segP s) (segSlotPos s t) t))

/-- **Slot `t`'s sumcheck challenges** read from the answers (main rounds, then extension rounds). -/
def segRhos (u : ℕ → Dig) (s : Fin 28) (t : Fin (shdSegNS s)) : List Fp2 :=
  slotRhoFull (segP s) u (segSlotPos s t) t

/-- **J's slot variable counts are `shdP_L2Spec`'s.** -/
theorem segP_slotN : ∀ (s : Fin 28) (t : Fin (shdSegNS s)), slotN (segP s) t.val = (shdP_L2Spec s).n t + 1 := by
  decide

theorem segRhos_length (u : ℕ → Dig) (s : Fin 28) (t : Fin (shdSegNS s)) :
    (segRhos u s t).length = (shdP_L2Spec s).n t + 1 := by
  unfold segRhos
  rw [slotRhoFull_length]
  exact segP_slotN s t

/-! ## 2. The slot checks at every segment, from `jAccepts` -/

/-- **`jAccepts .. v` gives the code's slot checks at every segment and slot.** -/
theorem segChecks {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (s : Fin 28) (t : Fin (shdSegNS s)) : SlotChecks (segP s) (extend v) (segSlotPos s t) t := by
  obtain ⟨hInC, hBlk, hOutC⟩ := ZkSD2Run.jAccepts_checks Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v
    hacc (Classical.choice hx0) (Classical.choice inferInstance)
  have ht := t.isLt
  unfold segSlotPos segP segSlot0
  by_cases h0 : s.val = 0
  · rw [if_pos h0, dif_pos h0]
    have : shdSegNS s = 4 := by unfold shdSegNS; rw [if_pos h0]
    exact hInC.2 t.val (by omega)
  · by_cases h27 : s.val = 27
    · rw [if_neg h0, if_pos h27, dif_neg h0, dif_pos h27]
      have : shdSegNS s = 8 := by unfold shdSegNS; rw [if_neg h0, if_pos h27]
      exact hOutC.2 t.val (by omega)
    · rw [if_neg h0, if_neg h27, dif_neg h0, dif_neg h27]
      have : shdSegNS s = 23 := by unfold shdSegNS; rw [if_neg h0, if_neg h27]
      exact (hBlk (segBlk s h0 h27)).2 t.val (by omega)

/-- **Every slot challenge of an accepted run is a canonical nonzero word.** -/
theorem segCs_ok {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) (s : Fin 28) :
    ∀ t, (segCs (extend v) s t).Canon ∧ (segCs (extend v) s t).isZero = false := fun t =>
  (segChecks Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc s t).c_canon_ne

/-! ## 3. The mask opener's draws -/

/-- The start of segment `s`'s mask opener in the whole run. -/
def segMaskBase (s : Fin 28) : ℕ :=
  if h0 : s.val = 0 then jInOpenBase
  else if h27 : s.val = 27 then jOutOpenBase
  else jBlkBodyBase (segBlk s h0 h27) + 1258

/-- **The opener's `θ`.** -/
def segTheta (u : ℕ → Dig) (s : Fin 28) : Fp2 := challengeFp2Of (u (segMaskBase s))

/-- **The opener's `2 S + 2` row coefficients.** -/
def segRs (u : ℕ → Dig) (s : Fin 28) : List Fp2 :=
  (List.range (2 * shdSegNS s + 2)).map fun j => challengeFp2Of (u (segMaskBase s + 2 + j))

/-- The opener's `64` index squeezes. -/
def segSq (u : ℕ → Dig) (s : Fin 28) : List Dig :=
  (List.range ((mQ + 3) / 4)).map fun j => u (segMaskBase s + 2 + (2 * shdSegNS s + 2) + 1 + j)

/-- **The opener's `256` column indices**, in order, repeats kept (`idxOf mDom mQ` of the squeezes). -/
def segIdx (u : ℕ → Dig) (s : Fin 28) : Fin 256 → Fin 4096 :=
  fun q => ⟨(idxOf mDom mQ (segSq u s)).getD q.val 0 % 4096, Nat.mod_lt _ (by decide)⟩

/-! ## 4. The public half -/

/-- **The deployed public half of segment `s`** at the readers (`SegPub.spec`). -/
noncomputable def segPubAt (u : ℕ → Dig) (s : Fin 28) (ν : ShdHostCoeffs shdP_K)
    (hcs : ∀ t, (segCs u s t).Canon ∧ (segCs u s t).isZero = false) : SegPub s ν :=
  ZkSD2Code.SegPub.spec (segCs u s) hcs (segRhos u s) (segRhos_length u s) (segTheta u s) (segRs u s) (segIdx u s)

theorem segPubAt_P (u : ℕ → Dig) (s : Fin 28) (ν : ShdHostCoeffs shdP_K)
    (hcs : ∀ t, (segCs u s t).Canon ∧ (segCs u s t).isZero = false) :
    (segPubAt u s ν hcs).P =
      ZkSD2Pub.mPub256 s (ZkSD2Code.specFs s ν (segCs u s) (segRhos u s)) (segTheta u s) (segRs u s) (segIdx u s) :=
  rfl

/-- **The public half of every segment at every accepted answer vector.** -/
noncomputable def pubOfAcc {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (s : Fin 28) (ν : ShdHostCoeffs shdP_K) : SegPub s ν :=
  segPubAt (extend v) s ν (segCs_ok Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc s)

/-! ## 5. Non-vacuity -/

/-- Premise: every answer is the all-one word. Honest: every slot challenge of every segment is canonical and not
zero there. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := ∀ i, u i = ZkSD2Acc.onesDig
  honestAccepts u := ∀ s t, (segCs u s t).Canon ∧ (segCs u s t).isZero = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => ZkSD2Acc.onesDig, fun _ => rfl, fun _ _ =>
    ⟨ZK60.ProtocolClassify.challengeFp2Of_canon _, by
      show (challengeFp2Of ZkSD2Acc.onesDig).isZero = false
      decide⟩⟩

/-- **Failure control**: at the all-zero answers the slot challenge is zero. -/
theorem nonVacuity_discriminates (s : Fin 28) (t : Fin (shdSegNS s)) :
    (segCs (fun _ => zeroDig) s t).isZero = true := by
  show (challengeFp2Of zeroDig).isZero = true
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd
