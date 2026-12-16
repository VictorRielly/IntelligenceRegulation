/-
Route (b1), D110, piece [D], `D2`: the code's slot checks read off an ACCEPTED owned slot loop, at fixed answer
positions.

* `slotCPos P b s`, `slotRPos P b s r`: the answer positions of slot `s`'s CFS challenge and of its sumcheck round
  `r`'s challenge, for a slot step starting at `b` (`slotProveFixedProg`: the `draws` squeezes, an absorb, the
  challenge, an absorb, then per round an absorb and a squeeze).
* `slotRhoFull P u b s`: the slot's `slotN P s` sumcheck challenges read from the answers `u`.
* **`SlotChecks P u b s`**: the two checks the code makes on these draws before it builds a slot proof
  (`slotProveFixedProg`): the CFS challenge is not zero (`slotProve`: `(slotC ..).isZero`) and no extension
  challenge lies in `{0, 1}`.
* **`ownedSlotStep_some`**: a step of `B1StageOps.ownedSlotStepProg` whose fixed-answer result is `some` was active
  and its draws pass `SlotChecks`.
* **`ownedSlots_some`**: an owned slot loop of `m` slots whose fixed-answer result is `some` was active and slot
  `s + j` (`j < m`) passes `SlotChecks` at `b + slotsFixedLen P s j`.
* `SlotChecks.c_canon_ne`: the CFS challenge is a canonical, nonzero word (the hypothesis `SegPub.spec` takes).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the all-one answers a slot with no draws and no
extension round passes `SlotChecks`; failure control (`nonVacuity_discriminates`): at the all-zero answers the CFS
check fails (`isZero` is `true`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Code
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDRead
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps

/-! ## 1. Slot draw positions and the code's checks -/

/-- Answer position of slot `s`'s CFS challenge, for a step starting at `b`. -/
def slotCPos (P : BlockParams) (b s : ℕ) : ℕ := b + P.draws s + 1

/-- Answer position of slot `s`'s sumcheck round `r` challenge, for a step starting at `b`. -/
def slotRPos (P : BlockParams) (b s r : ℕ) : ℕ := b + P.draws s + 3 + 2 * r + 1

/-- The slot's `slotN P s` sumcheck challenges read from the answers `u` (main rounds, then extension rounds). -/
def slotRhoFull (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : List Fp2 :=
  (List.range (slotN P s)).map fun r => challengeFp2Of (u (slotRPos P b s r))

theorem slotRhoFull_length (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) :
    (slotRhoFull P u b s).length = slotN P s := by
  unfold slotRhoFull
  rw [List.length_map, List.length_range]

/-- **The code's checks on one slot's draws**: the CFS challenge is not zero and no extension challenge is `0`
or `1` (`slotProveFixedProg` refuses otherwise). -/
structure SlotChecks (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : Prop where
  c_ne : (challengeFp2Of (u (slotCPos P b s))).isZero = false
  e_ok : ((slotRhoFull P u b s).drop (slotShape P s).1).any (fun x => x.isZero || decide (x = Fp2.one)) = false

/-- The CFS challenge of a checked slot is a canonical nonzero word. -/
theorem SlotChecks.c_canon_ne {P : BlockParams} {u : ℕ → Dig} {b s : ℕ} (h : SlotChecks P u b s) :
    (challengeFp2Of (u (slotCPos P b s))).Canon ∧ (challengeFp2Of (u (slotCPos P b s))).isZero = false :=
  ⟨ZK60.ProtocolClassify.challengeFp2Of_canon _, h.c_ne⟩

/-! ## 2. One accepted owned slot step -/

private theorem post_some {P : BlockParams} {sel : Option Lane} {stage : Stage} {prepared : PreparedPairSource}
    {s : ℕ} {cur : SlotCursor} {beta gamma alpha : Fp2} {res : Option (SlotProof × SlotRec × Acc) × Tr}
    {p : SlotProof × SlotCursor}
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha res = some p) : ∃ x, res.1 = some x := by
  rcases res with ⟨_ | x, t⟩
  · unfold ownedSlotPost at h
    cases h
  · exact ⟨x, rfl⟩

private theorem ite_some {α : Type} {c : Bool} {x : Option α} {p : α}
    (h : (if c = true then x else none) = some p) : c = true ∧ x = some p := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

/-- **An accepted owned slot step was active and passed the code's slot checks.** -/
theorem ownedSlotStep_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor}
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    active = true ∧ SlotChecks P u b s := by
  unfold ownedSlotStepProg at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog s)) s) b
    (B1StageShape.slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  obtain ⟨hact, h⟩ := ite_some h
  obtain ⟨x, hx⟩ := post_some h
  obtain ⟨_, _, _, hc, _, he, _⟩ :=
    slotProveFixedProg_res_some Lq hL20 _ _ _ _ _ _ _ _ H u b x.1 x.2.1 x.2.2 hx
  exact ⟨(Bool.and_eq_true _ _ |>.mp hact).1, ⟨hc, he⟩⟩

/-! ## 3. An accepted owned slot loop -/

/-- **An accepted owned slot loop of `m` slots was active, and slot `s + j` passed the code's slot checks at its
step's start `b + slotsFixedLen P s j`.** -/
theorem ownedSlots_some {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (H : QB Lq → Dig) (u : ℕ → Dig) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (b : ℕ) {p : List SlotProof × SlotCursor},
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).res H u b).1 =
        some p →
      active = true ∧ ∀ j, j < m → SlotChecks P u (b + slotsFixedLen P s j) (s + j)
  | 0, active, s, cur, b, p, h => by
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    cases active
    · unfold ownedSlotsFixedProg at h
      cases h
    · rfl
  | m + 1, active, s, cur, b, p, h => by
    unfold ownedSlotsFixedProg at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen P s) b
      (B1StageShape.ownedSlotStepProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur)] at h
    generalize hr : (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b
      = r at h
    rcases r with ⟨_ | ⟨sp, cur'⟩, t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m false
          (s + 1) _)] at h
      cases h
    · dsimp only at h
      have hstep := ownedSlotStep_some hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
        (p := (sp, cur')) (by rw [hr])
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m true
          (s + 1) cur')] at h
      generalize hrest : (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1)
        cur').res H u (b + slotFixedLen P s) = rest at h
      rcases rest with ⟨_ | ⟨sps, cur''⟩, t'⟩
      · cases h
      · have ih := ownedSlots_some hL20 P elog sel D prepared stage beta gamma alpha H u m true (s + 1) cur'
          (b + slotFixedLen P s) (p := (sps, cur'')) (by rw [hrest])
        refine ⟨hstep.1, fun j hj => ?_⟩
        rcases j with _ | j
        · rw [show slotsFixedLen P s 0 = 0 from rfl, Nat.add_zero, Nat.add_zero]
          exact hstep.2
        · have hj' := ih.2 j (by omega)
          rw [show b + slotsFixedLen P s (j + 1) = b + slotFixedLen P s + slotsFixedLen P (s + 1) j by
              show b + (slotFixedLen P s + slotsFixedLen P (s + 1) j) = _; omega,
            show s + (j + 1) = s + 1 + j by omega]
          exact hj'

/-! ## 4. Non-vacuity -/

/-- Block parameters with one slot of shape `(1, 0, 1)` and no draws. -/
def nvSlotP : BlockParams :=
  { ZkSD2Code.specBP ⟨27, by decide⟩ with
    geom := ⟨[(1, 0, 1)], [], 0, 0, 0, 0, 0, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
    draws := fun _ => 0 }

/-- The answer word with every byte `1`. -/
def onesDig : Dig := List.Vector.replicate 32 1

private theorem one_isZero : (challengeFp2Of onesDig).isZero = false := by decide

/-- Premise: every answer is the all-one word. Honest: slot `0` of `nvSlotP` passes the code's checks there. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := ∀ i, u i = onesDig
  honestAccepts u := SlotChecks nvSlotP u 0 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => onesDig, fun _ => rfl, ⟨one_isZero, by decide⟩⟩

/-- **Failure control**: at the all-zero answers the CFS check fails. -/
theorem nonVacuity_discriminates : ¬ SlotChecks nvSlotP (fun _ => zeroDig) 0 0 := by
  intro h
  have h0 : (challengeFp2Of zeroDig).isZero = true := by decide
  exact absurd (h.c_ne.symm.trans h0) (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc
