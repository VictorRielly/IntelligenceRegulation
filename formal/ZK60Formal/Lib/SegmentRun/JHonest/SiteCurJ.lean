/-
J8 completeness, the squeeze-freshness premise, part 25 (item 3 of the session-47 brief, generic layer): **the slot
cursor by queries**.

Every slot-loop site (kinds 2, 3, 4 and the collision sites, at IN-C, the blocks and OUT-C) reads the prover's slot
cursor at a slot `i` (`InstalledCover28Base.proveSlotCursor`, a prefix of the owned slot loop). Here, generic over the
stage's parameters:
* **`slotCurOC`**: the first `i` steps of `QLSlot.advanceOC` from a cursor, returning the cursor (none on a refusal);
  **`slotCurOC_run`**: its run is `proveSlotCursor` at `liftH G`;
* **`discX_slotCurOC`**: from the cursor's counter it advances exactly `FreshSlotJ.loopSq` (`discX_advanceOC`);
* **`slotCurOC_bounded`**: at most `QLSlot.loopB` queries;
* the prover's slot keeps the transcript key (`slotProve_keyC`, `jStSlotProve_key`, `proveOwnedSlot_key`,
  `advance_key`), so **`proveSlotCursor_key`**: the cursor's transcript carries the start's key.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): zero steps return the start cursor with no query; failure control: one
step of a one-draw slot is not free (`QLSlot.ncChVec_not_bounded0`'s squeeze).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteAtJ
import ZK60Formal.Lib.SegmentRun.JHonest.FreshSlotJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SiteCurJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.J ZK60.J.Run
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor advance)
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (proveSlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (advanceOC advanceOC_run advanceOC_bounded loopB jStPB slotFin slotProve_eq jStTail)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc DiscX oC eC discX_bind discX_ret discX_d_eq)
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (loopSq slotSq discX_advanceOC slotFin_tr)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (challengeFp2Vec_key)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The cursor by queries -/

section Cursor

variable {L : ℕ} (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

/-- **The slot cursor at slot `i` by queries**: `i` owned slot steps from `cur` (none on a refusal). -/
def slotCurOC : ℕ → ℕ → SlotCursor → OC (QB L) Dig (Option SlotCursor)
  | 0, _, cur => .ret (some cur)
  | i + 1, s, cur => (advanceOC P elog sel D prepared stage beta gamma alpha s cur).bind fun x =>
      match x with
      | .ok pn => slotCurOC i (s + 1) pn.2
      | .error _ => .ret none

theorem slotCurOC_run (G : QB L → Dig) : ∀ (i s : ℕ) (cur : SlotCursor),
    (slotCurOC P elog sel D prepared stage beta gamma alpha i s cur).run G
      = proveSlotCursor (liftH G) P elog sel D prepared stage beta gamma alpha i s cur
  | 0, s, cur => rfl
  | i + 1, s, cur => by
    rw [slotCurOC, OC.run_bind, advanceOC_run]
    simp only [proveSlotCursor]
    cases advance (liftH G) P elog sel D prepared stage beta gamma alpha s cur with
    | error e => rfl
    | ok pn =>
      obtain ⟨p, nx⟩ := pn
      exact slotCurOC_run G i (s + 1) nx

theorem slotCurOC_bounded : ∀ (i s : ℕ) (cur : SlotCursor),
    (slotCurOC (L := L) P elog sel D prepared stage beta gamma alpha i s cur).Bounded (loopB P elog i s)
  | 0, s, cur => by
    rw [slotCurOC]
    trivial
  | i + 1, s, cur => by
    rw [slotCurOC]
    refine OC.Bounded.mono (OC.Bounded.bind (advanceOC_bounded P elog sel D prepared stage beta gamma alpha s cur)
      fun x => ?_) (show jStPB (atLog P (elog s)) s + 0 + loopB P elog i (s + 1) ≤ loopB P elog (i + 1) s by
        simp only [loopB]; omega)
    cases x with
    | ok pn => exact slotCurOC_bounded i (s + 1) pn.2
    | error e => trivial

variable (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

include h47 in
/-- **The cursor advances exactly `loopSq`** from the start cursor's counter. -/
theorem discX_slotCurOC : ∀ (i s : ℕ) (cur : SlotCursor),
    DiscX k G cur.tr.counter.toNat (loopSq P elog i s) (oC fun c : SlotCursor => c.tr.counter.toNat)
      (slotCurOC P elog sel D prepared stage beta gamma alpha i s cur)
  | 0, s, cur => by
    rw [slotCurOC]
    exact discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | i + 1, s, cur => by
    rw [slotCurOC]
    refine discX_d_eq (show slotSq (atLog P (elog s)) s + loopSq P elog i (s + 1) = loopSq P elog (i + 1) s by
      simp only [loopSq]) (discX_bind (discX_advanceOC G k h47 P elog sel D prepared stage beta gamma alpha s cur)
        fun m' hm' => ?_)
    revert hm'
    generalize (advanceOC (L := L) P elog sel D prepared stage beta gamma alpha s cur).run G = x
    cases x with
    | error e => intro hm'; cases hm'
    | ok pn => intro _; exact ⟨_, rfl, discX_slotCurOC i (s + 1) pn.2⟩

end Cursor

/-! ## 2. The prover's slot keeps the transcript key -/

section Key

variable (H : HIn → Dig)

theorem scProve_keyC : ∀ (n : ℕ) (p : WProver n) (t : Tr), (scProve H n p t).2.key = t.key
  | 0, _, _ => rfl
  | n + 1, p, t => by
    simp only [scProve]
    exact scProve_keyC n _ _

theorem slotT4_key (P : BlockParams) (s : ℕ) (t : Tr) (sc : Fp2) : (slotT4 H P s t sc).key = t.key :=
  challengeFp2Vec_key H _ t

theorem slotProve_keyC (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (x : SlotProof × SlotRec × Acc × Tr) (h : slotProve H P D s hist acc t = .ok x) : x.2.2.2.key = t.key := by
  rw [slotProve_eq] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rw [slotFin_tr _ _ _ _ _ _ _ _ _ _ _ x h]
      exact (scProve_keyC H _ _ _).trans (slotT4_key H P s t _)

theorem jStSlotProve_key (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (y : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok y) : y.2.2.2.2.key = t.key := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i x hx
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact slotProve_keyC H P D s hist acc t _ hx

theorem proveOwnedSlot_key (P : BlockParams) (D : Fp2 → SlotData P) (plane : List Fp) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (o : OwnedSlot.OwnedRun)
    (h : OwnedSlot.proveOwnedSlot H P D plane stage lane s hist acc tr pairs census = .ok o) :
    o.slot.2.2.2.2.key = tr.key := by
  obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H P D plane stage lane s hist acc tr pairs census o h
  exact jStSlotProve_key H P _ _ s hist acc tr _ hj

variable (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

theorem advance_key (s : ℕ) (cur : SlotCursor) (pn : SlotProof × SlotCursor)
    (h : advance H P elog sel D prepared stage beta gamma alpha s cur = .ok pn) : pn.2.tr.key = cur.tr.key := by
  unfold advance at h
  dsimp only at h
  split at h
  · cases hj : jStSlotProve H (atLog P (elog s)) (D s Fp2.zero) none s (histOf beta gamma alpha cur.recs) cur.acc
      cur.tr with
    | error e => rw [hj] at h; cases h
    | ok r =>
      rw [hj] at h
      cases h
      exact jStSlotProve_key H _ _ _ s _ cur.acc cur.tr r hj
  · rename_i lane _
    cases hj : OwnedSlot.proveFromPrepared H (atLog P (elog s)) (D s) prepared stage lane s
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr cur.pairs cur.census with
    | error e => rw [hj] at h; cases h
    | ok o =>
      rw [hj] at h
      cases h
      exact proveOwnedSlot_key H _ _ _ stage lane s _ cur.acc cur.tr cur.pairs cur.census o hj

/-- **The cursor's transcript carries the start's key.** -/
theorem proveSlotCursor_key : ∀ (i s : ℕ) (cur cur' : SlotCursor),
    proveSlotCursor H P elog sel D prepared stage beta gamma alpha i s cur = some cur' → cur'.tr.key = cur.tr.key
  | 0, s, cur, cur', h => by
    cases h
    rfl
  | i + 1, s, cur, cur', h => by
    simp only [proveSlotCursor] at h
    split at h
    · rename_i pn' hpn
      exact (proveSlotCursor_key i (s + 1) _ cur' h).trans
        (advance_key H P elog sel D prepared stage beta gamma alpha s cur (_, _) hpn)
    · cases h

end Key

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a step count; premise: it is `0`; conclusion: the budget of zero cursor steps is `0` at
every stage (no query) and one step's exact advance is the slot's draws, its challenge and its rounds; failure control:
a one-draw slot's single step advances at least `1` (not free). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := (∀ (P : BlockParams) (elog : ℕ → ℕ) (s : ℕ), loopB P elog n s = 0 ∧ loopSq P elog n s = 0)
    ∧ ∀ (P : BlockParams) (elog : ℕ → ℕ) (s : ℕ), ¬ loopSq P elog (n + 1) s = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun P elog s => by simp [loopSq, slotSq]⟩

end ZK60.Lib.SegmentRun.JHonest.SiteCurJ
