/-
FINDING 9 of the J8 lane record (ruling (a)), the loop part: where a slot's recorded `ρ` coordinates come from.

A collision site needs the squeeze point of the later group's key coordinate, read from the sample alone. These lemmas
tie the final cursor's records to the per-slot sumcheck transcripts:

* `slotProve_rho`: an accepted honest slot's record has `ρ_k = challengeFp2Of (H (squeezeIn tr'))`, where `tr'` is
  the transcript before round `k`'s squeeze (`scChalTrAt` over the slot proof's own round words).
* `jStSlotProve_sp`: J's routed slot keeps the honest slot's proof and record.
* **`advance_rho`**: one step of J's loop appends one record whose `ρ` coordinates are those squeezes (selected or
  unselected slot).
* `proveSlotCursor_split`, `proveSlotCursor_recs`, **`loop_slot_at`**: at every slot `j` of a loop that reached
  `cur1`, the cursor before slot `j`, its step, and `cur1.recs[j]` is the step's record (the earlier records are the
  cursor's).

Non-vacuity: `rhoAt` of a one-record list reads the record; failure control: past the list it reads `[]`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkHostJ
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.CollLoopJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotProve slotSP slotRho slotT4 slotN)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (scChalTrAt scChal_getD_eq_squeeze proveSlotCursor
  scProve_rounds_length squeezeIn)

/-! ## 1. One slot -/

/-- **An accepted honest slot's `ρ` coordinates are its sumcheck squeezes.** -/
theorem slotProve_rho (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc)
    (t : Tr) (sp : SlotProof) (r : SlotRec) (acc' : Acc) (t' : Tr)
    (h : slotProve H P D s hist acc t = .ok (sp, r, acc', t')) :
    ∀ k < (slotShape P s).1, ∃ tr', scChalTrAt H sp.rounds (slotT4 H P s t sp.scalar) k = some tr' ∧
      r.rho.getD k Fp2.zero = challengeFp2Of (H (squeezeIn tr')) := by
  unfold slotProve at h
  split at h
  · cases h
  · rename_i df _
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              intro k hk
              have hlen : (slotSP H P D s hist acc t df).rounds.length =
                  (slotShape P s).1 + (slotShape P s).2.1 :=
                scProve_rounds_length H _ _ _
              obtain ⟨tr', h1, h2⟩ := scChal_getD_eq_squeeze H (slotSP H P D s hist acc t df).rounds
                (slotT4 H P s t (slotSP H P D s hist acc t df).scalar) k (by omega)
              refine ⟨tr', h1, ?_⟩
              show ((slotRho H P D s hist acc t df).take (slotShape P s).1).getD k Fp2.zero = _
              rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD]
              exact h2

/-- **J's routed slot keeps the honest slot's proof and record.** -/
theorem jStSlotProve_sp (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok out) :
    ∃ acc' t', slotProve H P D s hist acc t = .ok (out.1, out.2.1, acc', t') := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨a₁, t₁, hslot⟩

/-! ## 2. One step of the loop -/

section Step

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **One step of the loop appends one record whose `ρ` coordinates are the slot's sumcheck squeezes.** -/
theorem advance_rho (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ r : SlotRec, next.recs = before.recs ++ [r] ∧
      ∀ k < (slotShape (atLog P (elog s)) s).1, ∃ tr',
        scChalTrAt H sp.rounds (slotT4 H (atLog P (elog s)) s before.tr sp.scalar) k = some tr' ∧
        r.rho.getD k Fp2.zero = challengeFp2Of (H (squeezeIn tr')) := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    obtain ⟨acc', t', hslot⟩ := jStSlotProve_sp H _ _ none s _ _ _ r hr
    have hsp : sp = r.1 := congrArg Prod.fst hout
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    refine ⟨r.2.1, by rw [hn]; rfl, ?_⟩
    rw [hsp]
    exact slotProve_rho H _ _ s _ _ _ _ _ acc' t' hslot
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    obtain ⟨acc', t', hslot⟩ := jStSlotProve_sp H _ _ (some lane) s _ _ _ _ hj
    have hsp : sp = z.slot.1 := congrArg Prod.fst hout
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    refine ⟨z.slot.2.1, by rw [hn]; rfl, ?_⟩
    rw [hsp]
    exact slotProve_rho H _ _ s _ _ _ _ _ acc' t' hslot

/-! ## 3. The loop -/

/-- **Splitting the cursor run** at `j`. -/
theorem proveSlotCursor_split :
    ∀ (j m s : ℕ) (cur0 cur : SlotCursor),
      proveSlotCursor H P elog sel D prepared stage beta gamma alpha (j + m) s cur0 = some cur →
      ∃ cj, proveSlotCursor H P elog sel D prepared stage beta gamma alpha j s cur0 = some cj ∧
        proveSlotCursor H P elog sel D prepared stage beta gamma alpha m (s + j) cj = some cur := by
  intro j
  induction j with
  | zero =>
    intro m s cur0 cur h
    exact ⟨cur0, rfl, by simpa using h⟩
  | succ j ih =>
    intro m s cur0 cur h
    rw [show j + 1 + m = (j + m) + 1 by omega] at h
    unfold proveSlotCursor at h
    cases hadv : advance H P elog sel D prepared stage beta gamma alpha s cur0 with
    | error e => rw [hadv] at h; cases h
    | ok p =>
      rw [hadv] at h
      obtain ⟨cj, h1, h2⟩ := ih m (s + 1) p.2 cur h
      refine ⟨cj, ?_, by rw [show s + (j + 1) = s + 1 + j by omega]; exact h2⟩
      unfold proveSlotCursor
      rw [hadv]
      exact h1

/-- **Records only grow**: `i` steps append exactly `i` records. -/
theorem proveSlotCursor_recs :
    ∀ (i s : ℕ) (cur0 cur : SlotCursor),
      proveSlotCursor H P elog sel D prepared stage beta gamma alpha i s cur0 = some cur →
      ∃ l, cur.recs = cur0.recs ++ l ∧ l.length = i := by
  intro i
  induction i with
  | zero =>
    intro s cur0 cur h
    simp only [proveSlotCursor, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl⟩
  | succ i ih =>
    intro s cur0 cur h
    unfold proveSlotCursor at h
    cases hadv : advance H P elog sel D prepared stage beta gamma alpha s cur0 with
    | error e => rw [hadv] at h; cases h
    | ok p =>
      rw [hadv] at h
      obtain ⟨r, hr, -⟩ := BlkHostJ.advance_rec H P elog sel D prepared stage beta gamma alpha s cur0 p.2 p.1 hadv
      obtain ⟨l, hl, hll⟩ := ih (s + 1) p.2 cur h
      refine ⟨r :: l, ?_, by simp [hll]⟩
      rw [hl, hr]
      simp

/-- **Slot `j` of a loop from the empty start**: the cursor before it, its step, and the final records (slot `j`'s
record at index `j`, the earlier records the cursor's). -/
theorem loop_slot_at (m : ℕ) (cur0 cur1 : SlotCursor) (h0 : cur0.recs = [])
    (h : proveSlotCursor H P elog sel D prepared stage beta gamma alpha m 0 cur0 = some cur1) (j : ℕ) (hj : j < m) :
    ∃ cj sp nx r, proveSlotCursor H P elog sel D prepared stage beta gamma alpha j 0 cur0 = some cj ∧
      advance H P elog sel D prepared stage beta gamma alpha j cj = .ok (sp, nx) ∧
      cj.recs.length = j ∧ cur1.recs[j]? = some r ∧ (∀ i < j, cur1.recs[i]? = cj.recs[i]?) ∧
      ∀ k < (slotShape (atLog P (elog j)) j).1, ∃ tr',
        scChalTrAt H sp.rounds (slotT4 H (atLog P (elog j)) j cj.tr sp.scalar) k = some tr' ∧
        r.rho.getD k Fp2.zero = challengeFp2Of (H (squeezeIn tr')) := by
  obtain ⟨cj, h1, h2⟩ := proveSlotCursor_split H P elog sel D prepared stage beta gamma alpha j (m - j) 0 cur0 cur1
    (by rw [show j + (m - j) = m by omega]; exact h)
  obtain ⟨m', hm'⟩ : ∃ m', m - j = m' + 1 := ⟨m - j - 1, by omega⟩
  rw [hm'] at h2
  unfold proveSlotCursor at h2
  cases hadv : advance H P elog sel D prepared stage beta gamma alpha (0 + j) cj with
  | error e => rw [hadv] at h2; cases h2
  | ok p =>
    rw [hadv] at h2
    rw [Nat.zero_add] at hadv
    obtain ⟨r, hr, hrho⟩ := advance_rho H P elog sel D prepared stage beta gamma alpha j cj p.2 p.1 hadv
    obtain ⟨lj, hlj, hljl⟩ := proveSlotCursor_recs H P elog sel D prepared stage beta gamma alpha j 0 cur0 cj h1
    obtain ⟨l, hl, -⟩ := proveSlotCursor_recs H P elog sel D prepared stage beta gamma alpha m' (0 + j + 1) p.2 cur1 h2
    have hcj : cj.recs.length = j := by rw [hlj, h0, List.nil_append, hljl]
    refine ⟨cj, p.1, p.2, r, h1, hadv, hcj, ?_, ?_, hrho⟩
    · rw [hl, hr, List.append_assoc, List.getElem?_append_right (by omega), hcj, Nat.sub_self]
      rfl
    · intro i hi
      rw [hl, hr, List.append_assoc, List.getElem?_append_left (by omega)]

end Step

/-! ## 4. Reading the records -/

/-- Slot `j`'s recorded `ρ` (empty past the list). -/
def rhoAt (recs : List SlotRec) (j : ℕ) : List Fp2 :=
  match recs[j]? with
  | some r => r.rho
  | none => []

theorem rhoAt_of_get (recs : List SlotRec) (j : ℕ) (r : SlotRec) (h : recs[j]? = some r) : rhoAt recs j = r.rho := by
  simp [rhoAt, h]

theorem rhoAt_congr (l l' : List SlotRec) (j : ℕ) (h : l[j]? = l'[j]?) : rhoAt l j = rhoAt l' j := by
  simp [rhoAt, h]

/-! ## Non-vacuity -/

/-- A toy record with `ρ = [1]`. -/
def toyRec : SlotRec := ⟨[], Fp2.zero, Fp2.zero, Fp2.zero, [Fp2.one], [], [], Fp2.zero⟩

/-- Non-vacuity. Fixture: the one-record list; `rhoAt` at `0` reads its `ρ`; failure control: at `1` it reads `[]`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List SlotRec
  premises l := l = [toyRec]
  honestAccepts l := rhoAt l 0 = [Fp2.one] ∧ rhoAt l 1 = [] ∧ rhoAt l 1 ≠ [Fp2.one]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  rw [show rhoAt [toyRec] 1 = [] from rfl]
  simp

end ZK60.Lib.SegmentRun.JHonest.CollLoopJ
