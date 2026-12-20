import ZK60Formal.SlotW16Ir

set_option autoImplicit false

namespace ZK60.Exec
namespace SlotStep

open Slot

/-- On acceptance the sumcheck supplies exactly the scheduled challenge count. -/
theorem scVerify_challenge_count (H : HIn → Dig) (degree count : ℕ)
    (hdeg : 1 ≤ degree) (claim : Fp2) (rounds : List (List Fp2)) (t : Tr)
    (fin : Fp2) (rho : List Fp2) (h : (scVerify H claim degree count rounds t).1 = .ok (fin, rho)) :
    rho.length = count := by
  by_cases hn : rounds.length = count
  · simp only [scVerify, hn, ne_eq, not_true_eq_false, ↓reduceIte] at h
    have hr := (scLoop_ok_iff H degree hdeg rounds 0 claim [] t fin rho).mp h
    simp [hr.2.1, scChal_length H, hn]
  · simp [scVerify, hn] at h

/-- The guarded round width makes both entries of the round-sum check available. -/
theorem scLoop_no_panic (H : HIn → Dig) (degree : ℕ) (hdeg : 1 ≤ degree) :
    ∀ (rounds : List (List Fp2)) (j : ℕ) (claim : Fp2) (rho : List Fp2) (t : Tr) (index : ℕ),
      (scLoop H degree j claim rho rounds t).1 ≠ .error (.panic index)
  | [], _, _, _, _, _ => by simp [scLoop]
  | row :: rounds, j, claim, rho, t, index => by
    by_cases hlen : row.length = degree + 1
    · have hzero := getD_zero_some row (by omega)
      have hone := getD_one_some row (by omega)
      by_cases hsum : (row.getD 0 Fp2.zero).add (row.getD 1 Fp2.zero) = claim
      · simp only [scLoop, hlen, ne_eq, not_true_eq_false, ↓reduceIte, hzero, hone, hsum]
        exact scLoop_no_panic H degree hdeg rounds _ _ _ _ index
      · simp only [scLoop, hlen, ne_eq, not_true_eq_false, ↓reduceIte, hzero, hone, hsum,
          not_false_eq_true, Except.error.injEq, reduceCtorEq]
    · simp [scLoop, hlen]

theorem scVerify_no_panic (H : HIn → Dig) (degree count : ℕ) (hdeg : 1 ≤ degree)
    (claim : Fp2) (rounds : List (List Fp2)) (t : Tr) (index : ℕ) :
    (scVerify H claim degree count rounds t).1 ≠ .error (.panic index) := by
  by_cases hn : rounds.length = count
  · simp only [scVerify, hn, ne_eq, not_true_eq_false, ↓reduceIte]
    exact scLoop_no_panic H degree hdeg rounds 0 claim [] t index
  · simp [scVerify, hn]

/-- These are the bounds for the verifier's Eq slices and public table cube. -/
def tableFits (n : ℕ) : TabV → Prop
  | .eq start point => start + point.length ≤ n
  | .pub values => values.length = 2 ^ n
  | .priv => True

/-- Once the terminal count and table bounds hold, every ordered native table read has a value. -/
theorem valsGo_complete (sel : Fp2) (rho terms : List Fp2) (tabs : List TabV) (index : ℕ)
    (hfit : ∀ tab ∈ tabs, tableFits rho.length tab)
    (hcount : index + privCount tabs ≤ terms.length) :
    ∃ vals, valsGo sel rho terms index tabs = some vals ∧ vals.length = tabs.length := by
  induction tabs generalizing index with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons tab rest ih =>
    have hrest : ∀ tab ∈ rest, tableFits rho.length tab := fun tab h => hfit tab (List.mem_cons_of_mem _ h)
    have hhead := hfit tab List.mem_cons_self
    cases tab with
    | eq start point =>
      have hbound : index + privCount rest ≤ terms.length := by
        simpa [privCount, TabV.isPriv] using hcount
      obtain ⟨tail, htail, hlen⟩ := ih index hrest hbound
      refine ⟨sel.mul (eqPointBody point ((rho.drop start).take point.length)) :: tail, ?_, ?_⟩
      · simp [valsGo, show start + point.length ≤ rho.length from hhead, htail]
      · simp [hlen]
    | pub values =>
      have hbound : index + privCount rest ≤ terms.length := by
        simpa [privCount, TabV.isPriv] using hcount
      obtain ⟨tail, htail, hlen⟩ := ih index hrest hbound
      refine ⟨sel.mul (mleSumExt values (eqTableMsb rho)) :: tail, ?_, ?_⟩
      · simp [valsGo, evalMleExt, show values.length = 2 ^ rho.length from hhead, htail]
      · simp [hlen]
    | priv =>
      have hbound : index + 1 + privCount rest ≤ terms.length := by
        have hc : privCount (.priv :: rest) = privCount rest + 1 := by
          simp [privCount, List.filter_cons, TabV.isPriv]
        rw [hc] at hcount
        omega
      have hindex : index < terms.length := by omega
      obtain ⟨tail, htail, hlen⟩ := ih (index + 1) hrest hbound
      refine ⟨terms[index] :: tail, ?_, ?_⟩
      · simp [valsGo, List.getElem?_eq_getElem hindex, htail]
      · simp [hlen]

/-- The accepted round count gives the full main point before any terminal read. -/
theorem slotTerminalValues (H : HIn → Dig) (d : SlotDefW) (prior : List Fp2) (p : SlotProofW)
    (t : Tr) (fin : Fp2) (challenges : List Fp2) (hdegree : 1 ≤ d.degree)
    (htable : ∀ table ∈ d.tabs, tableFits d.n table) (hcount : p.terms.length = privCount d.tabs)
    (h : (scVerify H (claimedW p.scalar d.hosted prior) d.degree (d.n + d.ext) p.rounds
      (slotT3 H d p t)).1 = .ok (fin, challenges)) :
    ∃ vals, valsGo (selW (challenges.drop d.n)) (challenges.take d.n) p.terms 0 d.tabs = some vals ∧
      vals.length = d.tabs.length := by
  have hrho := scVerify_challenge_count H d.degree (d.n + d.ext) hdegree _ p.rounds _ fin challenges h
  have hmain : (challenges.take d.n).length = d.n := by
    rw [List.length_take]
    omega
  apply valsGo_complete
  · simpa only [hmain] using htable
  · simp [hcount]

theorem slotVerify_no_vals_error (H : HIn → Dig) (d : SlotDefW) (prior : List Fp2)
    (p : SlotProofW) (t : Tr) (hdegree : 1 ≤ d.degree) (htable : ∀ table ∈ d.tabs, tableFits d.n table) :
    (slotVerifyW H d prior p t).1 ≠ .error .vals := by
  by_cases hz : (slotC H d t).1.isZero = true
  · simp [slotVerifyW, hz]
  by_cases hcount : p.terms.length = privCount d.tabs
  · rcases hs : scVerify H (claimedW p.scalar d.hosted prior) d.degree (d.n + d.ext) p.rounds
      (slotT3 H d p t) with ⟨out, t4⟩
    cases out with
    | error e => simp [slotVerifyW, hz, hcount, hs]
    | ok pair =>
      obtain ⟨fin, rho⟩ := pair
      have hr := congrArg Prod.fst hs
      obtain ⟨vals, hv, _⟩ := slotTerminalValues H d prior p t fin rho hdegree htable hcount hr
      by_cases hdeg : degenerate (rho.drop d.n) = true <;> simp [slotVerifyW, hz, hcount, hs, hv, hdeg]
  · simp [slotVerifyW, hz, hcount]

end SlotStep
end ZK60.Exec

#print axioms ZK60.Exec.SlotStep.scVerify_challenge_count
#print axioms ZK60.Exec.SlotStep.scVerify_no_panic
#print axioms ZK60.Exec.SlotStep.valsGo_complete
#print axioms ZK60.Exec.SlotStep.slotTerminalValues
#print axioms ZK60.Exec.SlotStep.slotVerify_no_vals_error
