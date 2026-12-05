/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), ruling 2026-12-05T03:16:15Z item 1: **the J chain of the
slots' terminal theorem with `hEval : SlotEvalN`** (finding L31-1: no polynomial meets L16's `SlotEval` at a real
block; `SlotEvalN` asks the identity only at the sumcheck's own `n + e` canonical challenges, at a canonical slot proof
of the shape). Additive twins, each with its original's proof and only the cited lemma replaced; `JBlockFS.lean`,
`ExtractW16Block.lean`, `CountW16Slots.lean` are untouched:
* `blockSlotsR_terminalN` (`blockSlotsR_terminal` for any root header, from `blockSlots_terminalN`'s proof): needs the
  core canonical (`CoreCanon`), its slot count the shape's and every slot of degree at least one;
* `blockWinTR_blockWinRN` (`blockWinTR_blockWinR`): the acceptance in `BlockWinTR` supplies `CoreCanon` and the shape;
* `block_terminal_knowledge_posRN` (`block_terminal_knowledge_posR`), `blockWinTJ_blockWinJN` (`blockWinTJ_blockWinJ`),
  **`jblock_terminal_knowledge_posN`** (`jblock_terminal_knowledge_pos`): the same bounds with `SlotEvalN`.
`SlotEval.toN` shows each twin generalizes its original.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SlotEvalN` holds for every slot polynomial at a shape with no slots
(`ncSlotEvalN_empty`), and the failure fixture `ncOneSlot_pos`: at J's one-slot fixture shape `oneSlotP` the slot
bound is met (`0 < 1`), so that argument does not apply there. The installed `SlotEvalN` instance is the concrete `bi`
step's (`maskedF_slotEvalN`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JBlockFS
import ZK60Formal.JBlockRel
import ZK60Formal.SlotPolyInstEval
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open scoped ENNReal

section Twins

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

theorem blockSlotsR_terminalN (U : K) (hU : U ^ 2 = algebraMap GF K 7) (H : HIn → Dig) (R : ZK60.Lib.RootHdr)
    (P : BlockParams) (core : Core)
    (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr)
    (hacc : blockSlotsR H R P core t = .ok (bga, rs, acc, t')) (hcan : CoreCanon core)
    (hsh : core.slots.length = P.geom.slots.length)
    (hd : ∀ i, i < P.geom.slots.length → 1 ≤ (slotShape P i).2.2)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hcl : ClaimsTrue U cs acc.claims) (hm : MTrue U ms acc.fs)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hfin : ∀ r ∈ rs, r.fin.Canon)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K) (hEval : SlotEvalN U P cs ms f) :
    ∀ k r, rs[k]? = some r →
      r.fin.toK U = f k (seenOf bga rs k) (fun i => ((r.rho ++ r.es).getD i Fp2.zero).toK U) := by
  intro k r hr
  unfold blockSlotsR at hacc
  split at hacc
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hacc
    obtain ⟨hbga, hres⟩ := hacc
    subst hres
    subst hbga
    obtain ⟨-, -, rs', hrs', hlen, hall⟩ := slotsLoop_terminal H P _ _ _ core.slots [] 0 {} _ rs acc t' hloop
    simp only [List.nil_append] at hrs'
    subst hrs'
    obtain ⟨rs2, hrs2, -, hall2⟩ := slotsLoop_ok H P _ _ _ core.slots [] 0 {} _ rs acc t'
      (fun i hi => by
        rw [Nat.zero_add]
        exact hd i (by rw [← hsh]; exact hi)) hloop
    simp only [List.nil_append] at hrs2
    subst hrs2
    have hk : k < core.slots.length := by
      rw [← hlen]
      exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨sp, hsp⟩ : ∃ sp, core.slots[k]? = some sp := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨df, vals, rhoFull, hdf, hc0, hcc, -, hrho, hes, hvals, hev, hclk⟩ := hall k sp r hsp hr
    obtain ⟨-, -, -, hsv⟩ := hall2 k sp r hsp hr
    simp only [Nat.zero_add, List.nil_append] at hdf hrho hes hev hsv
    have hkP : k < P.geom.slots.length := by
      rw [← hsh]
      exact hk
    unfold scVerify at hsv
    split at hsv
    · simp at hsv
    · rename_i hlen'
      obtain ⟨-, hrs3, -⟩ := (scLoop_ok_iff H _ (hd k hkP) sp.rounds 0 r.claimed [] _ r.fin (r.rho ++ r.es)).mp hsv
      rw [List.nil_append] at hrs3
      have hrf : rhoFull = r.rho ++ r.es := by
        rw [hrho, hes, List.take_append_drop]
      have hrl : rhoFull.length = (slotShape P k).1 + (slotShape P k).2.1 := by
        rw [hrf, hrs3, scChal_length]
        exact not_not.mp hlen'
      have hrc : ∀ x ∈ rhoFull, x.Canon := by
        rw [hrf, hrs3]
        exact scChal_canon H _ _
      have htrue : ∀ q ∈ slotClaimList P r.rho r.es sp.terms df.tabs 0, cs q.1 q.2 = q.2.value.toK U :=
        fun q hq => hcl q.1 q.2 (hclk q hq)
      have hmk := hm _ hev
      simp only at hmk
      rw [hEval core _ rs k r sp df vals rhoFull hsp hr hkP hdf hrl hrc (hcan.1 sp (List.mem_of_getElem? hsp)) hrho
        hes hvals htrue, hmk]
      exact fin_identity U hU r.fin (df.poly vals) r.c (hfin r (List.mem_of_getElem? hr)) (hpolyC k _ _ df hdf vals)
        hcc hc0
  · cases hacc

theorem blockWinTR_blockWinRN (R : ZK60.Lib.RootHdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
    (domain : List UInt8) (P : BlockParams) (hdrLen : ℕ)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : SlotEvalN U P cs ms f) (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2)
    (G : QB L → Dig) (out : List Op × Core) (h : BlockWinTR R U key domain P hdrLen f cs ms G out) :
    BlockWinR R U key domain L P hdrLen f G out := by
  obtain ⟨bga, rs, acc, ⟨h1, h2, h3, h4, t', hacc⟩, hcl, hm, hfalse⟩ := h
  refine ⟨h1, h2, h3, h4, bga, rs, acc, t', hacc, ?_, hfalse⟩
  exact blockSlotsR_terminalN U hU _ R P _ _ bga rs acc t' hacc h3 h4.1 hgeom cs ms hcl hm hpolyC
    (blockSlotsR_fin_canon _ R P _ _ bga rs acc t' hacc h3 h4 hgeom) f hEval

theorem block_terminal_knowledge_posRN [Fintype K] [DecidableEq K] (R : ZK60.Lib.RootHdr) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu rt, SlotEvalN U P (csX cu rt) (msX cu rt) (F cu rt)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length) (hRL : ∀ c, ∀ op ∈ R.ops c, op.len ≤ L)
    (q : ℕ) (A : OC (QB L) Dig (List Op × Core)) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinTR R U key domain P hdrLen
        (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLenR R.len P.draws P.geom.slots hdrLen + 1) Dig
        + collBound (q + blockLenR R.len P.draws P.geom.slots hdrLen + 1 + 1) Dig := by
  refine le_trans (MeasureTheory.measure_mono ?_)
    (block_sumchecks_fs_knowledge_posR R U hU hK2 key domain hs hL hL64 hL81 P hdrLen F dmax hdp hgeom hgt hRL q A hA)
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  exact blockWinTR_blockWinRN R U hU key domain P hdrLen _ _ _ hpolyC (hEval _ _) (fun k hk => (hgeom k hk).1) G (A.run G) hG

theorem blockWinTJ_blockWinJN (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (P : BlockParams) (sA sH : SrcShape) (hdrLen : ℕ)
    (f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (cs : Cm → Block.ZClaim → K) (ms : List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : SlotEvalN U P cs ms f) (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2)
    (G : QB L → Dig) (out : JOut) (h : BlockWinTJ U key domain P sA sH hdrLen f cs ms G out) :
    BlockWinJ U key domain L P sA sH hdrLen f G out := by
  rw [blockWinTJ_eqR] at h
  rw [blockWinJ_eqR]
  exact blockWinTR_blockWinRN (jRootHdr sA sH) U hU key domain P hdrLen f cs ms hpolyC hEval hgeom G (out.1.1, out.2) h

theorem jblock_terminal_knowledge_posN [Fintype K] [DecidableEq K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hK2 : Module.finrank GF K = 2) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (hL81 : 81 ≤ L) (P : BlockParams) (sA sH : SrcShape)
    (hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hpolyC : ∀ (k : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define k hist dr = .ok df →
      ∀ vs, (df.poly vs).Canon)
    (hEval : ∀ cu rt, SlotEvalN U P (csX cu rt) (msX cu rt) (F cu rt)) (dmax : ℕ) (hdp : dmax < gP)
    (hgeom : ∀ k, k < P.geom.slots.length → 1 ≤ (slotShape P k).2.2 ∧ (slotShape P k).2.2 ≤ dmax
      ∧ 56 + 16 * ((slotShape P k).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms P k ≤ L)
    (hgt : P.geom.slots.length = P.geom.terms.length)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) :
    prH (fun G : QB L → Dig => BlockWinTJ U key domain P sA sH hdrLen
        (F (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (csX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))
        (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) G (A.run G))
      ≤ (((q * dmax + blockND P.geom.slots) : ℕ) : ℝ≥0∞) / Fintype.card K
          * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1) Dig
        + collBound (q + blockLen P.draws P.geom.slots (hdrLen + 6) + 1 + 1) Dig := by
  let A₀ : OC (QB L) Dig (List Op × Core) := A.bind (fun out => .ret (out.1.1, out.2))
  have hA₀ : A₀.Bounded q :=
    (hA.bind (fun out => (show (OC.ret (out.1.1, out.2) : OC (QB L) Dig (List Op × Core)).Bounded 0
      from trivial))).mono (by simp)
  have hrun : ∀ G, A₀.run G = ((A.run G).1.1, (A.run G).2) := fun G => by
    simp only [A₀, OC.run_bind]
    rfl
  have hlog : ∀ G, (A₀.runLog G).2 = (A.runLog G).2 := fun G => by
    simp only [A₀]
    rw [OC.runLog_bind]
    simp [OC.runLog]
  have hcut : ∀ G, cutsOf key domain hs hL A₀ G = cutsOf key domain hs hL A G := fun G => by
    simp only [cutsOf, hlog G, hrun G]
  have h := block_terminal_knowledge_posRN (jRootHdr sA sH) U hU hK2 key domain hs hL hL64 hL81 P hdrLen F csX msX
    hpolyC hEval dmax hdp hgeom hgt (fun c op hop => jRootOps_len sA sH c L hL81 op (by rw [jRootOps_eq]; exact hop)) q A₀ hA₀
  rw [blockLenR_jRootHdr] at h
  refine le_trans (MeasureTheory.measure_mono ?_) h
  intro G hG
  rw [Set.mem_ofPred_eq] at hG ⊢
  rw [hcut G, hrun G]
  rw [blockWinTJ_eqR] at hG
  exact hG
end Twins

/-! ## Non-vacuity -/

section NonVac

/-- J's one-slot fixture shape with its slot removed. -/
def ncEmptyP : BlockParams := { oneSlotP with geom := { oneSlotP.geom with slots := [] } }

/-- **`SlotEvalN` at a shape with no slots holds for every slot polynomial.** -/
theorem ncSlotEvalN_empty {K : Type} [Field K] [Algebra GF K] (U : K) (cs : Cm → Block.ZClaim → K)
    (ms : List (ℕ × List Fp2) → K)
    (f : (k : ℕ) → Seen → (Fin ((slotShape ncEmptyP k).1 + (slotShape ncEmptyP k).2.1) → K) → K) :
    SlotEvalN U ncEmptyP cs ms f := by
  intro _ _ _ k _ _ _ _ _ _ _ hk
  exact absurd hk (Nat.not_lt_zero k)

/-- **Failure fixture**: at the one-slot shape slot `0` meets the slot bound, so the empty-shape argument does not
apply. -/
theorem ncOneSlot_pos : 0 < oneSlotP.geom.slots.length := by decide

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (K : Type) [Field K] [Algebra GF K] (U : K) (cs : Cm → Block.ZClaim → K)
      (ms : List (ℕ × List Fp2) → K)
      (f : (k : ℕ) → Seen → (Fin ((slotShape ncEmptyP k).1 + (slotShape ncEmptyP k).2.1) → K) → K),
      SlotEvalN U ncEmptyP cs ms f)
    ∧ 0 < oneSlotP.geom.slots.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun K _ _ U cs ms f => ncSlotEvalN_empty U cs ms f, ncOneSlot_pos⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SlotN
