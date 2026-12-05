/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (2), fifth piece: **the run equation
of the first rung's statement on `c_T`**: under no collision, the statement read along the parent digest is the true
run chain's statement or nothing, and it IS the true one when the three chains behind the parent lie in the cut.

* **`traceBackF_cut`** (strengthens `FirstCtRd.traceBackF_uniq`): under no collision in a log `Lg`, for a chain whose
  queries are in `Lg`, the trace-back of its last digest in a sub-log `Pc` is nothing, or the chain itself AND every
  query of the chain lies in `Pc` (the entry each step finds names the chain's own query);
* `trRd_uniq`, `trRd_some` (with every query in `Pc`, no collision in `Pc` and enough fuel, the reading IS the chain's,
  `RunFS.traceBackF_chain`);
* **`parRd_uniq`**, **`parRd_some`**: for a plan chain absorbing the anchor's last digest at `iP`, an anchor chain
  absorbing the run chain's last digest at `iA`, the reader `FirstCtRd.parRd` at the plan's last digest returns the run
  chain's reading or nothing (no collision), and returns it when the three chains' queries are in the sub-log;
* `cutL_sub` (the cut is part of the log), **`stM_uniq`**, **`stM_some`**: at J's first rung on `c_T`
  (`FirstCtSub.stM`): the statement behind a parent message naming the plan's last digest is `JFirst.childX` of the run
  chain's reading or `none` (no collision in a log containing the cut), and it is `childX` of the run chain's reading
  when the three chains' queries are in the cut (no collision there).

Named premises (none carrying a conclusion): the answers are the oracle's (`hLg`), no collision (`hnc`), the chains
(`hp`, `ha`, `hr`) with their queries logged (`hqp`, `hqa`, `hqr`), the absorbed digests (`hiP`, `hiA`), the fuel
bound (`hf`) for the `_some` forms. No probability bound.

Witness (`nonVacuity`): at the empty sub-log the trace-back finds nothing (`trF_empty`, the `none` branch is inhabited:
a false start); failure fixture `trF_fuel0`: with fuel `0` the trace-back finds nothing even for a logged chain, so the
fuel bound of the `_some` forms is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtSub

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtRun

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (cutRd)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub

/-! ## 1. The trace-back lands in the sub-log -/

section Trace

variable {ι It Q D : Type} [DecidableEq Q] [DecidableEq D] (C : ChainEncF ι It Q D)

/-- **The trace-back is the chain, with its queries in the sub-log, or nothing** (no collision in `Lg`). -/
theorem traceBackF_cut (H : Q → D) {Lg Pc : List (Q × D)} (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hnc : NoCollL Lg)
    (hsub : ∀ e ∈ Pc, e ∈ Lg) (c : ι) {τ : List (It × D)} {qs : List Q} (hc : (C.toEnc c).Chain H τ qs)
    (hq : ∀ y ∈ qs, y ∈ Lg.map Prod.fst) :
    ∀ f, C.traceBackF Pc f ((C.toEnc c).lastD H τ) = none
      ∨ (C.traceBackF Pc f ((C.toEnc c).lastD H τ) = some (c, τ) ∧ ∀ y ∈ qs, y ∈ Pc.map Prod.fst) := by
  induction hc with
  | nil =>
    intro f
    rcases f with _ | f
    · exact Or.inl rfl
    · rw [ChainEnc.lastD_nil]
      rcases hf : findPre Pc (H (C.toEnc c).start) with _ | y
      · left
        simp [ChainEncF.traceBackF, hf]
      · right
        obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy : e.1 = (C.toEnc c).start :=
          noColl_eq H hLg hnc (hsub e he) (hq _ List.mem_cons_self) he2
        have hs : C.startOf e.1 = some c := by
          rw [hy]
          exact C.startOf_start c
        refine ⟨by simp [ChainEncF.traceBackF, hf, hs], fun y hy' => ?_⟩
        rw [List.mem_singleton] at hy'
        rw [hy', ← hy]
        exact List.mem_map_of_mem he
  | @snoc τ qs it hc ih =>
    intro f
    have hq' : ∀ y ∈ qs, y ∈ Lg.map Prod.fst := fun y hy => hq y (List.mem_append_left _ hy)
    rw [ChainEnc.lastD_snoc]
    rcases f with _ | f
    · exact Or.inl rfl
    · rcases hf : findPre Pc (H ((C.toEnc c).link ((C.toEnc c).lastD H τ) it)) with _ | y
      · left
        simp [ChainEncF.traceBackF, hf]
      · obtain ⟨e, he, rfl, he2⟩ := findPre_some hf
        have hy : e.1 = (C.toEnc c).link ((C.toEnc c).lastD H τ) it :=
          noColl_eq H hLg hnc (hsub e he) (hq _ (List.mem_append_right _ List.mem_cons_self)) he2
        have hld : C.ldec e.1 = some ((C.toEnc c).lastD H τ, it) := by
          rw [hy]
          exact C.ldec_link _ _
        have hs : C.startOf e.1 = none := by
          rcases hso : C.startOf e.1 with _ | c'
          · rfl
          · exfalso
            have h1 := C.start_of_startOf _ c' hso
            have h2 := C.ldec_start c'
            rw [h1, hld] at h2
            cases h2
        rcases ih hq' f with h0 | ⟨h1, hqs⟩
        · left
          simp [ChainEncF.traceBackF, hf, hs, hld, h0]
        · right
          refine ⟨by simp [ChainEncF.traceBackF, hf, hs, hld, h1], fun z hz => ?_⟩
          rcases List.mem_append.mp hz with hz | hz
          · exact hqs z hz
          · rw [List.mem_singleton] at hz
            rw [hz, ← hy]
            exact List.mem_map_of_mem he

end Trace

/-! ## 2. The readers along the parent digest -/

section Rd

variable {L : ℕ} {ι It : Type} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem)

/-- No collision in `Pc` in the form `RunFS.traceBackF_chain` asks. -/
theorem noColl_H (H : QB L → Dig) {Pc : List (QB L × Dig)} (hP : ∀ e ∈ Pc, e.2 = H e.1) (hnc : NoCollL Pc) :
    ∀ a ∈ Pc.map Prod.fst, ∀ b ∈ Pc.map Prod.fst, a ≠ b → H a ≠ H b := by
  intro a ha b hb hab
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
  rw [← hP e he, ← hP e' he']
  exact hnc e he e' he' hab

/-- **The chain's reading or nothing** (no collision in `Lg`). -/
theorem trRd_uniq (H : QB L → Dig) {Lg Pc : List (QB L × Dig)} (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hnc : NoCollL Lg)
    (hsub : ∀ e ∈ Pc, e ∈ Lg) (c : ι) {τ : List (It × Dig)} {qs : List (QB L)} (hc : (C.toEnc c).Chain H τ qs)
    (hq : ∀ y ∈ qs, y ∈ Lg.map Prod.fst) (f : ℕ) :
    trRd C toT Pc f ((C.toEnc c).lastD H τ) = none
      ∨ trRd C toT Pc f ((C.toEnc c).lastD H τ) = some (τ.map (toTE toT)) := by
  unfold trRd
  rcases traceBackF_cut C H hLg hnc hsub c hc hq f with h | ⟨h, -⟩
  · left
    rw [h]
    rfl
  · right
    rw [h]
    rfl

/-- **The chain's reading** when its queries are in `Pc`, no collision there and enough fuel. -/
theorem trRd_some (H : QB L → Dig) {Pc : List (QB L × Dig)} (hP : ∀ e ∈ Pc, e.2 = H e.1) (hnc : NoCollL Pc)
    (c : ι) {τ : List (It × Dig)} {qs : List (QB L)} (hc : (C.toEnc c).Chain H τ qs)
    (hq : ∀ y ∈ qs, y ∈ Pc.map Prod.fst) (f : ℕ) (hf : τ.length + 1 ≤ f) :
    trRd C toT Pc f ((C.toEnc c).lastD H τ) = some (τ.map (toTE toT)) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hf
  unfold trRd
  rw [C.traceBackF_chain H hP (noColl_H H hP hnc) c hc hq x]
  rfl

variable (iP iA : ℕ)

/-- **The run chain's reading or nothing** behind the plan's last digest (no collision in `Lg`). -/
theorem parRd_uniq (H : QB L → Dig) {Lg Pc : List (QB L × Dig)} (hLg : ∀ e ∈ Lg, e.2 = H e.1)
    (hnc : NoCollL Lg) (hsub : ∀ e ∈ Pc, e ∈ Lg) (cp ca cr : ι) {τp τa τr : List (It × Dig)}
    {qsp qsa qsr : List (QB L)} (hp : (C.toEnc cp).Chain H τp qsp) (ha : (C.toEnc ca).Chain H τa qsa)
    (hr : (C.toEnc cr).Chain H τr qsr) (hqp : ∀ y ∈ qsp, y ∈ Lg.map Prod.fst)
    (hqa : ∀ y ∈ qsa, y ∈ Lg.map Prod.fst) (hqr : ∀ y ∈ qsr, y ∈ Lg.map Prod.fst)
    (hiP : absAtR (τp.map (toTE toT)) iP = some ((C.toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE toT)) iA = some ((C.toEnc cr).lastD H τr)) (f : ℕ) :
    parRd C toT iP iA f Pc ((C.toEnc cp).lastD H τp) = none
      ∨ parRd C toT iP iA f Pc ((C.toEnc cp).lastD H τp) = some (τr.map (toTE toT)) := by
  unfold parRd
  rcases trRd_uniq C toT H hLg hnc hsub cp hp hqp f with h | h
  · left
    rw [h]
    rfl
  · rw [h, Option.bind_some, hiP, Option.bind_some]
    rcases trRd_uniq C toT H hLg hnc hsub ca ha hqa f with h2 | h2
    · left
      rw [h2]
      rfl
    · rw [h2, Option.bind_some, hiA, Option.bind_some]
      exact trRd_uniq C toT H hLg hnc hsub cr hr hqr f

/-- **The run chain's reading** behind the plan's last digest when the three chains' queries are in `Pc`, no collision
there and enough fuel. -/
theorem parRd_some (H : QB L → Dig) {Pc : List (QB L × Dig)} (hP : ∀ e ∈ Pc, e.2 = H e.1) (hnc : NoCollL Pc)
    (cp ca cr : ι) {τp τa τr : List (It × Dig)} {qsp qsa qsr : List (QB L)} (hp : (C.toEnc cp).Chain H τp qsp)
    (ha : (C.toEnc ca).Chain H τa qsa) (hr : (C.toEnc cr).Chain H τr qsr) (hqp : ∀ y ∈ qsp, y ∈ Pc.map Prod.fst)
    (hqa : ∀ y ∈ qsa, y ∈ Pc.map Prod.fst) (hqr : ∀ y ∈ qsr, y ∈ Pc.map Prod.fst)
    (hiP : absAtR (τp.map (toTE toT)) iP = some ((C.toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE toT)) iA = some ((C.toEnc cr).lastD H τr)) (f : ℕ)
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f) :
    parRd C toT iP iA f Pc ((C.toEnc cp).lastD H τp) = some (τr.map (toTE toT)) := by
  unfold parRd
  rw [trRd_some C toT H hP hnc cp hp hqp f hfp, Option.bind_some, hiP, Option.bind_some,
    trRd_some C toT H hP hnc ca ha hqa f hfa, Option.bind_some, hiA, Option.bind_some]
  exact trRd_some C toT H hP hnc cr hr hqr f hfr

end Rd

/-! ## 3. At J's first rung on `c_T` -/

section J

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8)

/-- **The cut is part of the log.** -/
theorem cutL_sub (P : List (QB L × Dig)) (m : List UInt8) : ∀ e ∈ cutL A lbl P m, e ∈ P := by
  intro e he
  unfold cutL cutRd at he
  rcases hr : digOf? m with _ | r
  · rw [hr] at he
    simp at he
  · rw [hr] at he
    have h1 : e ∈ proverLog A P := (List.take_subset _ _) he
    unfold proverLog at h1
    rcases hA : A.replay P with _ | p
    · rw [hA] at h1
      exact h1
    · rw [hA] at h1
      exact (List.take_subset _ _) h1

/-- **The statement on `c_T` is the run chain's or nothing** (no collision in a log `Lg` holding the cut): at a parent
message naming the plan's last digest. -/
theorem stM_uniq (H : QB L → Dig) {Lg : List (QB L × Dig)} (hLg : ∀ e ∈ Lg, e.2 = H e.1) (hnc : NoCollL Lg)
    (P : List (QB L × Dig)) (m : List UInt8) (hsub : ∀ e ∈ cutL A lbl P m, e ∈ Lg) (cp ca cr : ι)
    {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr) (hqp : ∀ y ∈ qsp, y ∈ Lg.map Prod.fst)
    (hqa : ∀ y ∈ qsa, y ∈ Lg.map Prod.fst) (hqr : ∀ y ∈ qsr, y ∈ Lg.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp)) :
    FirstCtSub.stM J R Ks off st hinj hst A iP iA f lbl P m = none
      ∨ FirstCtSub.stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX (τr.map (toTE (toTFK R Ks L off))) := by
  have hsub' : ∀ e ∈ cutAt (LaterCut.absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp)
      (proverLog A P), e ∈ Lg := by
    intro e he
    refine hsub e ?_
    unfold cutL cutRd
    rw [hm]
    exact he
  unfold FirstCtSub.stM cutRd
  rw [hm]
  dsimp only
  rcases parRd_uniq (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA H hLg hnc hsub' cp ca cr hp ha hr hqp hqa
    hqr hiP hiA f with h | h
  · left
    rw [h]
    rfl
  · right
    rw [h]
    rfl

/-- **The statement on `c_T` IS the run chain's** when the three chains' queries are in the cut, no collision there
and enough fuel. -/
theorem stM_some (H : QB L → Dig) (P : List (QB L × Dig)) (m : List UInt8)
    (hP : ∀ e ∈ cutL A lbl P m, e.2 = H e.1) (hnc : NoCollL (cutL A lbl P m)) (cp ca cr : ι)
    {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (cutL A lbl P m).map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (cutL A lbl P m).map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (cutL A lbl P m).map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f) :
    FirstCtSub.stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX (τr.map (toTE (toTFK R Ks L off))) := by
  have hcut : cutL A lbl P m
      = cutAt (LaterCut.absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp) (proverLog A P) := by
    unfold cutL cutRd
    rw [hm]
  rw [hcut] at hP hnc hqp hqa hqr
  unfold FirstCtSub.stM cutRd
  rw [hm]
  dsimp only
  rw [parRd_some (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA H hP hnc cp ca cr hp ha hr hqp hqa hqr hiP
    hiA f hfp hfa hfr]
  rfl

end J

/-! ## Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (tf)

/-- **At the empty sub-log the trace-back finds nothing** (a false start). -/
theorem trF_empty (f : ℕ) (d : Fin 64) : tf.traceBackF [] f d = none := by
  rcases f with _ | f
  · rfl
  · simp [ChainEncF.traceBackF, findPre]

/-- **Failure fixture**: with fuel `0` the trace-back finds nothing, whatever the log (the `_some` forms need the fuel
bound). -/
theorem trF_fuel0 (P : List ((Bool ⊕ (Fin 64 × Bool)) × Fin 64)) (d : Fin 64) : tf.traceBackF P 0 d = none := rfl

/-- The component's non-vacuity (gate convention): the trace-back's `none` branch is inhabited at the empty sub-log
(`trF_empty`); failure fixture `trF_fuel0` (fuel `0` finds nothing even on a nonempty log). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 64
  premises d := tf.traceBackF [(.inl false, d)] 0 d = none
  honestAccepts d := tf.traceBackF [] 1 d = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 64), trF_fuel0 _ 0, trF_empty 1 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtRun
