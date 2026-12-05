/-
D102 step 7, lane J7 OPENING (profile J, `w16b6j-dev-v1`), piece O1 (OUT-C, work-order step 7): **the opening kinds
of a TWO-OPENING part** (J's OUT-C opens `A` and `H` and closes no commitment: `seg.closes = []`, `seg.bRoot = none`).

W16R2's opening kinds `rtKA` / `rtKB` (RunTrKinds.lean) take, in every part, the THREE openings `rtOps pf D i` (`A`,
`H`, the closing one `X`), and their alive-at-end facts need all three accepted. A profile's part always has an `X`
window (`RtProf.Valid` asks every squeeze run positive, and `pcsStps` is never empty), so J's OUT-C is read here as a
part whose `X` window holds an opening nobody checks: the kinds below take only the FIRST TWO openings of every part,
`jsoOps2 pf D i := (rtOps pf D i).take 2` (`A`, `H`), and nothing is asked of `X`.

* `jsoOps2`, `jsoOps2_sub`, **`jsoOps2_win`**: the two openings, members of `rtOps`, windows in the part and in order;
* `jsoKA2`, `jsoKB2`: the two-opening first-half and second-half kinds (W16R2's `rtKA` / `rtKB` on `jsoOps2`);
* **`jso_opA2_u126`**, **`jso_opB2_u126`**: their doomed-and-alive events within `(q + 1)·(2^16 + 2^17)/2^126` and
  `(q + 1)·(1 + 2^17)/2^126` (the same forms as the three-opening kinds: `PowForm 1 110`, `PowForm 1 126`);
* **`jso_KB2_al`**, **`jso_hal_opB2`**: `jsoKB2` alive at the end when `A`'s and `H`'s second halves are (`rh_KB_al`'s
  twin), at W16R2's verifier-reader data `rkData` from `A`'s and `H`'s `RhOpW` alone (`rh_hal_opB`'s twin, no `X`);
* **`jso_KA2_al`**, **`jso_hal_opA2`**: `jsoKA2` alive when `jsoKB2` has no doomed entrant (`rh_KA_al` /
  `rh_hal_opA`'s twins, L20's `opening_split`);
* **`jso_ndA2`**: no doomed `jsoKA2` entrant gives none at part `i`'s `A` and `H` (`wr_ndA`'s twin).

No new premise: every hypothesis is W16R2's own for the three-opening kinds, restricted to `A` and `H`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): both bounds evaluate below `1` at `q = 2^64`, and the doomed-entrant
conjunct is inhabited (`Kinds.jso_entD_fix`: the one-round false-state sub-protocol `jsoSubF` on the empty chain).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
import ZK60Formal.RunHalOpA
import ZK60Formal.RunHalOpB
import ZK60Formal.RunWireSem
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The two openings of a part -/

/-- **Part `i`'s first two openings** (`A`, `H`) with their windows. -/
def jsoOps2 {F : Type} {Lq : ℕ} (pf : RtProf) (D : RtKData F Lq) (i : ℕ) : List (RtOpen F Lq × ℕ × ℕ) :=
  (rtOps pf D i).take 2

theorem jsoOps2_sub {F : Type} {Lq : ℕ} (pf : RtProf) (D : RtKData F Lq) (i : ℕ) :
    ∀ x ∈ jsoOps2 pf D i, x ∈ rtOps pf D i :=
  fun _ hx => List.mem_of_mem_take hx

/-- The two openings' windows lie in the part, in order. -/
theorem jsoOps2_win {F : Type} {Lq : ℕ} (pf : RtProf) (D : RtKData F Lq) (i : ℕ) (hi : i < pf.parts.length) :
    (∀ x ∈ jsoOps2 pf D i, pf.off i ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ pf.off (i + 1))
      ∧ (jsoOps2 pf D i).Pairwise (fun x y => x.2.1 ≤ y.2.1)
      ∧ (jsoOps2 pf D i).Pairwise (fun x y => x.2.2 ≤ y.2.2) := by
  obtain ⟨h1, h2, h3⟩ := rtOps_win pf D i hi
  exact ⟨fun x hx => h1 x (jsoOps2_sub pf D i x hx), h2.sublist (List.take_sublist _ _),
    h3.sublist (List.take_sublist _ _)⟩

/-- The two openings are `A`'s and `H`'s entries of `rtOps`. -/
theorem jsoOps2_eq {F : Type} {Lq : ℕ} (pf : RtProf) (D : RtKData F Lq) (i : ℕ) :
    jsoOps2 pf D i = [(D.opA i, pf.off i + (pf.part i).oA, pf.off i + (pf.part i).oBA),
      (D.opH i, pf.off i + (pf.part i).oH, pf.off i + (pf.part i).oBH)] := rfl

/-! ## 2. The two kinds and their bounds -/

section Two

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (D : RtKData K Lq) (hD : D.Valid (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)

/-- **The two openings' first halves' kind**: in each part, `opA` of `A` and `H`. -/
noncomputable def jsoKA2 : KindRun (rtTr key domain Lq pf rd) :=
  rtKind2 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofOpA U hbij _ (rtW pf.sqs) _ _ (jsoOps2 pf D i) hD.hK
        (fun x hx => by
          have hw := (jsoOps2_win pf D i hi).1 x hx
          have hV := hD.opV i hi
          rw [jsoOps2_eq] at hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hV.1, hw⟩
          · exact ⟨hV.2.1, hw⟩)
        (jsoOps2_win pf D i hi).2.1
    else RtKPart.nil Lq _ (rtW pf.sqs) _ _ _ _)

/-- **The two openings' second halves' kind**: in each part, `opB` of `A` and `H`, under the run's wide parse. -/
noncomputable def jsoKB2 : KindRun (rtTr key domain Lq pf rd) :=
  rtKind2 key domain hs Lq hL pf rd hL64 hv _ _ (fun i =>
    if hi : i < pf.parts.length then
      RtKPart.ofOpB U hbij _ (rtW pf.sqs) _ _ (jsoOps2 pf D i)
        (fun x hx => by
          have hw := (jsoOps2_win pf D i hi).1 x hx
          have hV := hD.opV i hi
          rw [jsoOps2_eq] at hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hV.1, hw⟩
          · exact ⟨hV.2.1, hw⟩)
        (jsoOps2_win pf D i hi).2.2
    else RtKPart.nil Lq _ (rtW pf.sqs) _ _ _ _)

/-- **The two openings' second halves**: some part's `opB` entered doomed and all are alive at the end, within
`(q + 1)·(1 + 2^17)/2^126`. -/
theorem jso_opB2_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ u126 q (1 * 2 ^ (126 - 126) + 2 ^ 17) :=
  jso_dmal_u126 (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 126 le_rfl le_rfl ⟨le_rfl, le_rfl⟩ le_rfl
    q hq A hA

/-- **The two openings' first halves**: some part's `opA` entered doomed and all are alive at the end, within
`(q + 1)·(2^16 + 2^17)/2^126`. -/
theorem jso_opA2_u126 (q : ℕ) (hq : q + 1 ≤ 2 ^ 102) (A : OC (QB Lq) Dig α) (hA : A.Bounded q) :
    prH (fun G : QB Lq → Dig =>
        (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G))
        ∧ (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al pf.parts.length (A.runLog G).2
          (rtTr key domain Lq pf rd G (A.run G)))
      ≤ u126 q (1 * 2 ^ (126 - 110) + 2 ^ 17) :=
  jso_dmal_u126 (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD) 1 110 (by norm_num) le_rfl ⟨le_rfl, le_rfl⟩
    le_rfl q hq A hA

/-! ## 3. Alive at the end -/

/-- **`jsoKB2` is alive** when, in every part, `A`'s and `H`'s second halves are alive at their windows. -/
theorem jso_KB2_al (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length → ∀ x ∈ jsoOps2 pf D i,
      subSt (rtW pf.sqs) (x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg) τ) :
    (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · have hc' : ((jsoOps2 pf D i).map (fun x => x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg))[k]? = some c := by
      simpa only [jsoKB2, rtKind2, hi, dite_true, RtKPart.ofOpB, RtKPart.ofMap] using hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc')
    exact h i hi x hx
  · simp [jsoKB2, rtKind2, hi, RtKPart.nil] at hc

/-- **`jsoKA2` is alive** when every opening's windows are step ends inside the transcript and `jsoKB2` has no doomed
entrant among the first `n ≥` (number of parts) parts (L20's `opening_split`, opening by opening). -/
theorem jso_KA2_al (n : ℕ) (hn : pf.parts.length ≤ n) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hw : ∀ i, i < pf.parts.length → ∀ x ∈ rtOps pf D i, tRem (rtW pf.sqs) (τ.take x.2.1) = some 0
      ∧ x.2.2 ≤ τ.length ∧ tRem (rtW pf.sqs) (τ.take x.2.2) = some 0)
    (hB : ¬ (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) :
    (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg τ := by
  intro i _ k c hc
  by_cases hi : i < pf.parts.length
  · have hc' : ((jsoOps2 pf D i).map (fun x => x.1.opA U hbij x.2.1 lg))[k]? = some c := by
      simpa only [jsoKA2, rtKind2, hi, dite_true, RtKPart.ofOpA, RtKPart.ofMap] using hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hc')
    obtain ⟨hA1, hB0, hB1⟩ := hw i hi x (jsoOps2_sub pf D i x hx)
    have hab : x.2.1 ≤ x.2.2 := ((jsoOps2_win pf D i hi).1 x hx).2.1
    rcases opening_split (rtW pf.sqs) x.2.1 x.2.2 hab (encGL (K := K) x.1.lc x.1.h x.1.Q) x.1.e x.1.cl (x.1.Ux lg)
        (vRd U (2 ^ x.1.lc + x.1.Q) x.1.vpos) dg0 (x.1.nC + x.1.rows)
        (lrCode gP (Equiv.ofBijective _ hbij) (finSumFinEquiv.symm : Fin (x.1.nC + x.1.rows) ≃ Fin x.1.nC ⊕ Fin x.1.rows))
        x.1.mI (idxCode x.1.h x.1.hQm) Block.labPcsProx (proxDec U (2 ^ x.1.lc + x.1.Q))
        (((2 ^ x.1.h : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞))
          ^ (2 * (x.1.nC + x.1.rows)))
        ((((Fintype.card (Fin (2 ^ x.1.h)) - (x.1.e + 1) : ℕ) : ℝ≥0∞) / Fintype.card (Fin (2 ^ x.1.h))) ^ x.1.Q * 1)
        τ hA1 hB0 with hal | hdoom
    · exact hal
    · exfalso
      apply hB
      refine ⟨i, lt_of_lt_of_le hi hn, x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg, ?_, hB0, hB1, hdoom⟩
      have hm : x.1.opB U hbij (rtW pf.sqs) x.2.1 x.2.2 lg
          ∈ (jsoOps2 pf D i).map (fun y => y.1.opB U hbij (rtW pf.sqs) y.2.1 y.2.2 lg) :=
        List.mem_map.mpr ⟨x, hx, rfl⟩
      simpa only [jsoKB2, rtKind2, hi, dite_true, RtKPart.ofOpB, RtKPart.ofMap] using hm
  · simp [jsoKA2, rtKind2, hi, RtKPart.nil] at hc

/-- **`hal_opA` for the two-opening kinds**: on the run's transcript of any output of the profile's shape, if
`jsoKB2` has no doomed entrant, `jsoKA2` is alive at the end. -/
theorem jso_hal_opA2 (n : ℕ) (hn : pf.parts.length ≤ n) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (o : α)
    (h : RtGood Lq pf (rd o))
    (hB : ¬ (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg (rtTr key domain Lq pf rd G o)) :
    (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Al n lg (rtTr key domain Lq pf rd G o) :=
  jso_KA2_al key domain hs Lq hL pf rd hL64 hv U hbij D hD n hn lg _
    (fun i hi => rh_win key domain Lq pf rd hv G o h D i hi) hB

/-- **No doomed `opA` entrant of `jsoKA2` ⇒ none at part `i`'s `A` and `H`.** -/
theorem jso_ndA2 (n : ℕ) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hA : ¬ (jsoKA2 key domain hs Lq hL pf rd hL64 hv U hbij D hD).Dm n lg τ) (i : ℕ) (hi : i < pf.parts.length)
    (hn : pf.parts.length ≤ n) :
    ∀ x ∈ jsoOps2 pf D i, ¬ EntD (rtW pf.sqs) (x.1.opA U hbij x.2.1 lg) τ := by
  intro x hx he
  apply hA
  refine ⟨i, by omega, x.1.opA U hbij x.2.1 lg, ?_, he⟩
  simp only [jsoKA2, rtKind2, dite_eq_left hi, RtKPart.ofOpA, RtKPart.ofMap]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

end Two

section Hal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
  (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (Lq : ℕ)
  (hL : (startMsg domain).length ≤ Lq) {α : Type} (pf : RtProf) (rd : α → List Op × List RtData)
  (hL64 : Lq < 2 ^ 64) (hv : pf.Valid) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ Lq)

include hU in
/-- **`hal_opB` for the two-opening kinds at W16R2's verifier-reader data** (`rh_hal_opB` without the closing
opening): if in every part `A` and `H` meet `RhOpW` at their windows on the run's transcript, every `opB` of
`jsoKB2` is alive at the end. -/
theorem jso_hal_opB2 (ps : ℕ → RkPart K Lq) (acc : ℕ → List (TItem × Dig) → Block.Acc) (lsc : ℕ → Block.ZClaim)
    (eL : ℕ)
    (hD : (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL).Valid
      (Exec.Block.absOfC (chainEncB key domain hs Lq hL)) pf)
    (n : ℕ) (lg : List (QB Lq × Dig)) (G : QB Lq → Dig) (τ : List (TItem × Dig))
    (h : ∀ i, i < pf.parts.length →
      Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gA (ps i).nA (fun hdr => (acc i hdr).claims.a)
          (pf.off i + (pf.part i).oA) (pf.off i + (pf.part i).oBA)
          (pf.off i + (pf.part i).oA + ((ps i).nA + (ps i).gA.rows)) lg G τ)
        ∧ Nonempty (RhOpW U tag Lq h64 key domain hs hL (rtW pf.sqs) (ps i).gH (ps i).nH
          (fun hdr => (acc i hdr).claims.h ++ [lsc i])
          (pf.off i + (pf.part i).oH) (pf.off i + (pf.part i).oBH)
          (pf.off i + (pf.part i).oH + ((ps i).nH + (ps i).gH.rows)) lg G τ)) :
    (jsoKB2 key domain hs Lq hL pf rd hL64 hv U hbij (rkData U tag Lq h64 key domain hs hL pf ps acc lsc eL) hD).Al
      n lg τ := by
  refine jso_KB2_al key domain hs Lq hL pf rd hL64 hv U hbij _ hD n lg τ (fun i hi x hx => ?_)
  obtain ⟨⟨wA⟩, ⟨wH⟩⟩ := h i hi
  rw [jsoOps2_eq] at hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wA
  · exact rh_opB_of U hU hbij tag Lq h64 key domain hs hL _ _ _ _ _ _ _ lg G τ wH

end Hal

/-! ## 4. Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): both two-opening bounds evaluate below `1` at `q = 2^64`, and the
doomed-entrant conjunct is inhabited (`Kinds.jso_entD_fix`: `jsoSubF`, the one-round false-state sub-protocol at window
`0`, entered doomed on the empty chain for every parse). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := u126 (2 ^ 64) (1 * 2 ^ (126 - 126) + 2 ^ 17) < 1 ∧ u126 (2 ^ 64) (1 * 2 ^ (126 - 110) + 2 ^ 17) < 1
  honestAccepts _ := ∀ W : UInt64 → ℕ, EntD W jsoSubF []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨jso_u126_lt_one _ (by norm_num), jso_u126_lt_one _ (by norm_num)⟩, jso_entD_fix⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2
