/-
Profile J v2 (D109), the J7 bundle at S, the `hdr1` finding on `Rel` (option (a)): **define schedules restricted to
the slots that have draws**, with the per-outcome facts carried over.

`SBRk.cbRel_coverG`'s `hdr1` asks every schedule slot to have a draw (the window reads a squeeze per slot), and W16R2's
relation layer `0` and helper layer contain slot `20`, which has none. A zero-draw slot needs no window: on an accepting
outcome its zero-check `SchedVan` is the value of its polynomial at the ONLY point of `Fin 0 → K`, so the zero-checks
fact `hΦ` gives its start claim outright. This file:

* **`drawF P D`** (the schedule `D` restricted to slots with `0 < P.draws j`), `drawF_hdr1`, `drawF_mem`, `drawF_van`
  (vanishing restricts), **`drawF_gd`** (on an outcome where `D` vanishes and every slot of `D` has a record, the
  restricted start claims give `D`'s);
* **`gd_of_drawF`**: for layered schedules whose layer `i` vanishes once the layers below hold (`hv`, the form of
  `hvR` / `hvH`), the restricted layers' start claims give the unrestricted ones, layer by layer;
* `rs_some_of_acc`: on an accepting outcome at any later chain with the decoder's shape, every slot has a record.

No premise carries a conclusion; no probability bound; the constant does not move (the window union bound counts
layers, and a restricted layer has no more positions than the unrestricted one).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture draw table (slot `0` with one draw, slot `1` with none)
the restricted list of `[0, 1]` is `[0]`; failure control: the unrestricted list contains the zero-draw slot `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPo
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AlgJ4 (jcLoop_fns)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (AccTJG)

section Filt

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **A schedule restricted to the slots that have draws.** -/
def drawF (P : BlockParams) (D : DefSched K L P) : DefSched K L P :=
  { D with ks := D.ks.filter (fun j => decide (0 < P.draws j)) }

theorem drawF_hdr1 (P : BlockParams) (D : DefSched K L P) : ∀ j ∈ (drawF P D).ks, 0 < P.draws j := by
  intro j hj
  simpa [drawF, List.mem_filter] using (List.mem_filter.mp hj).2

theorem drawF_mem (P : BlockParams) (D : DefSched K L P) {j : ℕ} (hj : j ∈ (drawF P D).ks) : j ∈ D.ks :=
  (List.mem_filter.mp hj).1

/-- Vanishing restricts. -/
theorem drawF_van (U : K) (P : BlockParams) (D : DefSched K L P) (cu : Cuts3 L) (rt : RootsO)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (h : SchedVan U P D cu rt bga rs) :
    SchedVan U P (drawF P D) cu rt bga rs :=
  fun k hk r hr => h k (drawF_mem P D hk) r hr

/-- **The restricted start claims give the unrestricted ones** where `D` vanishes and every slot has a record: a
zero-draw slot's polynomial has one point only, so its vanishing is the zero-check's hypothesis. -/
theorem drawF_gd (U : K) (P : BlockParams) (D : DefSched K L P) (cu : Cuts3 L) (rt : RootsO)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hΦ : ∀ j h, j ∈ D.ks → (∀ x, D.Φ cu rt j h x = 0) → D.Gd cu rt j h)
    (hrs : ∀ j ∈ D.ks, ∃ r, rs[j]? = some r)
    (hv : SchedVan U P D cu rt bga rs) (hg : SchedGd (drawF P D) cu rt bga rs) :
    SchedGd D cu rt bga rs := by
  intro j hj
  by_cases hd : 0 < P.draws j
  · exact hg j (List.mem_filter.mpr ⟨hj, by simpa using hd⟩)
  · have h0 : P.draws j = 0 := Nat.eq_zero_of_not_pos hd
    obtain ⟨r, hr⟩ := hrs j hj
    refine hΦ j _ hj (fun x => ?_)
    have hx : x = fun i => (r.draws.getD i.val Fp2.zero).toK U := by
      funext i
      exact absurd i.2 (by omega)
    rw [hx]
    exact hv j hj r hr

/-- **Layer by layer**: when layer `i` vanishes once the layers below hold (`hv`), the restricted layers' start
claims give the unrestricted ones. -/
theorem gd_of_drawF (U : K) (P : BlockParams) (n : ℕ) (D : ℕ → DefSched K L P) (cu : Cuts3 L) (rt : RootsO)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (hv : ∀ i, i < n → (∀ j, j < i → SchedGd (D j) cu rt bga rs) → SchedVan U P (D i) cu rt bga rs)
    (hΦ : ∀ i, i < n → ∀ j h, j ∈ (D i).ks → (∀ x, (D i).Φ cu rt j h x = 0) → (D i).Gd cu rt j h)
    (hrs : ∀ i, i < n → ∀ j ∈ (D i).ks, ∃ r, rs[j]? = some r) :
    ∀ m, m ≤ n → (∀ j, j < m → SchedGd (drawF P (D j)) cu rt bga rs) → ∀ j, j < m → SchedGd (D j) cu rt bga rs := by
  intro m
  induction m with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro hm hg j hj
    have hlow : ∀ j, j < m → SchedGd (D j) cu rt bga rs :=
      ih (by omega) (fun j hj' => hg j (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · exact hlow j hj'
    · exact drawF_gd U P (D j) cu rt bga rs (hΦ j (by omega)) (hrs j (by omega)) (hv j (by omega) hlow)
        (hg j (by omega))

end Filt

section Acc

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ} (LC : (HIn → Dig) → LaterCh)

/-- **On an accepting outcome at `LC` with the decoder's shape every slot has a record.** -/
theorem rs_some_of_acc {SrcC FP : Type} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (J : JParams SrcC FP)
    (kb hdrLen : ℕ)
    (F : Cuts3 L → RootsO → (j : ℕ) → Seen → (Fin ((slotShape J.P j).1 + (slotShape J.P j).2.1) → K) → K)
    (csX : Cuts3 L → RootsO → Cm → Block.ZClaim → K) (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (A : OC (QB L) Dig JOut) (G : QB L → Dig) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hT : AccTJG U LC key domain hs hL J kb hdrLen F csX msX A G bga rs acc)
    (hsh : CoreShape J.P.geom (A.run G).2) :
    ∀ j, j < J.P.geom.slots.length → ∃ r, rs[j]? = some r := by
  obtain ⟨⟨-, -, t4, -, -, -, hW, -, -, -, -⟩, -, -⟩ := hT
  obtain ⟨hlen, -⟩ := jcLoop_fns (liftH G) J.P _ _ _ _ _ rs acc t4 hW
  intro j hj
  have hj' : j < rs.length := by
    rw [hlen, hsh.1]
    exact hj
  exact ⟨rs[j], List.getElem?_eq_getElem hj'⟩

end Acc

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at a draw table with one draw at slot `0` and none at slot `1` (the fixture), the
restriction keeps `0` and drops `1`; failure control: the unrestricted list keeps the zero-draw slot. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → ℕ
  premises d := d 0 = 1 ∧ d 1 = 0
  honestAccepts d := [0, 1].filter (fun j => decide (0 < d j)) = [0] ∧ ¬ (∀ j ∈ [0, 1], 0 < d j)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun j => if j = 0 then 1 else 0, ⟨rfl, rfl⟩, by decide, by decide⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz
