/-
`OwnedSchedule.LoopArithmetic` from `MaskTrueJ.LoopMaskArith` (item 1 of the J8 lane record, session 11), and the
generic bridge from J's slot polynomial to the legacy `HonestShield.slotPolyK`.

* `slotSum_of_maskArith`: `SlotMaskArith` at a slot gives `SlotSum` of J's installed data (`MaskTrueJ.sdJ`), with
  `F := jF` (round words honest by construction, terminal count `jTerms_length`).
* `edgeArith_of_mask`, `loopArith_of_mask`: `EdgeMaskArith` / `LoopMaskArith` give `EdgeArithmetic` /
  `LoopArithmetic` on `MaskTrueJ.loopD`. So the `LoopArithmetic` and the `mTrue` conjuncts of `CursorJG.HonestCursorJG`
  both reduce to `LoopMaskArith`.
* `loopMaskArith_of_edges`: `LoopMaskArith` from `EdgeMaskArith` at every cursor of every slot in range.
* `stgPrivVals_congr`, `slotPolynomial_none_eq`: at an unselected slot, J's `ConcreteSlots.slotPolynomial` IS the
  legacy `slotPolyK` for any claim reader that agrees with J's on the commitments the slot's private tables name.
* `standalone_maskArith`: a standalone slot's `SlotMaskArith` from the legacy per-slot facts (individual degree and
  vanishing cube sum of `slotPolyK`, an empty hosted list, canonical circuit output) through that bridge.

Non-vacuity: `stgPrivVals_congr` at the empty table list; failure fixture: a one-private-table list read by two
readers that differ at its commitment gives different words.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueStagesJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.LoopArithJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

/-! ## 1. `SlotMaskArith` gives `SlotSum` -/

section Slot

variable (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **`SlotMaskArith` gives `SlotSum`** of J's installed data. -/
theorem slotSum_of_maskArith (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (h : SlotMaskArith P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c) :
    SlotSum P shdP_U (sdJ P assign select plane pair S a bRe bIm uRe uIm salts) s hist acc df c :=
  ⟨jF shdP_U shdP_hbij P assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair s hist df c, h.deg,
    honestW_honest shdP_U shdP_hbij _ _ _, h.claimed,
    jTerms_length shdP_U shdP_hbij P assign select plane _ pair s hist acc df c⟩

end Slot

/-! ## 2. `LoopArithmetic` from `LoopMaskArith` -/

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (assign : Hist → Block.Cm → Block.ZClaim → shdP_K) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **`EdgeArithmetic` from `EdgeMaskArith`** on J's stage data `loopD`. -/
theorem edgeArith_of_mask (s : ℕ) (before : SlotCursor)
    (h : EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts s before) :
    EdgeArithmetic H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage
      beta gamma alpha shdP_U s before := by
  obtain ⟨-, hrest⟩ := h
  unfold EdgeArithmetic
  dsimp only
  split
  · next hsel =>
    rw [hsel] at hrest
    exact fun df hdf => slotSum_of_maskArith _ _ _ _ _ S a bRe bIm uRe uIm salts s _ _ df _ (hrest df hdf)
  · next lane hsel =>
    rw [hsel] at hrest
    intro pair next ht df hdf
    exact slotSum_own shdP_U (atLog P (elog s)) pair
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts s) lane _ s _ _ df _
      (slotSum_of_maskArith _ _ _ _ _ S a bRe bIm uRe uIm salts s _ _ df _ (hrest pair next ht df hdf))

/-- **`LoopArithmetic` from `LoopMaskArith`.** -/
theorem loopArith_of_mask : ∀ n s before,
    LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s before →
    LoopArithmetic H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage
      beta gamma alpha shdP_U n s before
  | 0, _, _, _ => trivial
  | n + 1, s, before, h =>
    And.intro (edgeArith_of_mask H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts s before
      h.1) (fun sp next hadv => loopArith_of_mask n (s + 1) next (h.2 sp next hadv))

/-- **`LoopMaskArith` from the edges**: `EdgeMaskArith` at every cursor of every slot in range. -/
theorem loopMaskArith_of_edges : ∀ n s before,
    (∀ i, s ≤ i → i < s + n → ∀ cur,
      EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts i cur) →
    LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s before
  | 0, _, _, _ => trivial
  | n + 1, s, before, h =>
    And.intro (h s le_rfl (by omega) before) (fun _ next _ => loopMaskArith_of_edges n (s + 1) next
      (fun i h1 h2 cur => h i (by omega) (by omega) cur))

end Loop

/-! ## 3. J's slot polynomial at an unselected slot is the legacy `slotPolyK` -/

section Bridge

/-- **`stgPrivVals` reads its claim reader only at the private tables' commitments.** -/
theorem stgPrivVals_congr (P : BlockParams) (cs₁ cs₂ : Block.Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) :
    ∀ tabs : List Tab, (∀ p, Tab.priv p ∈ tabs → ∀ z, cs₁ p.cm z = cs₂ p.cm z) →
      stgPrivVals shdP_U shdP_hbij P cs₁ rho es tabs = stgPrivVals shdP_U shdP_hbij P cs₂ rho es tabs
  | [], _ => rfl
  | .priv p :: ts, h => by
    simp only [stgPrivVals]
    rw [h p List.mem_cons_self, stgPrivVals_congr P cs₁ cs₂ rho es ts
      (fun q hq z => h q (List.mem_cons_of_mem _ hq) z)]
  | .eq _ _ :: ts, h => by
    simp only [stgPrivVals]
    exact stgPrivVals_congr P cs₁ cs₂ rho es ts (fun q hq z => h q (List.mem_cons_of_mem _ hq) z)
  | .pub _ :: ts, h => by
    simp only [stgPrivVals]
    exact stgPrivVals_congr P cs₁ cs₂ rho es ts (fun q hq z => h q (List.mem_cons_of_mem _ hq) z)

/-- **J's slot polynomial at an unselected slot** is the legacy `slotPolyK` with any reader that agrees on the slot's
private tables. -/
theorem slotPolynomial_none_eq (Pb : BlockParams) (elog : ℕ → ℕ) (s : ℕ)
    (assign₁ cs : Block.Cm → Block.ZClaim → shdP_K) (plane : Lane → List Fp) (pair : Fp2) (df : SlotDef)
    (hag : ∀ p, Tab.priv p ∈ df.tabs → ∀ z, assign₁ p.cm z = cs p.cm z) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) assign₁ none plane pair s df =
      slotPolyK Pb elog cs s df := by
  funext x
  unfold ConcreteSlots.slotPolynomial slotPolyK ConcreteSlots.privateWords ConcreteSlots.patchSelected
  dsimp only
  rw [stgPrivVals_congr _ assign₁ cs _ _ df.tabs hag]
  rfl

variable (Pb : BlockParams) (elog : ℕ → ℕ) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **A standalone unselected slot's `SlotMaskArith`** from the legacy per-slot facts on `slotPolyK`. -/
theorem standalone_maskArith (cs : Block.Cm → Block.ZClaim → shdP_K) (s : ℕ) (hist : Hist) (acc : Acc)
    (df : SlotDef) (c : Fp2)
    (hsel : select s = none) (hk : (atLog Pb (elog s)).kind s = .standalone) (hd1 : 1 ≤ slotD Pb s)
    (hag : ∀ p, Tab.priv p ∈ df.tabs → ∀ z, assign hist p.cm z = cs p.cm z)
    (hleg : IndDegLE (slotD Pb s) (slotPolyK Pb elog cs s df) ∧ cubeSum (slotPolyK Pb elog cs s df) = 0 ∧
      df.hosted = [] ∧ ∀ vals, (df.poly vals).Canon) :
    SlotMaskArith (atLog Pb (elog s)) assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  obtain ⟨hdeg, hz, hh, hcan⟩ := hleg
  have hpe : ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) (assign hist) (select s) plane pair s
      df = slotPolyK Pb elog cs s df := by
    rw [hsel]
    exact slotPolynomial_none_eq Pb elog s (assign hist) cs plane pair df hag
  have hjF : jF shdP_U shdP_hbij (atLog Pb (elog s)) assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair s
      hist df c = fun x => slotPolyK Pb elog cs s df x +
        c.toK shdP_U * jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s x := by
    unfold jF
    rw [hpe]
    rfl
  refine ⟨?_, ?_, hcan, ?_⟩
  · rw [hjF]
    exact IndDegLE.add_smul hdeg (ZK60.Exec.Link.maskPoly_indDeg _ s _ _ hd1) _
  · intro claimed hcl
    rw [hh] at hcl
    simp only [hostedSum, Except.ok.injEq] at hcl
    subst hcl
    refine ⟨?_, ?_⟩
    · exact ofK_canon shdP_U shdP_hbij _
    · show (ofK shdP_U shdP_hbij (match (atLog Pb (elog s)).kind s with
        | .standalone => c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s))
            (mkMTable S a bRe bIm uRe uIm salts) s)
        | .priv => cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) (assign hist)
            (select s) plane pair s df) + c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s))
            (mkMTable S a bRe bIm uRe uIm salts) s)
        | .host => c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s) -
            (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
              cubeSum (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) hk.1)).sum)).toK shdP_U =
        _
      rw [hk]
      dsimp only
      rw [toK_ofK, hjF]
      have e := cubeSum_add_smul (slotPolyK Pb elog cs s df)
        (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s) (c.toK shdP_U)
      rw [hz, zero_add] at e
      exact e.symm
  · intro hk' hm
    rw [hh] at hm
    cases hm

end Bridge

/-! ## Non-vacuity -/

/-- Witness: the empty table list; failure fixture: one private table on `.a`, read by `0` and by `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises tabs := tabs = []
  honestAccepts tabs :=
    stgPrivVals shdP_U shdP_hbij StageSlot.fixtureParams (fun _ _ => 0) [] [] tabs =
      stgPrivVals shdP_U shdP_hbij StageSlot.fixtureParams (fun _ _ => 1) [] [] tabs ∧
    stgPrivVals shdP_U shdP_hbij StageSlot.fixtureParams (fun _ _ => 0) [] []
        [.priv ⟨.a, [], 0, [], 0, 0⟩] ≠
      stgPrivVals shdP_U shdP_hbij StageSlot.fixtureParams (fun _ _ => 1) [] [] [.priv ⟨.a, [], 0, [], 0, 0⟩]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[], rfl, rfl, fun h => ?_⟩
  simp only [stgPrivVals, List.cons.injEq, and_true] at h
  have h2 := congrArg (fun w => w.toK shdP_U) h
  simp only [toK_ofK] at h2
  exact zero_ne_one h2

end ZK60.Lib.SegmentRun.JHonest.LoopArithJ
