/-
The slot clauses of `HonestDetOkB.HonestSampleDetOkB` that are public or hold by construction (item 3 of the J8 lane
record, cursor part), and the reduction of `OwnedSchedule.LoopArithmetic` at J's installed slot data to the slot
circuits' arithmetic.

1. **Degree bounds (public, closed evaluation)**: `inc_slotD_bounds` (IN-C, slots `0..3`, any draws and endpoint logs),
   `outc_slotD_bounds` (OUT-C, slots `0..7`), `blk_slotD_bounds` (every block, slots `0..22`, from `ShieldU1Run`):
   `1 ≤ slotD < gP`, the first conjunct of `hInDet` / `hBlkDet` / `hOutDet`.
2. **`SlotSum` at J's data (`ConcreteSlots.slotData`)**: the round words are honest by construction
   (`polySlotData`); the terminal count holds by construction (`jTerms_length`: `patchSelected` only overwrites a word);
   the claimed sum of a private slot IS the cube sum of its masked polynomial (`slotSum_priv`: no premise but the
   degree bound and an empty hosted list); a standalone slot needs its polynomial's cube sum to vanish
   (`slotSum_standalone`). `slotSum_own`: the selected slot's `OwnedSlot.ownSlotData` keeps `SlotSum`.
3. **`edgeArith_of`**: `EdgeArithmetic` at a cursor from `SlotSum` of the stage data at every pair, so
   `LoopArithmetic` reduces to the per-slot facts of 2 at the reachable cursors.

What remains of `LoopArithmetic` after this file (named, not assumed here): per slot, the individual-degree bound of
the slot's masked polynomial, the vanishing cube sum of each standalone slot, the hosted identity of each host slot,
and an empty hosted list on every non-host definition: the circuits' arithmetic on the witness.

Non-vacuity: the bounds are closed facts (witness: IN-C slot `0`); failure fixture: past the schedule the degree is `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SlotArithJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.ProtocolClassify
open ZK60.HonestClassify (SlotData SlotSum slotN slotD slotC polySlotData slotSum_of_poly ofK ofK_canon toK_ofK)
open ZK60.Sound (cubeSum IndDegLE cubeSum_add_smul)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV outInstanceV)

/-! ## 1. Degree bounds -/

theorem five_lt_gP : 5 < gP := by norm_num [gP]

private theorem incSlots_facts : ∀ i < 4,
    1 ≤ (([(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] : List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)).2.2 ∧
      (([(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)] : List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)).2.2 ≤ 5 := by
  decide

private theorem outcSlots_facts : ∀ i < 8,
    1 ≤ (([(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] :
      List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)).2.2 ∧
      (([(12, 1, 2), (12, 1, 4), (1, 1, 3), (12, 1, 2), (12, 1, 4), (12, 1, 5), (12, 1, 3), (12, 1, 2)] :
        List (ℕ × ℕ × ℕ)).getD i (0, 0, 0)).2.2 ≤ 5 := by
  decide

/-- **IN-C degree bounds** at every draw context and endpoint log. -/
theorem inc_slotD_bounds (P : NativeWiring.ShieldInstance) (cx : IncCtx) (e : ℕ → ℕ) :
    ∀ i < 4, 1 ≤ slotD (StageV.atLog ((inInstanceV P).bp cx) (e i)) i ∧
      slotD (StageV.atLog ((inInstanceV P).bp cx) (e i)) i < gP := by
  intro i hi
  obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  change 1 ≤ ((incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.getD i
      (0, 0, 0)).2.2 ∧
    ((incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.getD i (0, 0, 0)).2.2 < gP
  rw [hsl]
  obtain ⟨h1, h5⟩ := incSlots_facts i hi
  exact ⟨h1, lt_of_le_of_lt h5 five_lt_gP⟩

/-- **OUT-C degree bounds.** -/
theorem outc_slotD_bounds (P : NativeWiring.ShieldInstance) :
    ∀ i < 8, 1 ≤ slotD (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) i ∧
      slotD (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) i < gP := by
  intro i hi
  obtain ⟨_, _, _, hsl⟩ := shdP_outcLay_nums P.statement P.weightsDigest
  change 1 ≤ ((outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).geomSlots.getD i
      (0, 0, 0)).2.2 ∧
    ((outcLay (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) 14).geomSlots.getD i
      (0, 0, 0)).2.2 < gP
  rw [rc_outcLay_verdict, hsl]
  obtain ⟨h1, h5⟩ := outcSlots_facts i hi
  exact ⟨h1, lt_of_le_of_lt h5 five_lt_gP⟩

/-- **Block degree bounds**, every block, from the run's shape. -/
theorem blk_slotD_bounds (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) :
    ∀ i < 23, 1 ≤ slotD (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i ∧
      slotD (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i < gP := by
  intro i hi
  have hs := ZK60.HonestShieldU1.shdU1_Pk0_slots P.stageTag P.ioIn P.ioOut P.checkOpening P.statement hR k.val
    k.isLt
  change 1 ≤ ((ZK60.ProtocolClassify.shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).geom.slots.getD
      i (0, 0, 0)).2.2 ∧
    ((ZK60.ProtocolClassify.shdU1_Pk0 P.stageTag P.ioIn P.ioOut P.checkOpening P.statement k.val).geom.slots.getD i
      (0, 0, 0)).2.2 < gP
  rw [hs]
  obtain ⟨h1, h5, -, -⟩ := Exec.Block.W16R2.shield_slot_facts i hi
  exact ⟨h1, lt_of_le_of_lt h5 five_lt_gP⟩

/-! ## 2. `SlotSum` at J's installed slot data -/

section SlotSumJ

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → K) (select : ℕ → Option Lane)
  (plane : Lane → List Fp) (M : HonestOpen.MTable) (pair : Fp2)

/-- J's slot mask polynomial (the committed `M` rows). -/
noncomputable def jMask (s : ℕ) : (Fin (slotN P s) → K) → K :=
  ZK60.Exec.Link.maskPoly (ConcreteSlots.committedMaskWords U M) s (slotN P s) (slotD P s)

/-- J's masked slot polynomial `f + c·g` (the witness of `SlotSum`). -/
noncomputable def jF (s : ℕ) (hist : Hist) (df : SlotDef) (c : Fp2) : (Fin (slotN P s) → K) → K :=
  fun x => ConcreteSlots.slotPolynomial U hbij P (assign hist) (select s) plane pair s df x + c.toK U * jMask U P M s x

theorem patchSelected_length (sel : Option Lane) (pl : Lane → List Fp) (pr : Fp2) (tabs : List Tab)
    (rho es words : List Fp2) : (ConcreteSlots.patchSelected sel pl pr tabs rho es words).length = words.length := by
  unfold ConcreteSlots.patchSelected
  cases sel with
  | none => rfl
  | some lane =>
    dsimp only
    cases OwnedSlot.selectedPrivate lane 0 tabs with
    | none => rfl
    | some a =>
      dsimp only
      cases OwnedSlot.terminalFor (pl lane) a.2 rho es with
      | none => rfl
      | some t => exact List.length_set

/-- **Terminal count by construction.** -/
theorem jTerms_length (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (rho : List Fp2) :
    ((ConcreteSlots.slotData U hbij P assign select plane M pair).terms s hist acc df c rho).length =
      (df.tabs.filter Tab.isPriv).length := by
  change (ConcreteSlots.patchSelected (select s) plane pair df.tabs (rho.take (slotShape P s).1)
    (rho.drop (slotShape P s).1) (stgPrivVals U hbij P (assign hist) (rho.take (slotShape P s).1)
      (rho.drop (slotShape P s).1) df.tabs)).length = _
  rw [patchSelected_length]
  exact ZK60.HonestShield.stgPrivVals_length U hbij P (assign hist) _ _ df.tabs

/-- **A private slot's `SlotSum`**: its claimed sum is the cube sum of its masked polynomial by construction. -/
theorem slotSum_priv (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (hk : P.kind s = .priv) (hh : df.hosted = [])
    (hdeg : IndDegLE (slotD P s) (jF U hbij P assign select plane M pair s hist df c)) :
    SlotSum P U (ConcreteSlots.slotData U hbij P assign select plane M pair) s hist acc df c := by
  refine slotSum_of_poly P U hbij _ _ _ s hist acc df c hdeg ?_
    (jTerms_length U hbij P assign select plane M pair s hist acc df c)
  intro claimed hcl
  rw [hh] at hcl
  simp only [hostedSum, Except.ok.injEq] at hcl
  subst hcl
  simp only [hk]
  refine ⟨ofK_canon U hbij _, ?_⟩
  rw [toK_ofK]
  exact (cubeSum_add_smul _ _ _).symm

/-- **A standalone slot's `SlotSum`**, from the vanishing cube sum of its circuit polynomial. -/
theorem slotSum_standalone (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (hk : P.kind s = .standalone) (hh : df.hosted = [])
    (hdeg : IndDegLE (slotD P s) (jF U hbij P assign select plane M pair s hist df c))
    (hz : cubeSum (ConcreteSlots.slotPolynomial U hbij P (assign hist) (select s) plane pair s df) = 0) :
    SlotSum P U (ConcreteSlots.slotData U hbij P assign select plane M pair) s hist acc df c := by
  refine slotSum_of_poly P U hbij _ _ _ s hist acc df c hdeg ?_
    (jTerms_length U hbij P assign select plane M pair s hist acc df c)
  intro claimed hcl
  rw [hh] at hcl
  simp only [hostedSum, Except.ok.injEq] at hcl
  subst hcl
  simp only [hk]
  refine ⟨ofK_canon U hbij _, ?_⟩
  rw [toK_ofK, cubeSum_add_smul, hz, zero_add]

/-- **The selected slot keeps `SlotSum`**: `ownSlotData` changes one terminal word only. -/
theorem slotSum_own (D : Fp2 → SlotData P) (lane : Lane) (pl : List Fp) (s : ℕ) (hist : Hist) (acc : Acc)
    (df : SlotDef) (c : Fp2) (h : SlotSum P U (D pair) s hist acc df c) :
    SlotSum P U (OwnedSlot.ownSlotData P D lane pl pair) s hist acc df c := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  refine ⟨F, h1, h2, h3, fun rho => ?_⟩
  simp only [OwnedSlot.ownSlotData]
  split
  · exact h4 rho
  · split
    · exact h4 rho
    · rw [List.length_set]; exact h4 rho

end SlotSumJ

/-! ## 3. `EdgeArithmetic` from per-pair `SlotSum` -/

section Edge

variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
  (stage : Stage) (beta gamma alpha : Fp2)

/-- **`EdgeArithmetic` at a cursor** from `SlotSum` of the stage data at every pair and every definition the slot's
`define` returns there (the selected slot through `slotSum_own`). -/
theorem edgeArith_of (s : ℕ) (before : OwnedSchedule.SlotCursor)
    (h : ∀ pair df, (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df →
      SlotSum (atLog P (elog s)) U (D s pair) s (histOf beta gamma alpha before.recs) before.acc df
        (slotC H (atLog P (elog s)) s before.tr)) :
    OwnedSchedule.EdgeArithmetic H P elog sel D prepared stage beta gamma alpha U s before := by
  unfold OwnedSchedule.EdgeArithmetic
  dsimp only
  split
  · exact fun df hdf => h Fp2.zero df hdf
  · rename_i lane _
    intro pair _ _ df hdf
    exact slotSum_own U (atLog P (elog s)) pair (D s) lane _ s _ _ df _ (h pair df hdf)

end Edge

/-! ## Non-vacuity -/

/-- Failure fixture: past the IN-C schedule the degree is `0`, so the lower bound fails. -/
theorem inc_slotD_past (P : NativeWiring.ShieldInstance) (cx : IncCtx) :
    ¬ 1 ≤ slotD ((inInstanceV P).bp cx) 4 := by
  obtain ⟨_, _, _, hsl⟩ := shdP_incLay_nums P.statement P.embeddingDigest P.embeddingFold
  change ¬ 1 ≤ ((incLay (shdP_incPub P.statement P.embeddingDigest P.embeddingFold) 14).geomSlots.getD 4
    (0, 0, 0)).2.2
  rw [hsl]
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List (ℕ × ℕ × ℕ)
  premises L := L = [(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)]
  honestAccepts L := 1 ≤ (L.getD 0 (0, 0, 0)).2.2 ∧ ¬ 1 ≤ (L.getD 4 (0, 0, 0)).2.2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[(8, 1, 3), (12, 1, 4), (17, 1, 4), (12, 1, 2)], rfl, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JHonest.SlotArithJ
