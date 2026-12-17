/-
The selected-slot bridge with a retargeted mask row (item 1 of the J8 lane record, session 13): J's patched private
words at a slot whose LAST private table is the selected one ARE the legacy private words of the same table list with
that table's reserved mask row moved to any row `m`, for a legacy reader that agrees with J's on the other private
tables and reads the moved table as J's terminal.

J's slot polynomial never reads the selected table's `maskRow` (`terminalFor`, `selectedPrivate`, `tabVals` do not),
so the legacy side may place the mask pair at a row where its boundary matrix holds it (IN-C: the legacy `B_in`
matrix has `38` rows, the deployed mask row `128` is past it; row `32` is inside).

* `withRow`, `claimPoint_withRow`, `terminalFor_withRow`: the retargeted table.
* `privTabCount`, `stgPrivVals_len_count`, `stgPrivVals_append`, `stgPrivVals_params_congr`: private-word bookkeeping.
* `selectedPrivate_append_last`: a last selected table sits at ordinal `privTabCount`.
* `privateWords_retarget`: the bridge above.
* `tabVals_last_priv`: `tabVals` reads no private table's fields.
* `facts_cast`, `stgWords_cast`: transport along an equal variable count (two `BlockParams` whose variable counts
  agree propositionally, so no cross-definition unfolding is needed).
* `standalone_maskArith_of_fun`: a standalone slot's `SlotMaskArith` when J's slot polynomial IS a function `Q` with
  the legacy facts (individual degree, vanishing cube sum).

Non-vacuity: `privTabCount` of a two-private-table list is `2`; failure fixture: a one-table list counts `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.PlaneTermJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Circuit (GF)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.ProtocolClassify (stgPrivVals shdP_K shdP_U shdP_hU shdP_hbij)
open ZK60.Lib.SegmentRun.JHonest

/-! ## 1. The retargeted table -/

/-- A private table with its reserved mask row moved to `m`. -/
def withRow (p : Priv) (m : ℕ) : Priv := { p with maskRow := m }

theorem claimPoint_withRow (p : Priv) (m : ℕ) (rho : List Fp2) : claimPoint (withRow p m) rho = claimPoint p rho :=
  rfl

theorem terminalFor_withRow (plane : List Fp) (p : Priv) (m : ℕ) (rho es : List Fp2) :
    OwnedSlot.terminalFor plane (withRow p m) rho es = OwnedSlot.terminalFor plane p rho es := rfl

/-! ## 2. Private-word bookkeeping -/

/-- The number of private tables. -/
def privTabCount : List Tab → ℕ
  | [] => 0
  | .priv _ :: ts => privTabCount ts + 1
  | .eq _ _ :: ts => privTabCount ts
  | .pub _ :: ts => privTabCount ts

theorem stgPrivVals_len_count (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) :
    ∀ l : List Tab, (stgPrivVals shdP_U shdP_hbij P cs rho es l).length = privTabCount l
  | [] => rfl
  | .priv _ :: ts => by
    simp only [stgPrivVals, privTabCount, List.length_cons, stgPrivVals_len_count P cs rho es ts]
  | .eq _ _ :: ts => stgPrivVals_len_count P cs rho es ts
  | .pub _ :: ts => stgPrivVals_len_count P cs rho es ts

theorem stgPrivVals_append (P : BlockParams) (cs : Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) (l₂ : List Tab) :
    ∀ l₁ : List Tab, stgPrivVals shdP_U shdP_hbij P cs rho es (l₁ ++ l₂) =
      stgPrivVals shdP_U shdP_hbij P cs rho es l₁ ++ stgPrivVals shdP_U shdP_hbij P cs rho es l₂
  | [] => rfl
  | .priv _ :: ts => by
    simp only [List.cons_append, stgPrivVals, stgPrivVals_append P cs rho es l₂ ts]
  | .eq _ _ :: ts => stgPrivVals_append P cs rho es l₂ ts
  | .pub _ :: ts => stgPrivVals_append P cs rho es l₂ ts

/-- `buildClaim` reads its parameters only through the table's row log. -/
theorem buildClaim_congr (P₁ P₂ : BlockParams) (p : Priv) (h : rowLog P₁ p.cm = rowLog P₂ p.cm) (pt : List Fp2)
    (cd cm v : Fp2) : buildClaim P₁ p pt cd cm v = buildClaim P₂ p pt cd cm v := by
  unfold buildClaim
  rw [h]

/-- **`stgPrivVals` at two parameter sets with the same row logs and two readers agreeing on the private tables.** -/
theorem stgPrivVals_params_congr (P₁ P₂ : BlockParams) (hrow : ∀ c, rowLog P₁ c = rowLog P₂ c)
    (cs₁ cs₂ : Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) :
    ∀ l : List Tab, (∀ q, Tab.priv q ∈ l → ∀ z, cs₁ q.cm z = cs₂ q.cm z) →
      stgPrivVals shdP_U shdP_hbij P₁ cs₁ rho es l = stgPrivVals shdP_U shdP_hbij P₂ cs₂ rho es l
  | [], _ => rfl
  | .priv q :: ts, h => by
    simp only [stgPrivVals]
    rw [h q List.mem_cons_self, buildClaim_congr P₁ P₂ q (hrow q.cm),
      stgPrivVals_params_congr P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' z => h q' (List.mem_cons_of_mem _ hq') z)]
  | .eq _ _ :: ts, h =>
    stgPrivVals_params_congr P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' z => h q' (List.mem_cons_of_mem _ hq') z)
  | .pub _ :: ts, h =>
    stgPrivVals_params_congr P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' z => h q' (List.mem_cons_of_mem _ hq') z)

/-- **A last selected table sits at ordinal `privTabCount`.** -/
theorem selectedPrivate_append_last (lane : Lane) (p : Priv) (hp : Blk.ioLane p.cm = some lane) :
    ∀ (l : List Tab) (i : ℕ), (∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane) →
      OwnedSlot.selectedPrivate lane i (l ++ [.priv p]) = some (i + privTabCount l, p)
  | [], i, _ => by
    simp only [List.nil_append, OwnedSlot.selectedPrivate, if_pos hp, privTabCount, Nat.add_zero]
  | .priv q :: ts, i, h => by
    have hq := h q List.mem_cons_self
    simp only [List.cons_append, OwnedSlot.selectedPrivate, if_neg hq, privTabCount]
    rw [selectedPrivate_append_last lane p hp ts (i + 1) (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    congr 2
    omega
  | .eq _ _ :: ts, i, h =>
    selectedPrivate_append_last lane p hp ts i (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
  | .pub _ :: ts, i, h =>
    selectedPrivate_append_last lane p hp ts i (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem set_append_last {α : Type} (v w : α) : ∀ A : List α, (A ++ [w]).set A.length v = A ++ [v]
  | [] => rfl
  | a :: A => by
    simp only [List.cons_append, List.length_cons, List.set_cons_succ, set_append_last v w A]

/-! ## 3. The bridge -/

/-- **J's patched private words ARE the legacy private words with the selected table's mask row moved to `m`**, for a
legacy reader `cs` that agrees with J's reader on the other private tables and reads the moved table as J's terminal. -/
theorem privateWords_retarget (Pj Pl : BlockParams) (hrow : ∀ c, rowLog Pj c = rowLog Pl c)
    (assign cs : Cm → Block.ZClaim → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2)
    (l : List Tab) (p : Priv) (m : ℕ) (df : SlotDef) (rho es : List Fp2) (T : SelectedTerminal)
    (htabs : df.tabs = l ++ [.priv p]) (hp : Blk.ioLane p.cm = some lane)
    (hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane)
    (hag : ∀ q, Tab.priv q ∈ l → ∀ z, assign q.cm z = cs q.cm z)
    (hT : OwnedSlot.terminalFor (plane lane) p rho es = some T)
    (hval : ofK shdP_U shdP_hbij (cs p.cm (buildClaim Pl (withRow p m) (claimPoint p rho) (oneMinusProd es)
      (maskCoef es p.extRound) Fp2.zero)) = T.value pair) :
    ConcreteSlots.privateWords shdP_U shdP_hbij Pj assign (some lane) plane pair df rho es =
      stgPrivVals shdP_U shdP_hbij Pl cs rho es (l ++ [.priv (withRow p m)]) := by
  unfold ConcreteSlots.privateWords ConcreteSlots.patchSelected
  rw [htabs]
  dsimp only
  rw [selectedPrivate_append_last lane p hp l 0 hl]
  dsimp only
  rw [hT]
  dsimp only
  rw [stgPrivVals_append, stgPrivVals_append, Nat.zero_add, ← stgPrivVals_len_count Pj assign rho es l]
  have hl1 : stgPrivVals shdP_U shdP_hbij Pj assign rho es [.priv p] =
      [ofK shdP_U shdP_hbij (assign p.cm (buildClaim Pj p (claimPoint p rho) (oneMinusProd es)
        (maskCoef es p.extRound) Fp2.zero))] := rfl
  have hl2 : stgPrivVals shdP_U shdP_hbij Pl cs rho es [.priv (withRow p m)] =
      [ofK shdP_U shdP_hbij (cs p.cm (buildClaim Pl (withRow p m) (claimPoint p rho) (oneMinusProd es)
        (maskCoef es p.extRound) Fp2.zero))] := rfl
  rw [hl1, hl2, set_append_last, hval, stgPrivVals_params_congr Pj Pl hrow assign cs rho es l hag]

/-- **`tabVals` reads no private table's fields.** -/
theorem tabVals_last_priv (sel : Fp2) (rho terms : List Fp2) (p q : Priv) :
    ∀ (l : List Tab) (k : ℕ), tabVals sel rho terms (l ++ [.priv p]) k = tabVals sel rho terms (l ++ [.priv q]) k
  | [], _ => rfl
  | t :: ts, k => by
    simp only [List.cons_append, tabVals]
    cases tabVal sel rho terms t k with
    | error e => rfl
    | ok r =>
      obtain ⟨v, k'⟩ := r
      dsimp only
      rw [tabVals_last_priv sel rho terms p q ts k']

/-! ## 4. Transport along an equal variable count -/

/-- The legacy facts move along `n = m` (re-indexing the variables by `Fin.cast`). -/
theorem facts_cast (n m : ℕ) (h : n = m) (Q : (Fin m → shdP_K) → shdP_K) (d : ℕ)
    (hdeg : ZK60.Sound.IndDegLE d Q) (hz : ZK60.Sound.cubeSum Q = 0) :
    ZK60.Sound.IndDegLE d (fun y : Fin n → shdP_K => Q (fun i => y (Fin.cast h.symm i))) ∧
      ZK60.Sound.cubeSum (fun y : Fin n → shdP_K => Q (fun i => y (Fin.cast h.symm i))) = 0 := by
  subst h
  exact ⟨hdeg, hz⟩

/-- The slot words of a re-indexed point are the point's words. -/
theorem stgWords_cast (n m : ℕ) (h : n = m) (y : Fin n → shdP_K) :
    ZK60.ProtocolClassify.stgWords shdP_U shdP_hbij (fun i : Fin m => y (Fin.cast h.symm i)) =
      ZK60.ProtocolClassify.stgWords shdP_U shdP_hbij y := by
  subst h
  rfl

/-! ## 5. A standalone slot's `SlotMaskArith` from a function `Q` -/

section Standalone

open ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

variable (Pb : BlockParams) (elog : ℕ → ℕ) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **A standalone slot's `SlotMaskArith`** when J's slot polynomial IS a function `Q` with the legacy facts. -/
theorem standalone_maskArith_of_fun (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (Q : (Fin (slotN Pb s) → shdP_K) → shdP_K)
    (hk : (atLog Pb (elog s)).kind s = .standalone) (hd1 : 1 ≤ slotD Pb s)
    (hpe : ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) (assign hist) (select s) plane pair s
      df = Q)
    (hleg : IndDegLE (slotD Pb s) Q ∧ cubeSum Q = 0 ∧ df.hosted = [] ∧ ∀ vals, (df.poly vals).Canon) :
    SlotMaskArith (atLog Pb (elog s)) assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  obtain ⟨hdeg, hz, hh, hcan⟩ := hleg
  have hjF : jF shdP_U shdP_hbij (atLog Pb (elog s)) assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair s
      hist df c = fun x => Q x +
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
      have e := cubeSum_add_smul Q
        (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s) (c.toK shdP_U)
      rw [hz, zero_add] at e
      exact e.symm
  · intro hk' hm
    rw [hh] at hm
    cases hm

end Standalone

/-! ## Non-vacuity -/

/-- Witness: a list with two private tables counts `2`; failure fixture: a list with one counts `1`, not `2`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises l := l = [.priv ⟨.a, [], 0, [], 0, 0⟩, .pub [], .priv ⟨.out, [], 0, [], 0, 0⟩]
  honestAccepts l := privTabCount l = 2 ∧ privTabCount [.priv ⟨.a, [], 0, [], 0, 0⟩] ≠ 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[.priv ⟨.a, [], 0, [], 0, 0⟩, .pub [], .priv ⟨.out, [], 0, [], 0, 0⟩], rfl, rfl, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ
