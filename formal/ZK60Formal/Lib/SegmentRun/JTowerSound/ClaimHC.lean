/-
D102 step 7, lane J7 tower soundness, record item 2 (c) closed at J's layout (session 22): **`hC` of
`TermTab.firstBatch_termWt` at the tie's coefficient tables `towerC (jcCoefJ ..)`**: every claim the tower is handed
(A's, H's, the LogUp balance, `B6bFirstExtract.towerClaims`), read through J's installed layout (`LayJ4.jcLayA` /
`jcLayH`), has as coefficient table the table of its raw terms at its batch group's row base (`claimBatch`'s groups
`[(0, src.a), (36, src.h)]`, `src` the executable's claim map `mapShieldClaims`, A's packed rows at base `0`, H's at
`36`).

* `mapM_forall₂` (an accepting `mapM` pairs every input with its output), `forall₂_getD` (a `Forall₂` relation read
  at an index of the left list), `siteClaims_ok`, `mapBlockClaims_ok` (the executable's claim map, opened);
* **`towerC_terms`**: under the ruled alignment (`hal`, each tower claim `ClaimTab.ClaimAlH 14`: the closure lane's
  `AlJ.jPk_tower_al` at J's installed block parameters) and the balance's width (`hwide`: every part of the LogUp claim
  at least a row wide), on an accepting `mapShieldClaims`, index `q` of `towerC` IS `termWt` of the raw terms of index
  `q` of `batchCl [(0, src.a), (36, src.h)]`: `firstBatch_termWt`'s `hC`. The row bounds (`2502 ≤ rA`, `2604 ≤ rH`,
  `76 ≤ 2^kr`) are J's geometry (`LayJ4.jcInst_rows`);
* `logupSumW16_wide`, `jPk_bal_wide` (`hwide` at J's installed block parameters, from `AlJ.logupSum_c0_al`'s
  evaluation), **`towerC_terms_J`**: `towerC_terms` at `jPk … k` with `hal` (`AlJ.jPk_tower_al`) and `hwide`
  discharged; what remains is the executable's own acceptance (`blockSlots`, `mapShieldClaims`) and the row bounds.

No probability bound. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `forall₂_getD` at the equality relation on
`[1, 2]` reads index `1` as `2`; failure fixture: the relation `<` does not hold between `[2]` and `[1]`
(`not_forall₂_lt`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimTab
import ZK60Formal.Lib.SegmentRun.JTowerSound.TermTab
import ZK60Formal.B6bFirstExtract
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AlJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.ClaimHC

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (TermJ BlockSrc guard_some_iff)
open ZK60.J.Blk (towerClaims towerC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (termWt)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (rawTerms batchCl)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (colJ ClaimAlH site_tab bal_tab)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open private dataPart oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Circuit (GF)

/-! ## 1. Lists -/

/-- **An accepting `mapM` pairs every input with its output.** -/
theorem mapM_forall₂ {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → List.Forall₂ (fun a b => a ∈ l ∧ f a = some b) l r
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact List.Forall₂.nil
  | x :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    refine List.Forall₂.cons ⟨List.mem_cons_self, hb⟩ ?_
    exact (mapM_forall₂ f l r' hr').imp fun a b h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- **A `Forall₂` relation read at an index** of the left list (the right list read with `getD`). -/
theorem forall₂_getD {α β : Type} {R : α → β → Prop} (d : β) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (i : ℕ) (hi : i < l₁.length), R l₁[i] (l₂.getD i d)
  | _, _, List.Forall₂.nil, i, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, List.Forall₂.cons h t, 0, _ => h
  | _, _, List.Forall₂.cons _ t, i + 1, hi => forall₂_getD d t i (by simpa using hi)

/-- **`siteClaims`, opened**: the claims' `oneSite` results, in order. -/
theorem siteClaims_ok {g : SourceLayout} {cl : List Block.ZClaim} {s : List (List TermJ × Fp2)}
    (h : siteClaims g cl = some s) : ∃ m, cl.mapM (oneSite g) = some m ∧ s = m.map Prod.snd := by
  unfold siteClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨-, -, m, hm, -, -, rfl⟩ := h
  exact ⟨m, hm, rfl⟩

/-- **`mapBlockClaims`, opened**: A's and H's site results and the balance's data terms. -/
theorem mapBlockClaims_ok {A H : SourceLayout} {ac hc : List Block.ZClaim} {bal : Block.ZClaim} {src : BlockSrc}
    (h : mapBlockClaims A H ac hc bal = some src) :
    ∃ ma mh tss, ac.mapM (oneSite A) = some ma ∧ hc.mapM (oneSite H) = some mh
      ∧ bal.parts.mapM (fun p => dataPart H p false) = some tss
      ∧ src.a = ma.map Prod.snd ∧ src.h = mh.map Prod.snd ++ [(tss.flatten, Fp2.zero)] := by
  unfold mapBlockClaims at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, hh', hh, -, -, tss, htss, rfl⟩ := h
  obtain ⟨ma, hma, rfl⟩ := siteClaims_ok ha
  obtain ⟨mh, hmh, rfl⟩ := siteClaims_ok hh
  exact ⟨ma, mh, tss, hma, hmh, htss, rfl, rfl⟩

/-! ## 2. `hC` at J's layout -/

section HC

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`hC` of `firstBatch_termWt` at the tie's coefficient tables through J's installed layout.** -/
theorem towerC_terms (kr rA rH Q : ℕ) (P : BlockParams) (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h P.logupSumClaim = some src)
    (hal : ∀ x ∈ towerClaims P acc, ClaimAlH 14 x.2)
    (hwide : ∀ q ∈ P.logupSumClaim.parts, 14 ≤ q.logSize)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr) (q : Fin (towerClaims P acc).length) :
    towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q)) P acc q
      = termWt U kr shieldA.width (colJ shieldA)
          (rawTerms ((batchCl [(0, src.a), (36, src.h)]).getD q.1 (0, ([], Fp2.zero))).1
            ((batchCl [(0, src.a), (36, src.h)]).getD q.1 (0, ([], Fp2.zero))).2.1) := by
  obtain ⟨ma, mh, tss, hma, hmh, htss, hsa, hsh⟩ := mapBlockClaims_ok hsrc
  let R : Cm × Block.ZClaim → ℕ × (List TermJ × Fp2) → Prop := fun x y =>
    jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q) x.1 x.2 = termWt U kr shieldA.width (colJ shieldA) (rawTerms y.1 y.2.1)
  have hmemA : ∀ z ∈ acc.claims.a, ((Cm.a, z) : Cm × Block.ZClaim) ∈ towerClaims P acc := fun z hz =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hz))
  have hmemH : ∀ z ∈ acc.claims.h, ((Cm.h, z) : Cm × Block.ZClaim) ∈ towerClaims P acc := fun z hz =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hz))
  have hmemB : ((Cm.h, P.logupSumClaim) : Cm × Block.ZClaim) ∈ towerClaims P acc :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hA : List.Forall₂ R (acc.claims.a.map fun c => (Cm.a, c)) ((ma.map Prod.snd).map fun c => (0, c)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine (mapM_forall₂ _ _ ma hma).imp fun z m hzm => ?_
    show jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q) Cm.a z = _
    obtain ⟨o, ts, v⟩ := m
    exact site_tab U hU shieldA 0 kr rA Q hzm.2 (by decide) (hal _ (hmemA z hzm.1))
      (by have : shieldA.dataRows + 2 * shieldA.count = 2502 := rfl; omega)
      (by rw [shieldPackedDimensions.1]; omega)
  have hH : List.Forall₂ R (acc.claims.h.map fun c => (Cm.h, c)) ((mh.map Prod.snd).map fun c => (36, c)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine (mapM_forall₂ _ _ mh hmh).imp fun z m hzm => ?_
    show jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q) Cm.h z = _
    obtain ⟨o, ts, v⟩ := m
    exact site_tab U hU shieldH 36 kr rH Q hzm.2 (by decide) (hal _ (hmemH z hzm.1))
      (by have : shieldH.dataRows + 2 * shieldH.count = 2604 := rfl; omega)
      (by rw [shieldPackedDimensions.2]; omega)
  have hB : R (Cm.h, P.logupSumClaim) (36, (tss.flatten, Fp2.zero)) := by
    show jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q) Cm.h P.logupSumClaim = _
    exact bal_tab U hU shieldH 36 kr rH Q htss (by decide) (fun q hq => (hal _ hmemB q hq).1) hwide
      (by have : shieldH.dataRows = 2516 := rfl; omega) (by rw [shieldPackedDimensions.2]; omega)
  have hall : List.Forall₂ R (towerClaims P acc) (batchCl [(0, src.a), (36, src.h)]) := by
    have e : batchCl [(0, src.a), (36, src.h)]
        = (ma.map Prod.snd).map (fun c => (0, c)) ++ ((mh.map Prod.snd).map (fun c => (36, c))
          ++ [(36, (tss.flatten, Fp2.zero))]) := by
      simp [batchCl, hsa, hsh]
    rw [e]
    unfold towerClaims
    rw [List.append_assoc]
    exact List.rel_append hA (List.rel_append hH (List.Forall₂.cons hB List.Forall₂.nil))
  exact forall₂_getD (0, ([], Fp2.zero)) hall q.1 q.2

end HC

/-! ## 3. At J's installed block parameters -/

section J

open ZK60.Exec.Block.DefW16

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- **The LogUp sum claim's parts are at least a row wide** (`AlJ.logupSum_c0_al`'s evaluation, every `cnA cnM`). -/
theorem logupSumW16_wide (cnA cnM : ℕ) : ∀ q ∈ (logupSumW16 (cfgShieldU1 cnA cnM)).parts, 14 ≤ q.logSize := by
  rw [ZK60.Exec.Block.Join.W16U1.logupSumW16_cfgU1 cnA cnM]
  intro q hq
  have hb := List.all_eq_true.mp ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.logupSum_c0_al q hq
  rw [Bool.and_eq_true] at hb
  exact of_decide_eq_true hb.1

/-- **`hwide` at J's installed block parameters** (every block `k`). -/
theorem jPk_bal_wide (k : ℕ) :
    ∀ q ∈ (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim.parts, 14 ≤ q.logSize := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  exact logupSumW16_wide Ly.cnA Ly.cnM

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`hC` at J's installed block parameters**: on an accepting slot phase (`blockSlots` at `jPk … k`) and an
accepting claim map, `towerC_terms` with `hal` (`AlJ.jPk_tower_al`) and `hwide` (`jPk_bal_wide`) discharged. -/
theorem towerC_terms_J (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t' : Tr)
    (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t'))
    (kr rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (q : Fin (towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length) :
    towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q)) (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc q
      = termWt U kr shieldA.width (colJ shieldA)
          (rawTerms ((batchCl [(0, src.a), (36, src.h)]).getD q.1 (0, ([], Fp2.zero))).1
            ((batchCl [(0, src.a), (36, src.h)]).getD q.1 (0, ([], Fp2.zero))).2.1) :=
  towerC_terms U hU kr rA rH Q _ acc hsrc
    (fun x hx => ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.jPk_tower_al tag ioIn ioOut checkOpening Rp H k core t bga
      rs acc t' h x hx)
    (jPk_bal_wide tag ioIn ioOut checkOpening Rp k) hrA hrH hkr q

end J

/-! ## Fixtures -/

/-- **Failure fixture**: `<` does not relate `[2]` to `[1]`. -/
theorem not_forall₂_lt : ¬ List.Forall₂ (fun a b : ℕ => a < b) [2] [1] := by
  intro h
  cases h with
  | cons h _ => omega

/-- The component's non-vacuity (gate convention): `forall₂_getD` at the equality relation on `[1, 2]` reads index
`1` as `2`; the relation `<` fails between `[2]` and `[1]` (`not_forall₂_lt`). The module proves identities, no
probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 1
  honestAccepts i := (∃ hi : i < [1, 2].length, ([1, 2] : List ℕ)[i] = ([1, 2] : List ℕ).getD i 0)
    ∧ ¬ List.Forall₂ (fun a b : ℕ => a < b) [2] [1]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, ⟨by decide, forall₂_getD 0 (List.forall₂_same.mpr fun _ _ => rfl) 1 (by decide)⟩, not_forall₂_lt⟩

end ZK60.Lib.SegmentRun.JTowerSound.ClaimHC
