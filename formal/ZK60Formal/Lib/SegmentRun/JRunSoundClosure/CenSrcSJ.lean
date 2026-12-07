/-
Profile J v2 (D109), the census at the salted leaf, layer 2: **the joint source table, the W2 table and the later
window's side event at the single-query salted leaf** (twins of `FirstJointJCov.xSrc` / `xSrcU` / `jointSrcV` /
`jointSrcU` / `srcCols_link`, `LaterW2Any.Vw2A` / `vw2A_of_auth` / `xEvW2_bound`, and `LaterSide.XwL` / `xwL_bound`),
built on `CenXSJ`'s checked salted extractor `wXS` and its failure event `XEvS`.

* `xSrcS`, `xSrcUS`, **`jointSrcVS`**, **`jointSrcUS`** (the census source table at S: the census matrix `X` of the
  census bound is `jointSrcFlat U (jointSrcVS …)`); **`srcColsS_link`** (outside `XEvS` at the joint source role, every
  accepted `srcColsR lrV2` index reads the folded and U values of the extracted table);
* **`Vw2AS`**, `vw2AS_nil`, **`vw2AS_of_auth`** (outside W2's event an accepted W2 column is the table's column);
* **`XwLS`** (W2's, W3's, BASE's data and BASE's mask events at S) and **`xwLS_bound`** (`≤ 4·(collBound T Dig +
  (2T² + 2T)/|Dig|)`, v1's `xwL_bound` constant).

Premises named (none carries a conclusion): the Merkle query membership `hq`, the salted fits `32 + 8·lanes ≤ L`.
No new bound beyond four `CenXSJ.xEvS_bound`s joined by `jprH_or`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `T = 0` the side bound's right-hand side is `4·collBound 0 Dig`, and on the
empty log the W2 table at S is the zero table (`vw2AS_nil`); failure control: an opening that opens with its queries
asked and that the extraction does not return IS in the event (`xEvS_of_none`), so the event is not empty by
construction.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenXSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.J.Run (jprH_or)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (latTab pairRow mapM_getD)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ hrowsJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (srcCol_folded_tab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS colXS wXS xLatS XEvS xEvS_bound wXS_of_auth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 srcColsR authenticateR)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The joint source table at S -/

section Src

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (U : K)

/-- **The base-field source table extractor at S** (twin of `xSrc`). -/
noncomputable def xSrcS (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig))
    (r : Dig) : (Fin k → Bool) → Fin (2 ^ depth) → K :=
  fun b j =>
    let i := rowIdx k b
    if i < rows then ZK60.B6b.TowerExec.ptK (K := K) ((wXS tags L h64 ro depth nw hr cut r j.1).getD i Fp.zero)
    else 0

/-- **The base-field source U-row extractor at S** (twin of `xSrcU`). -/
noncomputable def xSrcUS (ro : Role) (depth rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig))
    (r : Dig) : Fin (2 ^ depth) → K :=
  fun j =>
    (⟨(wXS tags L h64 ro depth nw hr cut r j.1).getD rows Fp.zero,
      (wXS tags L h64 ro depth nw hr cut r j.1).getD (rows + 1) Fp.zero⟩ : Fp2).toK U

/-- **THE EXTRACTED JOINT SOURCE TABLE AT S** (twin of `jointSrcV`). -/
noncomputable def jointSrcVS (hr : 32 + 8 * sJ.lanes ≤ L) (cut : List (QB L × Dig)) (r : Dig) :
    (Fin sJ.rowVars → Bool) → Fin (2 ^ sJ.codeLog) → K :=
  xSrcS tags L h64 sJ.role sJ.codeLog sJ.rowVars sJ.rows sJ.lanes hr cut r

/-- **The extracted joint U-row at S** (twin of `jointSrcU`). -/
noncomputable def jointSrcUS (hr : 32 + 8 * sJ.lanes ≤ L) (cut : List (QB L × Dig)) (r : Dig) :
    Fin (2 ^ sJ.codeLog) → K :=
  xSrcUS tags L h64 U sJ.role sJ.codeLog sJ.rows sJ.lanes hr cut r

variable (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **`srcColsR lrV2` links at the extracted joint table at S** (twin of `srcCols_link`): outside `XEvS` at the joint
source role, every accepted index's folded and U targets are those of `jointSrcVS` and `jointSrcUS`. -/
theorem srcColsS_link {α β : Type} (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (hr : 32 + 8 * sJ.lanes ≤ L) (hX : ¬ XEvS tags L h64 sJ.role sJ.lanes hr A rr V G) (Rl : List (QB L × Dig))
    (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (hl : pos.length = cols.length)
    (h : srcColsR lrV2 (liftH G) tags sJ (rr (A.run G)) point pos cols = some gens)
    (hq : ∀ o ∈ cols, ∀ hc : o.col.words.length = sJ.lanes,
      ∀ v ∈ (encS tags L h64 sJ.role sJ.lanes hr).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hp : ∀ x ∈ point, x.Canon) (hk : point.length = sJ.rowVars)
    {μ ν : Type} [Fintype μ]
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ sJ.codeLog) → K)) (e : ℕ)
    (W : (Fin sJ.rowVars → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (q : ℕ) (hql : q < gens.length) (j : Fin (2 ^ sJ.codeLog)) (hj : (j : ℕ) = pos.getD q 0) :
    (binLaterRung enc e sJ.rowVars W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (jointSrcVS tags L h64 hr (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
          (rr (A.run G))) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.1.toK U
      ∧ jointSrcUS tags L h64 U hr (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
          (rr (A.run G)) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.2.toK U := by
  unfold srcColsR at h
  obtain ⟨hlen, hall⟩ := mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero) _ gens h
  have hf := hall q hql
  have hqz : q < (List.zip pos cols).length := by rw [← hlen]; exact hql
  have hz : (List.zip pos cols).getD q (0, ⟨0, ⟨[], zeroDig, []⟩⟩)
      = (pos.getD q 0, cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩) := by
    rw [List.length_zip] at hqz
    simp [List.getD_eq_getElem?_getD, hqz, show q < pos.length by omega, show q < cols.length by omega]
  rw [hz] at hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hf
  obtain ⟨hpq, ha, fu, hfu, hg⟩ := hf
  have hqc : q < cols.length := by rw [List.length_zip] at hqz; omega
  have hmem : cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩ ∈ cols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqc, Option.getD_some]
    exact List.getElem_mem hqc
  have hw : wXS tags L h64 sJ.role sJ.codeLog sJ.lanes hr
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) (j : ℕ)
      = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col.words := by
    rw [hj]
    refine wXS_of_auth tags L h64 sJ.role A rr V G sJ rfl hr hX Rl _ _ ha (fun hc v hv => ?_)
    rw [hpq] at hv
    exact hq _ hmem hc v hv
  obtain ⟨h1, h2⟩ := srcCol_folded_tab U hU sJ.rowVars enc e W uw src upart point hk hp sJ.rows hrowsJ
    (fun j' : Fin (2 ^ sJ.codeLog) => wXS tags L h64 sJ.role sJ.codeLog sJ.lanes hr
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j')
    j _ hw fu hfu
  rw [← hg]
  exact ⟨h1.symm, h2.symm⟩

end Src

/-! ## 2. The W2 table at S -/

section W2

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **The W2 table at the label-free cut at S** (twin of `Vw2A`). -/
noncomputable def Vw2AS (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) :
    List (QB L × Dig) → Dig → (Fin k → Bool) → Fin (2 ^ depth) → K :=
  fun P r => xLatS tags L h64 U ro depth k rows nw hr (cutAt absAny r P) r

/-- Nothing is extracted from the empty log. -/
theorem colXS_nil (ro : Role) (depth nw : ℕ) (hr : 32 + 8 * nw ≤ L) (r : Dig) (j : ℕ) :
    colXS tags L h64 ro depth nw hr [] r j = none :=
  (CenXSJ.fx_colXS_nil tags L h64 ro depth nw hr r j).1

/-- **On the empty log the W2 table at S is the zero table.** -/
theorem vw2AS_nil (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (r : Dig) :
    Vw2AS tags L h64 U ro depth k rows nw hr [] r = 0 := by
  funext b j
  have hc : cutAt absAny r ([] : List (QB L × Dig)) = [] := rfl
  have hw : wXS tags L h64 ro depth nw hr [] r j = [] := (CenXSJ.fx_colXS_nil tags L h64 ro depth nw hr r j).2
  simp only [Vw2AS, xLatS, latTab, hc, hw, pairRow, Pi.zero_apply]
  split_ifs
  · show (Fp2.zero).toK U = 0
    exact toK_zero U
  · rfl

variable {α β : Type}

/-- **An accepted W2 column is the `Vw2AS` table's column** (twin of `vw2A_of_auth`). -/
theorem vw2AS_of_auth (A : OC (QB L) Dig α) (rW : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (s : Shp)
    (hs : s.role = .w2) (hr : 32 + 8 * s.lanes ≤ L) (hX : ¬ XEvS tags L h64 .w2 s.lanes hr A rW V G) (k rows : ℕ)
    (j : Fin (2 ^ s.codeLog)) (c : Col) (h : authenticateR lrV2 (liftH G) tags s (rW (A.run G)) j c = true)
    (hq : ∀ hc : c.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 .w2 s.lanes hr).openQs G j ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) (b : Fin k → Bool) :
    Vw2AS tags L h64 U .w2 s.codeLog k rows s.lanes hr (A.runLog G).2 (rW (A.run G)) b j
      = pairRow U rows c.words (rowIdx k b) := by
  have hw := wXS_of_auth tags L h64 .w2 A rW V G s hs hr hX [] j c h hq
  rw [proverLog_runLog] at hw
  simp only [Vw2AS, xLatS, latTab, hw]

end W2

/-! ## 3. The later window's side event at S -/

section Xw

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {α β : Type}

/-- **The later window's side event at S**: W2's, W3's, BASE's data and BASE's mask extraction failures. -/
def XwLS (s2 s3 sB : Shp) (h2 : 32 + 8 * s2.lanes ≤ L) (h3 : 32 + 8 * s3.lanes ≤ L) (hB : 32 + 8 * sB.lanes ≤ L)
    (hM : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (A : OC (QB L) Dig α) (rW r3f rBf rMf : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) : Prop :=
  XEvS tags L h64 s2.role s2.lanes h2 A rW V G ∨ XEvS tags L h64 s3.role s3.lanes h3 A r3f V G
    ∨ XEvS tags L h64 sB.role sB.lanes hB A rBf V G ∨ XEvS tags L h64 .baseMask (sB.withRole .baseMask).lanes hM A rMf V G

/-- **The side event's bound at S**: four `xEvS_bound`s, v1's `xwL_bound` constant. -/
theorem xwLS_bound (s2 s3 sB : Shp) (h2 : 32 + 8 * s2.lanes ≤ L) (h3 : 32 + 8 * s3.lanes ≤ L)
    (hB : 32 + 8 * sB.lanes ≤ L) (hM : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L) (A : OC (QB L) Dig α)
    (rW r3f rBf rMf : α → Dig) (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (XwLS tags L h64 s2 s3 sB h2 h3 hB hM A rW r3f rBf rMf V)
      ≤ 4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig) := by
  have e1 := xEvS_bound tags L h64 s2.role s2.lanes h2 A rW V T hCm
  have e2 := xEvS_bound tags L h64 s3.role s3.lanes h3 A r3f V T hCm
  have e3 := xEvS_bound tags L h64 sB.role sB.lanes hB A rBf V T hCm
  have e4 := xEvS_bound tags L h64 .baseMask (sB.withRole .baseMask).lanes hM A rMf V T hCm
  unfold XwLS
  refine le_trans (jprH_or _ _) ?_
  refine le_trans (add_le_add e1 (le_trans (jprH_or _ _) (add_le_add e2 (le_trans (jprH_or _ _)
    (add_le_add e3 e4))))) ?_
  refine le_of_eq ?_
  ring

/-- **The event is inhabited by construction**: an opening that opens, with its queries asked, and that the checked
extraction does not return, is in the event. -/
theorem xEvS_of_none (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) (h j : ℕ) (o : MerkleOpening Dig Dig (ColR nw))
    (hop : (encS tags L h64 ro nw hr).Opens G h (rr (A.run G)) j o)
    (hq : ∀ v ∈ (encS tags L h64 ro nw hr).openQs G j o, v ∈ OC.queries G (A.bind V))
    (hn : SaltXJ.sOpenX (encS tags L h64 ro nw hr) (cutAt absAny (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G))
      = none) :
    XEvS tags L h64 ro nw hr A rr V G :=
  ⟨h, j, o, hop, hq, by rw [hn]; simp⟩

end Xw

/-! ## Non-vacuity -/

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises T := T = 0
  honestAccepts T := (∀ (tags : Role → MTag) (ro : Role) (r : Dig),
      Vw2AS tags 64 le_rfl (1 : GF) ro 1 1 1 4 (by norm_num) [] r = 0)
    ∧ 4 * (collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig) = 4 * collBound 0 Dig

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun tags ro r => vw2AS_nil tags 64 le_rfl (1 : GF) ro 1 1 1 4 (by norm_num) r, by
    rw [show (2 * 0 * 0 + (1 + 1) * 0 : ℕ) = 0 from rfl, Nat.cast_zero, ENNReal.zero_div, add_zero]⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ
