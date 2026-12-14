/-
Profile J v2 (D109), the census at the salted leaf, layer 1: **the later readers' extractors at the single-query salted
leaf, the extraction failure event and its bound, and the column links outside it** (the twin of
`JTowerSound.LaterXCol`, whose extraction reads v1's two-query leaf through `merkleEncV`).

At v2 a column authenticated by `LeafRuleExec.authenticateR lrV2` opens under the salted encoding
`ExecMerkleSalted.saltedMerkleEncB (tags ro) L nw` (`nw` the column's word count, the shape's `lanes`), and is extracted
by the CHECKED salted extraction `SaltXJ.sOpenX` from the prover's log cut at the root:

* `encS`, **`authenticateR_opensS`** (an accepted column opens under the salted encoding, at the shape's word count);
* `colXS`, `wXS`, **`xLatS`**, **`xLatUS`**, **`xPair0S`** (the extractors; the tables `LaterXCol.latTab` / `latU` are
  leaf-free and reused);
* **`XEvS`** (one role's extraction failure at the label-free reader `LaterFamJ.absAny`) and **`xEvS_bound`**
  (`≤ collBound T Dig + (2T² + 2T)/|Dig|`, v1's `xEv_bound` constant, from `SaltXJ.sOpenX_fail_run` with one root);
* **`wXS_of_auth`** (outside `XEvS`, an authenticated column is the extracted one, on any log extending the run log);
* `laterColsR_getD` (generic in the leaf rule), **`laterColsS_link`** (the `hF` / `hUu` links at the extracted
  table), **`baseS_link`** (the `hD` / `hM` links at BASE's extracted rows).

Premises: the Merkle query membership `hq` (the verifier asks the salted openings' queries) and the salted fit
`32 + 8·lanes ≤ L` are named; nothing carries a conclusion. No new bound beyond `xEvS_bound` (an instance of
`SaltXJ.sOpenX_fail_run`, which is gated with its own non-vacuity).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at a two-entry log consistent with a toy oracle the checked salted
extraction returns the logged column (`SaltXJ.sOpenX_two`), so the extractor is inhabited; failure control: at the
empty log it extracts nothing (`fx_colXS_nil`, the extractor reads the log).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterXCol
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltXJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol (latTab latU mapM_getD genTarget_folded_tab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltXJ (sOpenX sOpenX_fail_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR)
open ZK60.Circuit (GF)
open scoped ENNReal

/-! ## 1. The salted extractors and the extraction failure -/

section Ext

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **Role `ro`'s salted encoding** at `nw` words per column. -/
abbrev encS (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) : SaltedMerkleEnc (QB L) Dig Dig (ColR nw) :=
  saltedMerkleEncB (tags ro) L nw h64 hr

/-- **An accepted column opens under the salted encoding** (twin of `authenticate_opensV`): `authenticateR lrV2`
checks the word count, and its path check IS `verifyColumnSalted`. -/
theorem authenticateR_opensS (G : QB L → Dig) (s : Shp) (root : Dig) (pos : ℕ) (c : Col)
    (hr : 32 + 8 * s.lanes ≤ L) (h : authenticateR lrV2 (liftH G) tags s root pos c = true) :
    ∃ hc : c.words.length = s.lanes,
      (encS tags L h64 s.role s.lanes hr).Opens G s.codeLog root pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩ := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hv⟩ := h
  refine ⟨hlen, ?_⟩
  rw [opensSaltedB_iff]
  exact hv

/-- **The column extracted under role `ro`'s tag** (checked salted extraction) from the cut log `cut` at root `r`. -/
noncomputable def colXS (ro : Role) (depth nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig)) (r : Dig)
    (j : ℕ) : Option (ColR nw) :=
  (sOpenX (encS tags L h64 ro nw hr) cut depth j r).map MerkleOpening.col

/-- The extracted column's words (none extracted: no words). -/
noncomputable def wXS (ro : Role) (depth nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig)) (r : Dig)
    (j : ℕ) : List Fp :=
  match colXS tags L h64 ro depth nw hr cut r j with
  | some c => c.1
  | none => []

/-- **THE LATER TABLE EXTRACTOR AT S** (`xVr`, `xVn`). -/
noncomputable def xLatS (ro : Role) (depth k rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig))
    (r : Dig) : (Fin k → Bool) → Fin (2 ^ depth) → K :=
  latTab U k rows (fun j : Fin (2 ^ depth) => wXS tags L h64 ro depth nw hr cut r j)

/-- **THE U-ROW EXTRACTOR AT S** (`xur`, `xun`). -/
noncomputable def xLatUS (ro : Role) (depth rows nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig))
    (r : Dig) : Fin (2 ^ depth) → K :=
  latU U rows (fun j : Fin (2 ^ depth) => wXS tags L h64 ro depth nw hr cut r j)

/-- **BASE's ROW EXTRACTOR AT S** (`xDn`, `xMn`): the extracted column's first pair. -/
noncomputable def xPair0S (ro : Role) (depth nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig)) (r : Dig) :
    Fin (2 ^ depth) → K :=
  fun j => (⟨(wXS tags L h64 ro depth nw hr cut r j).getD 0 Fp.zero,
    (wXS tags L h64 ro depth nw hr cut r j).getD 1 Fp.zero⟩ : Fp2).toK U

variable {α β : Type}

/-- **One role's extraction failure event at S**: some salted opening opens against the prover's root with all its
queries asked by `A.bind V`, but the checked extraction from the prover's log cut at the root does not return it. -/
def XEvS (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) : Prop :=
  ∃ (h j : ℕ) (o : MerkleOpening Dig Dig (ColR nw)), (encS tags L h64 ro nw hr).Opens G h (rr (A.run G)) j o
    ∧ (∀ v ∈ (encS tags L h64 ro nw hr).openQs G j o, v ∈ OC.queries G (A.bind V))
    ∧ sOpenX (encS tags L h64 ro nw hr) (cutAt absAny (rr (A.run G)) (A.runLog G).2) h j (rr (A.run G)) ≠ some o

/-- **The extraction failure bound at S** (one role, one root): v1's `xEv_bound` constant. -/
theorem xEvS_bound (ro : Role) (nw : ℕ) (hr : 32 + 8 * nw ≤ L) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (T : ℕ) (hCm : (A.bind V).Bounded T) :
    prH (XEvS tags L h64 ro nw hr A rr V)
      ≤ collBound T Dig + ((2 * T * T + (1 + 1) * T : ℕ) : ENNReal) / Fintype.card Dig := by
  refine le_trans ?_ (sOpenX_fail_run (encS tags L h64 ro nw hr) absAny A (fun a => [rr a]) 1 (fun _ => by simp) V T
    hCm)
  unfold prH
  refine MeasureTheory.measure_mono (fun H hH => ?_)
  obtain ⟨h, j, o, h1, h2, h3⟩ := hH
  exact ⟨rr (A.run H), List.mem_singleton_self _, h, j, o, h1, h2, h3⟩

/-- **Outside `XEvS`, an authenticated column is the extracted one** at the prover's log cut at the root, on any log
that extends the prover's run log. -/
theorem wXS_of_auth (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig)
    (s : Shp) (hs : s.role = ro) (hr : 32 + 8 * s.lanes ≤ L) (hX : ¬ XEvS tags L h64 ro s.lanes hr A rr V G)
    (Rl : List (QB L × Dig)) (pos : ℕ) (c : Col)
    (h : authenticateR lrV2 (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : c.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 ro s.lanes hr).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    wXS tags L h64 ro s.codeLog s.lanes hr (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
      (rr (A.run G)) pos = c.words := by
  subst hs
  rw [proverLog_runLog]
  obtain ⟨hc, hop⟩ := authenticateR_opensS tags L h64 G s _ pos c hr h
  have hext : sOpenX (encS tags L h64 s.role s.lanes hr) (cutAt absAny (rr (A.run G)) (A.runLog G).2) s.codeLog pos
      (rr (A.run G)) = some ⟨⟨c.words, hc⟩, c.salt, c.path⟩ := by
    by_contra hne
    exact hX ⟨s.codeLog, pos, _, hop, hq hc, hne⟩
  simp only [wXS, colXS, hext, Option.map_some]

end Ext

/-! ## 2. The links -/

section Link

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K] (U : K)
variable {α β : Type}

/-- **An accepted `laterColsR` at index `q`** (any leaf rule; twin of `LaterXCol.laterCols_getD`). -/
theorem laterColsR_getD (lr : LeafRule) (H : HIn → Dig) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : laterColsR lr H tags T root point pos cols = some gens) (q : ℕ) (hq : q < gens.length) :
    pos.getD q 0 = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).pos
      ∧ authenticateR lr H tags T.src root (pos.getD q 0) (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col = true
      ∧ genTarget ((List.range T.src.rows).map (eqW point)) T.src.rows (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col
        = some (gens.getD q (0, Fp2.zero, Fp2.zero)).2
      ∧ (gens.getD q (0, Fp2.zero, Fp2.zero)).1 = pos.getD q 0 := by
  unfold laterColsR at h
  obtain ⟨hlen, hall⟩ := mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero) _ gens h
  have hf := hall q hq
  have hqz : q < (List.zip pos cols).length := by rw [← hlen]; exact hq
  have hz : (List.zip pos cols).getD q (0, ⟨0, ⟨[], zeroDig, []⟩⟩)
      = (pos.getD q 0, cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩) := by
    rw [List.length_zip] at hqz
    simp [List.getD_eq_getElem?_getD, hqz, show q < pos.length by omega,
      show q < cols.length by omega]
  rw [hz] at hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hf
  obtain ⟨hp, ha, fu, hfu, hg⟩ := hf
  rw [← hg]
  exact ⟨hp, ha, hfu, rfl⟩

/-- **THE LATER LINKS AT S** (`hF`, `hUu`; twin of `LaterXCol.laterCols_link`): outside `XEvS` at the source role and
the prover's root, at every index of an accepted `laterColsR lrV2`, the model's folded value of `xLatS` at the drawn
position is the pair's folded target, and `xLatUS` there is its U target. -/
theorem laterColsS_link (hU : U ^ 2 = algebraMap GF K 7) {μ ν : Type} [Fintype μ] (A : OC (QB L) Dig α)
    (rr : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (T : Trans) (hr : 32 + 8 * T.src.lanes ≤ L)
    (hX : ¬ XEvS tags L h64 T.src.role T.src.lanes hr A rr V G) (Rl : List (QB L × Dig))
    (point : List Fp2) (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2))
    (hl : pos.length = cols.length)
    (h : laterColsR lrV2 (liftH G) tags T (rr (A.run G)) point pos cols = some gens)
    (hq : ∀ o ∈ cols, ∀ hc : o.col.words.length = T.src.lanes,
      ∀ v ∈ (encS tags L h64 T.src.role T.src.lanes hr).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hp : ∀ x ∈ point, x.Canon) (hk : point.length = T.src.rowVars) (hrows : T.src.rows ≤ 2 ^ T.src.rowVars)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ T.src.codeLog) → K)) (e : ℕ) (W : (Fin T.src.rowVars → Bool) → μ → K)
    (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K) (q : ℕ) (hql : q < gens.length)
    (j : Fin (2 ^ T.src.codeLog)) (hj : (j : ℕ) = pos.getD q 0) :
    (binLaterRung enc e T.src.rowVars W uw src upart).folded (fun n => (point.getD n Fp2.zero).toK U)
        (xLatS tags L h64 U T.src.role T.src.codeLog T.src.rowVars T.src.rows T.src.lanes hr
          (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G))) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.1.toK U
      ∧ xLatUS tags L h64 U T.src.role T.src.codeLog T.src.rows T.src.lanes hr
          (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j
        = (gens.getD q (0, Fp2.zero, Fp2.zero)).2.2.toK U := by
  obtain ⟨hpq, ha, hgt, -⟩ := laterColsR_getD tags lrV2 (liftH G) T (rr (A.run G)) point pos cols gens hl h q hql
  have hqc : q < cols.length := by
    have := (mapM_getD _ ((0 : ℕ), (⟨0, ⟨[], zeroDig, []⟩⟩ : Opened)) (0, Fp2.zero, Fp2.zero) _ gens
      (by unfold laterColsR at h; exact h)).1
    rw [List.length_zip] at this
    omega
  have hmem : cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩ ∈ cols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqc, Option.getD_some]
    exact List.getElem_mem hqc
  have hw : wXS tags L h64 T.src.role T.src.codeLog T.src.lanes hr
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) (j : ℕ)
      = (cols.getD q ⟨0, ⟨[], zeroDig, []⟩⟩).col.words := by
    rw [hj]
    refine wXS_of_auth tags L h64 T.src.role A rr V G T.src rfl hr hX Rl _ _ ha (fun hc v hv => ?_)
    rw [hpq] at hv
    exact hq _ hmem hc v hv
  obtain ⟨h1, h2⟩ := genTarget_folded_tab U hU T.src.rowVars enc e W uw src upart point hk hp T.src.rows hrows
    (fun j' : Fin (2 ^ T.src.codeLog) => wXS tags L h64 T.src.role T.src.codeLog T.src.lanes hr
      (cutAt absAny (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rr (A.run G)) j') j _ hw _ hgt
  exact ⟨h1.symm, h2.symm⟩

/-- **THE BASE LINKS AT S** (`hD`, `hM`; twin of `LaterXCol.base_link`): outside BASE's data role's event at the data
root and the mask role's event at the mask root, a BASE column authenticated by `authenticateR lrV2` (data against
`rd`, mask against `rm`) has `d` = `xPair0S` of the extracted data column and `m` = `xPair0S` of the mask column. -/
theorem baseS_link (A : OC (QB L) Dig α) (rd rm : α → Dig) (V : α → OC (QB L) Dig β) (G : QB L → Dig) (s : Shp)
    (hr : 32 + 8 * s.lanes ≤ L) (hrm : 32 + 8 * (s.withRole .baseMask).lanes ≤ L)
    (hXd : ¬ XEvS tags L h64 s.role s.lanes hr A rd V G)
    (hXm : ¬ XEvS tags L h64 .baseMask (s.withRole .baseMask).lanes hrm A rm V G)
    (Rl : List (QB L × Dig)) (c : BaseCol) (j : Fin (2 ^ s.codeLog)) (hj : (j : ℕ) = c.pos)
    (had : authenticateR lrV2 (liftH G) tags s (rd (A.run G)) c.pos c.data = true)
    (ham : authenticateR lrV2 (liftH G) tags (s.withRole .baseMask) (rm (A.run G)) c.pos c.mask = true)
    (hqd : ∀ hc : c.data.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 s.role s.lanes hr).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqm : ∀ hc : c.mask.words.length = (s.withRole .baseMask).lanes,
      ∀ v ∈ (encS tags L h64 .baseMask (s.withRole .baseMask).lanes hrm).openQs G c.pos
        ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩, v ∈ OC.queries G (A.bind V)) :
    xPair0S tags L h64 U s.role s.codeLog s.lanes hr
        (cutAt absAny (rd (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rd (A.run G)) j = c.d.toK U
      ∧ xPair0S tags L h64 U .baseMask s.codeLog (s.withRole .baseMask).lanes hrm
          (cutAt absAny (rm (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (rm (A.run G)) j = c.m.toK U := by
  have hd := wXS_of_auth tags L h64 s.role A rd V G s rfl hr hXd Rl c.pos c.data had hqd
  have hm := wXS_of_auth tags L h64 .baseMask A rm V G (s.withRole .baseMask) rfl hrm hXm Rl c.pos c.mask ham hqm
  refine ⟨?_, ?_⟩
  · show (⟨_, _⟩ : Fp2).toK U = _
    rw [hj, hd]
    rfl
  · show (⟨_, _⟩ : Fp2).toK U = _
    rw [hj, show s.codeLog = (s.withRole .baseMask).codeLog from rfl, hm]
    rfl

end Link

/-! ## Non-vacuity -/

/-- **Failure control**: at the empty log the salted extractor extracts nothing (it reads the log). -/
theorem fx_colXS_nil (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (ro : Role) (depth nw : ℕ)
    (hr : 32 + 8 * nw ≤ L) (r : Dig) (j : ℕ) :
    colXS tags L h64 ro depth nw hr [] r j = none ∧ wXS tags L h64 ro depth nw hr [] r j = [] := by
  have h0 : colXS tags L h64 ro depth nw hr [] r j = none := by
    unfold colXS
    cases depth with
    | zero => rfl
    | succ d => rfl
  exact ⟨h0, by simp only [wXS, h0]⟩

/-- The extractor is inhabited: a logged depth-1 salted opening is extracted (`SaltXJ.sOpenX_two` at the toy encoding);
failure control: the empty log extracts nothing at the deployed encoding. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := sOpenX SaltXJ.fxToyS SaltXJ.fxLog n 0 9 = some ⟨4, 3, [7]⟩
    ∧ ∀ (tags : Role → MTag) (ro : Role) (r : Dig) (j : ℕ),
      colXS tags 64 le_rfl ro n 4 (by norm_num) [] r j = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, SaltXJ.fx_sOpenX_some, fun tags ro r j => (fx_colXS_nil tags 64 le_rfl ro 1 4 (by norm_num) r j).1⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ
