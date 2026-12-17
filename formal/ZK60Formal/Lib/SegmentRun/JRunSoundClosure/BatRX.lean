/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer C: **the first rung's
source tables generic in a per-role column extractor, and their instance at the single-query salted leaf**.

v1's first rung reads the block's A and H tables through v1's two-query leaf (`JTower.colXR` at `merkleEncV`):
`wX`, `VxJ`, `UxJ`, the per-role split `VxAJ` / `VxHJ` (`RoleTie.lean`), the log readers `vxLog` / `uxLog` and the
bind's data `datLog` / `uLog` (`FirstData.lean`). At S every A/H column is checked by `authenticateR lrV2` (one salted
query), so the tables must be read through the checked salted extraction. This file states them once, generic in a
per-role extractor `cxr : Role → SWExt.ColEx L` (the extractor type the IN-C stack already uses), and instantiates
them at S's extractor `cxSR tags L h64 ro := SWExt.cxS (tags ro) L h64`:

* `wAHG` (A's words cut or zero-padded to `nA` lanes, then H's), `wXG`, **`VxJG`**, **`UxJG`**, **`VxAJG`** (A's table
  from A's extraction alone), **`VxHJG`**; `vxJG_lift` (`VxJG` over `K` embeds `VxJG` over `GF`), **`vxJG_roleSplit`**
  (`RoleTie.RoleSplit` at `isAJ kr nA`, the premise `hFirst_of_srcR` reads), `vxJG_congr`;
* the log readers **`vxLogG`**, **`uxLogG`** (the prover's log cut at each root under `absOf`), `vxLogG_stable`,
  `uxLogG_stable`, **`datLogG`**, **`uLogG`** (the bind's data, zero when the statement names fewer than both roots),
  **`hdat_of_rootsG`** (`JFirst.first_fs`'s `hdat` from the roots' absorption), `vxLogG_run` (at the chain reader, on
  the run's log, `= VxJG (cutsOf ..) (rootsOf ..)`);
* at S: **`cxSR`**, `cxSR_eq` (S's extractor is `CenXSJ.colXS`'s words), **`cxSR_of_auth`** (outside
  `BatRE.XEvR`, an accepted column is the extracted one), **`wXSR_of_auth`**, **`vxSR_folded_of_auth`** (the code's
  `srcCol` of the accepted A then H words is the model's `folded` of `vxLogG` and `uxLogG`, at the prover's roots, on
  any log extending the run's).

Premises named (none carries a conclusion): the salted fits `32 + 8·lanes ≤ L`, the query memberships `hqA`/`hqH`
(as `BatRE`), the roots' absorption (`hroot`, as `FirstData.hdat_of_roots`). No new probability bound: definitions
and pointwise equalities outside `BatRE.XEvR`, whose bound is `BatRE.xEvR_bound`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at `L = 2^20`: S's extractor `cxSR` returns a column logged in order
(`SWExt.cxS_two`, through `cxSR`), and the generic column puts A's padded words before H's (`wAHG`, concrete words);
failure control: on the empty log `cxSR` extracts nothing (`SWExt.cxS_nil`), so the S table's rows at or past `nA`
then read zero (`wXG_nil_ge`): the tables are read from the log, not supplied by the extractor.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.RoleTie
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstData
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWExt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatRE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.J.Blk
open ZK60.Lib.SegmentRun.JTower
open Code
open ZK60.B6b.TowerExec (Shp Role Col srcTab srcURow srcCol eqW colRow rowIdx)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (XEvR colXR_of_auth)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS colXS authenticateR_opensS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 authenticateR)
open ZK60.Circuit (GF)

/-! ## 1. The tables, generic in the extractor -/

section Tab

variable {L : ℕ} (cxr : Role → ColEx L) {ι : Type}

/-- **A's words cut or zero-padded to `nA` lanes, then H's** (`JTower.wAH` on word lists). -/
def wAHG (nA : ℕ) (a h : List Fp) : List Fp := (a ++ List.replicate nA Fp.zero).take nA ++ h

/-- **The extracted column family**: at `j`, A's column (depth `dA`, `nA` words) at the A cut and root, then H's
(depth `dH`, `nH` words) at the H cut and root, at the domain index `pos j`. -/
noncomputable def wXG (nA nH dA dH : ℕ) (pos : ι → ℕ) (cu : Cuts3 L) (rt : RootsO) : ι → List Fp :=
  fun j => wAHG nA (cxr .a dA nA cu.1 rt.1 (pos j)) (cxr .h dH nH cu.2.2 rt.2.2 (pos j))

/-- **The extracted source table** (`JTower.VxJ` at the extractor `cxr`). -/
noncomputable def VxJG {K : Type} [Field K] [Algebra GF K] (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) :
    Cuts3 L → RootsO → (Fin kr → Bool) → ι → K :=
  fun cu rt => srcTab (K := K) kr rows (wXG cxr nA nH dA dH pos cu rt)

/-- **U's row from the same extracted columns** (`JTower.UxJ` at the extractor `cxr`). -/
noncomputable def UxJG {K : Type} [Field K] [Algebra GF K] (U : K) (nA nH dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) :
    Cuts3 L → RootsO → ι → K :=
  fun cu rt => srcURow U rows (wXG cxr nA nH dA dH pos cu rt)

/-- **The A table** over `GF`: A's padded words alone (a function of the A cut and root by definition). -/
noncomputable def VxAJG (nA dA : ℕ) (pos : ι → ℕ) (kr rows : ℕ) : Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF :=
  fun cu rt => srcTab (K := GF) kr rows (fun j => wAHG nA (cxr .a dA nA cu.1 rt.1 (pos j)) [])

/-- **The H table** over `GF`: the rows of `VxJG` at or above `nA`, zero below. -/
noncomputable def VxHJG (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) :
    Cuts3 L → RootsO → (Fin kr → Bool) → ι → GF :=
  fun cu rt b => if isAJ kr nA b then 0 else VxJG cxr (K := GF) nA nH dA dH pos kr rows cu rt b

/-- **`VxJG` over `K` is the embedding of `VxJG` over `GF`.** -/
theorem vxJG_lift {K : Type} [Field K] [Algebra GF K] (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (cu : Cuts3 L)
    (rt : RootsO) (b : Fin kr → Bool) :
    VxJG cxr (K := K) nA nH dA dH pos kr rows cu rt b
      = liftWord K (VxJG cxr (K := GF) nA nH dA dH pos kr rows cu rt b) := by
  funext j
  simp only [VxJG, srcTab, colRow, liftWord]
  split_ifs
  · simp [ZK60.B6b.TowerExec.ptK]
  · simp

/-- A's padded words keep their first `nA` entries, also with H's words appended. -/
theorem wAHG_getD_lt (nA : ℕ) (a h : List Fp) (r : ℕ) (hr : r < nA) :
    (wAHG nA a h).getD r Fp.zero = (wAHG nA a []).getD r Fp.zero := by
  have hlen : ((a ++ List.replicate nA Fp.zero).take nA).length = nA := by simp
  simp only [wAHG, List.append_nil]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show r < _ by rw [hlen]; exact hr)]

/-- A's padded words have nothing at or past `nA`. -/
theorem wAHG_getD_ge (nA : ℕ) (a : List Fp) (r : ℕ) (hr : nA ≤ r) :
    (wAHG nA a []).getD r Fp.zero = Fp.zero := by
  simp only [wAHG, List.append_nil]
  have hl : ((a ++ List.replicate nA Fp.zero).take nA).length ≤ r := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

/-- **The tables split by role**: `VxAJG` is `VxJG`'s rows below `nA` (zero elsewhere), `VxHJG` the other rows. -/
theorem vxJG_roleSplit (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (cu : Cuts3 L) (rt : RootsO) :
    RoleSplit (isAJ kr nA) (VxJG cxr (K := GF) nA nH dA dH pos kr rows cu rt)
      (VxAJG cxr nA dA pos kr rows cu rt) (VxHJG cxr nA nH dA dH pos kr rows cu rt) := by
  refine ⟨fun b => ?_, fun b => rfl⟩
  by_cases hb : isAJ kr nA b = true
  · simp only [hb, ↓reduceIte]
    funext j
    have hr : rowIdx kr b < nA := by simpa [isAJ] using hb
    simp only [VxAJG, VxJG, srcTab, wXG, colRow]
    rw [wAHG_getD_lt nA (cxr .a dA nA cu.1 rt.1 (pos j)) (cxr .h dH nH cu.2.2 rt.2.2 (pos j)) _ hr]
  · have hb' : isAJ kr nA b = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    funext j
    have hr : nA ≤ rowIdx kr b := by
      simp only [isAJ, decide_eq_true_eq] at hb
      omega
    simp only [VxAJG, srcTab, colRow, Pi.zero_apply]
    rw [wAHG_getD_ge nA _ _ hr, ptK_zero_GF]
    simp

/-- **`VxJG` reads only the A and H cuts and roots.** -/
theorem vxJG_congr {K : Type} [Field K] [Algebra GF K] (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (cu cu' : Cuts3 L) (rt rt' : RootsO) (h1 : cu.1 = cu'.1) (h3 : cu.2.2 = cu'.2.2) (r1 : rt.1 = rt'.1)
    (r3 : rt.2.2 = rt'.2.2) :
    VxJG cxr (K := K) nA nH dA dH pos kr rows cu rt = VxJG cxr nA nH dA dH pos kr rows cu' rt' := by
  have hw : wXG cxr nA nH dA dH pos cu rt = wXG cxr nA nH dA dH pos cu' rt' := by
    funext j
    unfold wXG
    rw [h1, h3, r1, r3]
  unfold VxJG
  rw [hw]

end Tab

/-! ## 2. The tables read from a log, and the bind's data -/

section Log

variable {L : ℕ} (cxr : Role → ColEx L) {ι : Type}

/-- **The cuts a statement's roots name on a log**: the prover's part of `P` cut at each root's first absorb (no
mask cut). -/
noncomputable def cutsL {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (P : List (QB L × Dig))
    (aRoot hRoot : Dig) : Cuts3 L :=
  (cutAt absOf aRoot (proverLog A P), [], cutAt absOf hRoot (proverLog A P))

/-- The roots' bytes (no mask root). -/
def rootsL (aRoot hRoot : Dig) : RootsO := (some aRoot.toList, none, some hRoot.toList)

/-- **The source table read from a log** (`JTower.vxLog` at the extractor `cxr`). -/
noncomputable def vxLogG {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (P : List (QB L × Dig))
    (aRoot hRoot : Dig) : (Fin kr → Bool) → ι → K :=
  VxJG cxr nA nH dA dH pos kr rows (cutsL A absOf P aRoot hRoot) (rootsL aRoot hRoot)

/-- **U's row read from a log** (`FirstData.uxLog` at the extractor `cxr`). -/
noncomputable def uxLogG {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA nH dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) (P : List (QB L × Dig))
    (aRoot hRoot : Dig) : ι → K :=
  UxJG cxr U nA nH dA dH pos rows (cutsL A absOf P aRoot hRoot) (rootsL aRoot hRoot)

/-- The cuts are frozen once both roots' absorbs are logged. -/
theorem cutsL_stable {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (aRoot hRoot : Dig)
    (P P' : List (QB L × Dig)) (hpre : P <+: P') (ha : ∃ e ∈ P, absOf e.1 = some aRoot)
    (hh : ∃ e ∈ P, absOf e.1 = some hRoot) :
    cutsL A absOf P' aRoot hRoot = cutsL A absOf P aRoot hRoot := by
  unfold cutsL
  rw [cutAt_proverLog_stable A absOf aRoot P P' hpre ha, cutAt_proverLog_stable A absOf hRoot P P' hpre hh]

/-- **The log table is frozen once both roots' absorbs are logged.** -/
theorem vxLogG_stable {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ) (aRoot hRoot : Dig)
    (P P' : List (QB L × Dig)) (hpre : P <+: P') (ha : ∃ e ∈ P, absOf e.1 = some aRoot)
    (hh : ∃ e ∈ P, absOf e.1 = some hRoot) :
    vxLogG (K := K) cxr A absOf nA nH dA dH pos kr rows P' aRoot hRoot
      = vxLogG cxr A absOf nA nH dA dH pos kr rows P aRoot hRoot := by
  unfold vxLogG
  rw [cutsL_stable A absOf aRoot hRoot P P' hpre ha hh]

/-- **U's log row is frozen once both roots' absorbs are logged.** -/
theorem uxLogG_stable {K : Type} [Field K] [Algebra GF K] {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA nH dA dH : ℕ) (pos : ι → ℕ) (rows : ℕ) (aRoot hRoot : Dig)
    (P P' : List (QB L × Dig)) (hpre : P <+: P') (ha : ∃ e ∈ P, absOf e.1 = some aRoot)
    (hh : ∃ e ∈ P, absOf e.1 = some hRoot) :
    uxLogG cxr A absOf U nA nH dA dH pos rows P' aRoot hRoot = uxLogG cxr A absOf U nA nH dA dH pos rows P aRoot hRoot := by
  unfold uxLogG
  rw [cutsL_stable A absOf aRoot hRoot P P' hpre ha hh]

/-- **The bind's log-read data** (`FirstData.datLog` at the extractor `cxr`). -/
noncomputable def datLogG {K μ Qc Sx : Type} [Field K] [Algebra GF K] [Fintype μ] [Fintype Qc] {kr h : ℕ}
    {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (nA nH dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ)
    (rows : ℕ) (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig)
    (P : List (QB L × Dig)) (x : Sx) : ZK60.B6b.BindData K (Fin (2 ^ h)) μ Qc kr :=
  match aR x, hR x with
  | some a, some r => ⟨Cf x, vf x, vxLogG cxr A absOf nA nH dA dH pos kr rows P a r⟩
  | _, _ => ⟨Cf x, vf x, fun _ _ => 0⟩

/-- **U's row read from the log at the statement's roots** (`FirstData.uLog` at the extractor `cxr`). -/
noncomputable def uLogG {K Sx : Type} [Field K] [Algebra GF K] {h : ℕ} {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (U : K) (nA nH dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ) (rows : ℕ)
    (aR hR : Sx → Option Dig) (P : List (QB L × Dig)) (x : Sx) : Fin (2 ^ h) → K :=
  match aR x, hR x with
  | some a, some r => uxLogG cxr A absOf U nA nH dA dH pos rows P a r
  | _, _ => fun _ => 0

/-- **`hdat` from the roots' absorption** (`FirstData.hdat_of_roots` at the extractor `cxr`). -/
theorem hdat_of_rootsG {K μ Qc Sx It' : Type} [Field K] [Algebra GF K] [Fintype μ] [Fintype Qc] {kr h : ℕ}
    {γ : Type} (A : OC (QB L) Dig γ) (absOf : QB L → Option Dig) (U : K) (nA nH dA dH : ℕ) (pos : Fin (2 ^ h) → ℕ)
    (rows : ℕ) (Cf : Sx → Qc → (Fin kr → Bool) → μ → K) (vf : Sx → Qc → K) (aR hR : Sx → Option Dig)
    (C : ChainEnc It' (QB L) Dig) (toT : It' → TItem) (S : Steps It') (s a₁ : ℕ)
    (xOf₁ : List (TItem × Dig) → Sx)
    (hroot : ∀ (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It' × Dig)) (qs : List (QB L)),
      C.Chain H τ qs → s ≤ τ.length → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        ∀ Lr, JFam toT S τ Lr → ∀ a r, aR (xOf₁ (Lr.take a₁)) = some a → hR (xOf₁ (Lr.take a₁)) = some r →
          (∃ e ∈ P, absOf e.1 = some a) ∧ (∃ e ∈ P, absOf e.1 = some r)) :
    JFamEq C toT S s (fun P Lr =>
      (datLogG cxr A absOf nA nH dA dH pos rows Cf vf aR hR P (xOf₁ (Lr.take a₁)),
        uLogG cxr A absOf U nA nH dA dH pos rows aR hR P (xOf₁ (Lr.take a₁)))) := by
  intro H P P' τ qs hc hl hq hpre hans Lr hLr
  have hroot' := hroot H P P' τ qs hc hl hq hpre hans Lr hLr
  simp only [datLogG, uLogG]
  rcases hA : aR (xOf₁ (Lr.take a₁)) with _ | a <;> rcases hH : hR (xOf₁ (Lr.take a₁)) with _ | r
  · rfl
  · rfl
  · rfl
  · obtain ⟨ha, hh⟩ := hroot' a r hA hH
    simp only
    rw [vxLogG_stable cxr A absOf nA nH dA dH pos kr rows a r P P' hpre ha hh,
      uxLogG_stable cxr A absOf U nA nH dA dH pos rows a r P P' hpre ha hh]

/-- **On the actual run the log table is the table at the run's cuts and roots** (`JTower.vxLog_run` at the
extractor `cxr`). -/
theorem vxLogG_run {K : Type} [Field K] [Algebra GF K] (nA nH dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {α : Type} (A : OC (QB L) Dig (α × Core)) (G : QB L → Dig)
    (R : List (QB L × Dig)) :
    vxLogG (K := K) cxr A (absDigC (chainEncB key domain hs L hL)) nA nH dA dH pos kr rows ((A.runLog G).2 ++ R)
        (A.run G).2.aRoot (A.run G).2.hRoot
      = VxJG cxr nA nH dA dH pos kr rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2) := by
  unfold vxLogG cutsL
  rw [proverLog_runLog]
  exact vxJG_congr cxr nA nH dA dH pos kr rows _ _ _ _ (cutsOf_a key domain hs hL A G).symm
    (cutsOf_h key domain hs hL A G).symm rfl rfl

end Log

/-! ## 3. S's extractor and the authenticated columns -/

section S

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type}

/-- **S's per-role extractor**: the tag-checked salted extraction under role `ro`'s tag (`SWExt.cxS`). -/
noncomputable def cxSR : Role → ColEx L := fun ro => cxS (tags ro) L h64

/-- **S's extractor at a digest's bytes is `CenXSJ.colXS`'s words.** -/
theorem cxSR_eq (ro : Role) (d nw : ℕ) (hr : 32 + 8 * nw ≤ L) (cut : List (QB L × Dig)) (r : Dig) (j : ℕ) :
    cxSR tags L h64 ro d nw cut (some r.toList) j = ((colXS tags L h64 ro d nw hr cut r j).map Subtype.val).getD [] := by
  have hb : (some r.toList).bind digOf? = some r := by
    show digOf? r.toList = some r
    exact digOf?_toList r
  simp only [cxSR, cxS, hr, ↓reduceDIte, hb, colXS, Option.map_map]
  rfl

variable {α β : Type}

/-- **Outside `XEvR`, S's extractor returns the accepted column's words** at the prover's log cut at the root under
`absOf`, on any log extending the run's. -/
theorem cxSR_of_auth (absOf : QB L → Option Dig) (ro : Role) (A : OC (QB L) Dig α) (rr : α → Dig)
    (V : α → OC (QB L) Dig β) (G : QB L → Dig) (s : Shp) (hs : s.role = ro) (hr : 32 + 8 * s.lanes ≤ L)
    (hX : ¬ XEvR tags L h64 absOf ro s.lanes hr A rr V G) (Rl : List (QB L × Dig)) (pos : ℕ) (c : Col)
    (h : authenticateR lrV2 (liftH G) tags s (rr (A.run G)) pos c = true)
    (hq : ∀ hc : c.words.length = s.lanes,
      ∀ v ∈ (encS tags L h64 ro s.lanes hr).openQs G pos ⟨⟨c.words, hc⟩, c.salt, c.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    cxSR tags L h64 ro s.codeLog s.lanes (cutAt absOf (rr (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl)))
      (some (rr (A.run G)).toList) pos = c.words := by
  rw [cxSR_eq tags L h64 ro _ _ hr, colXR_of_auth tags L h64 absOf ro A rr V G s hs hr hX Rl pos c h hq]
  rfl

/-- **At an accepted position S's column is the accepted columns' words**, A's then H's, on the prover's log cut at
the prover's roots, on any log extending the run's. -/
theorem wXSR_of_auth (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rA rH : α → Dig) (V : α → OC (QB L) Dig β)
    (G : QB L → Dig) (sA sH : Shp) (hra : sA.role = .a) (hrh : sH.role = .h) (hLa : 32 + 8 * sA.lanes ≤ L)
    (hLh : 32 + 8 * sH.lanes ≤ L) (hXA : ¬ XEvR tags L h64 absOf .a sA.lanes hLa A rA V G)
    (hXH : ¬ XEvR tags L h64 absOf .h sH.lanes hLh A rH V G) (Rl : List (QB L × Dig)) (pos : ι → ℕ) (j : ι)
    (cA cH : Col) (hauA : authenticateR lrV2 (liftH G) tags sA (rA (A.run G)) (pos j) cA = true)
    (hauH : authenticateR lrV2 (liftH G) tags sH (rH (A.run G)) (pos j) cH = true)
    (hqA : ∀ hc : cA.words.length = sA.lanes,
      ∀ v ∈ (encS tags L h64 .a sA.lanes hLa).openQs G (pos j) ⟨⟨cA.words, hc⟩, cA.salt, cA.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ hc : cH.words.length = sH.lanes,
      ∀ v ∈ (encS tags L h64 .h sH.lanes hLh).openQs G (pos j) ⟨⟨cH.words, hc⟩, cH.salt, cH.path⟩,
        v ∈ OC.queries G (A.bind V)) :
    wXG (cxSR tags L h64) sA.lanes sH.lanes sA.codeLog sH.codeLog pos
      (cutsL A absOf ((A.runLog G).2 ++ Rl) (rA (A.run G)) (rH (A.run G))) (rootsL (rA (A.run G)) (rH (A.run G))) j
      = cA.words ++ cH.words := by
  have ha := cxSR_of_auth tags L h64 absOf .a A rA V G sA hra hLa hXA Rl (pos j) cA hauA hqA
  have hh := cxSR_of_auth tags L h64 absOf .h A rH V G sH hrh hLh hXH Rl (pos j) cH hauH hqH
  have hlen : cA.words.length = sA.lanes := (authenticateR_opensS tags L h64 G sA _ (pos j) cA hLa hauA).1
  show wAHG sA.lanes (cxSR tags L h64 .a sA.codeLog sA.lanes
      (cutAt absOf (rA (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (some (rA (A.run G)).toList) (pos j))
    (cxSR tags L h64 .h sH.codeLog sH.lanes
      (cutAt absOf (rH (A.run G)) (proverLog A ((A.runLog G).2 ++ Rl))) (some (rH (A.run G)).toList) (pos j)) = _
  rw [ha, hh]
  show (cA.words ++ List.replicate sA.lanes Fp.zero).take sA.lanes ++ cH.words = _
  rw [List.take_left' hlen]

/-- **The code's column read is the model's folded value of S's log table**: at an accepted position (outside S's
A/H extraction events), `srcCol` of the accepted A then H words gives `folded ρ (vxLogG (cxSR ..) ..) j` and U's
value `uxLogG (cxSR ..) .. j`, at the prover's roots, on any log extending the run's. -/
theorem vxSR_folded_of_auth {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    [Fintype ι] {μ ν : Type} [Fintype μ] (point : List Fp2) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ)
    (W : (Fin point.length → Bool) → μ → K) (uw : (μ → K) → ℕ → K) (src upart : (ν → K) → μ → K)
    (hp : ∀ x ∈ point, x.Canon) (rows : ℕ) (hrows : rows ≤ 2 ^ point.length)
    (absOf : QB L → Option Dig) (A : OC (QB L) Dig α) (rA rH : α → Dig) (V : α → OC (QB L) Dig β)
    (G : QB L → Dig) (sA sH : Shp) (hra : sA.role = .a) (hrh : sH.role = .h) (hLa : 32 + 8 * sA.lanes ≤ L)
    (hLh : 32 + 8 * sH.lanes ≤ L) (hXA : ¬ XEvR tags L h64 absOf .a sA.lanes hLa A rA V G)
    (hXH : ¬ XEvR tags L h64 absOf .h sH.lanes hLh A rH V G) (Rl : List (QB L × Dig)) (pos : ι → ℕ) (j : ι)
    (cA cH : Col) (hauA : authenticateR lrV2 (liftH G) tags sA (rA (A.run G)) (pos j) cA = true)
    (hauH : authenticateR lrV2 (liftH G) tags sH (rH (A.run G)) (pos j) cH = true)
    (hqA : ∀ hc : cA.words.length = sA.lanes,
      ∀ v ∈ (encS tags L h64 .a sA.lanes hLa).openQs G (pos j) ⟨⟨cA.words, hc⟩, cA.salt, cA.path⟩,
        v ∈ OC.queries G (A.bind V))
    (hqH : ∀ hc : cH.words.length = sH.lanes,
      ∀ v ∈ (encS tags L h64 .h sH.lanes hLh).openQs G (pos j) ⟨⟨cH.words, hc⟩, cH.salt, cH.path⟩,
        v ∈ OC.queries G (A.bind V))
    (fs u : Fp2) (hcol : srcCol ((List.range rows).map (eqW point)) rows (cA.words ++ cH.words) = some (fs, u)) :
    fs.toK U = (ZK60.B6b.binLaterRung enc e point.length W uw src upart).folded
        (fun n => (point.getD n Fp2.zero).toK U)
        (vxLogG (cxSR tags L h64) A absOf sA.lanes sH.lanes sA.codeLog sH.codeLog pos point.length rows
          ((A.runLog G).2 ++ Rl) (rA (A.run G)) (rH (A.run G))) j
      ∧ u.toK U = uxLogG (cxSR tags L h64) A absOf U sA.lanes sH.lanes sA.codeLog sH.codeLog pos rows
          ((A.runLog G).2 ++ Rl) (rA (A.run G)) (rH (A.run G)) j := by
  rw [← wXSR_of_auth tags L h64 absOf A rA rH V G sA sH hra hrh hLa hLh hXA hXH Rl pos j cA cH hauA hauH hqA hqH]
    at hcol
  exact ZK60.B6b.TowerExec.srcCol_folded_tab U hU point enc e W uw src upart hp rows hrows _ j fs u hcol

end S

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Failure control**: on the empty log S's extractor reads nothing, so the S column's rows at or past `nA` read
zero (H's part is empty and A's is all padding): the tables are read from the log. -/
theorem wXG_nil_ge (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {ι : Type} (nA nH dA dH : ℕ) (pos : ι → ℕ)
    (rt : RootsO) (j : ι) (r : ℕ) :
    (wXG (cxSR tags L h64) nA nH dA dH pos ([], [], []) rt j).getD r Fp.zero = Fp.zero := by
  have ha : cxSR tags L h64 .a dA nA [] rt.1 (pos j) = [] := SWExt.cxS_nil (tags .a) L h64 dA nA rt.1 (pos j)
  have hh : cxSR tags L h64 .h dH nH [] rt.2.2 (pos j) = [] := SWExt.cxS_nil (tags .h) L h64 dH nH rt.2.2 (pos j)
  show (wAHG nA (cxSR tags L h64 .a dA nA [] rt.1 (pos j)) (cxSR tags L h64 .h dH nH [] rt.2.2 (pos j))).getD r
    Fp.zero = Fp.zero
  rw [ha, hh]
  simp only [wAHG, List.nil_append, List.append_nil, List.take_replicate, Nat.min_self, List.getD_eq_getElem?_getD]
  by_cases hr : r < nA
  · simp [hr]
  · simp [hr]

/-- The component's non-vacuity (gate convention), at `L = 2^20`: `SWExt`'s fixture (S's extractor `cxS`, here
`cxSR` at any role's tag, returns an opening's column logged in order, `cxS_two`; on the empty log it reads nothing,
`cxS_nil`) with this module's column order (`wAHG` puts A's one word, padded to two lanes, before H's) and failure
control `wXG_nil_ge` (on the empty log S's column reads zero past A's lanes). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := SWExt.nonVacuitySpec.Fixture
  premises x := SWExt.nonVacuitySpec.premises x
  honestAccepts x := SWExt.nonVacuitySpec.honestAccepts x
    ∧ wAHG 2 [Fp.one] [Fp.one] = [Fp.one, Fp.zero, Fp.one]
    ∧ ∀ (tags : Role → MTag) (h64 : 64 ≤ 2 ^ 20) (r : ℕ),
      (wXG (cxSR tags (2 ^ 20) h64) 1 1 0 0 (fun _ : Unit => 0) ([], [], []) (none, none, none) ()).getD r Fp.zero
        = Fp.zero

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := SWExt.nonVacuity
  exact ⟨x, h1, h2, rfl, fun tags h64 r => wXG_nil_ge tags (2 ^ 20) h64 1 1 0 0 (fun _ : Unit => 0) _ () r⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX
