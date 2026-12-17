/-
Profile J v2 (D109) at the salted leaf: **the opening verifier's acceptance, generic in the leaf rule.**

The far case's cover reads an accepted opening through L10's `PcsOk` (`pcsVerify_ok_iff`), whose column check
hashes the v1 leaf. At S every opening verifier is `LeafRuleExec.pcsVerifyR lr` (`pcsAtR`, `incVAtR`). This file
restates that layer once, generic in a `LeafRule`, with the proofs of the originals:

* `ColOkL`, `PcsOkL` (`ColOk`, `PcsOk` with the leaf `colLeafR lr`); **`pcsVerifyR_ok_iff`**: `pcsVerifyR lr`
  accepts EXACTLY when `PcsOkL lr` holds (`colsCheckR_none_iff`);
* `pcsOkL_named`, `opening_columns_KL`, **`pcsOkL_groupsAccept`**, `pcsOkL_groupsAccept'` (the field link: none of
  them reads the leaf beyond carrying it);
* `RtPcsL` (`RtPcs` at `PcsOkL lr`), `RtPcsL.tr`; **`rcPcsAtR`**: `pcsAtR lr` is an `RtPcsL lr`.

`PcsOkL lrV1` is `PcsOk` up to `colLeafR lrV1 = saltLeaf ∘ colDigest` (`pcsOkL_v1`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy oracle, a one-leaf tree's column passes the v2 column check
and so meets `ColOkL lrV2` (`fx_colOk`, through `colsCheckR_none_iff`); control: at another root it fails
(`fx_colOk_bad`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec
import ZK60Formal.LinkW16GlueW16
import ZK60Formal.RunTrParts
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. Acceptance -/

section Verify

variable (lr : LeafRule) (H : HIn → Dig) (tag : MTag)

theorem colsCheckR_cons (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (j : ℕ)
    (col : List Fp) (salt : Dig) (path : List Dig) (cs : List OCol) (wj : ℕ) (ws : List ℕ) :
    colsCheckR lr H tag root rows rhos evAt ((j, col, salt, path) :: cs) (wj :: ws)
      = if j ≠ wj then some (.colIndex j wj)
        else if col.length ≠ rows then some .colLen
        else if verifyPath H tag root j (colLeafR lr H tag col salt) path = false then some (.merkle j)
        else match firstBad col 0 rhos (evAt j) with
          | some g => some (.colVec j g)
          | none => colsCheckR lr H tag root rows rhos evAt cs ws := rfl


def ColOkL (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2) (c : OCol) (wj : ℕ) : Prop :=
  c.1 = wj ∧ c.2.1.length = rows
    ∧ verifyPath H tag root c.1 (colLeafR lr H tag c.2.1 c.2.2.1) c.2.2.2 = true
    ∧ ∀ g, g < rhos.length → dotB (rhos.getD g []) c.2.1 = (evAt c.1).getD g Fp2.zero

theorem colsCheckR_none_iff (root : Dig) (rows : ℕ) (rhos : List (List Fp2)) (evAt : ℕ → List Fp2)
    (hev : ∀ j, (evAt j).length = rhos.length) :
    ∀ (cs : List OCol) (ws : List ℕ), cs.length = ws.length →
      (colsCheckR lr H tag root rows rhos evAt cs ws = none
        ↔ ∀ k, k < cs.length → ColOkL lr H tag root rows rhos evAt (cs.getD k (0, [], zeroDig, [])) (ws.getD k 0))
  | [], [], _ => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | (j, col, salt, path) :: cs, wj :: ws, h => by
    have ih := colsCheckR_none_iff root rows rhos evAt hev cs ws (by simpa using h)
    have hfb := firstBad_none_iff col 0 rhos (evAt j) (hev j).symm
    rw [colsCheckR_cons]
    by_cases ha : j = wj
    · by_cases hb : col.length = rows
      · by_cases hc : verifyPath H tag root j (colLeafR lr H tag col salt) path = true
        · rw [ite_eq_right (not_not.mpr ha), ite_eq_right (not_not.mpr hb), ite_eq_right (by simp [hc])]
          cases hf : firstBad col 0 rhos (evAt j) with
          | some g =>
            simp only [reduceCtorEq, false_iff, not_forall]
            refine ⟨0, by simp, fun h0 => ?_⟩
            have := hfb.mpr (by simpa [ColOkL] using h0.2.2.2)
            rw [hf] at this
            exact absurd this (by simp)
          | none =>
            simp only
            rw [ih]
            constructor
            · intro hall k hk
              rcases k with _ | k
              · simpa [ColOkL] using ⟨ha, hb, hc, hfb.mp hf⟩
              · simpa using hall k (by simpa using hk)
            · intro hall k hk
              simpa using hall (k + 1) (by simpa using hk)
        · rw [ite_eq_right (not_not.mpr ha), ite_eq_right (not_not.mpr hb), ite_eq_left (by simpa using hc)]
          simp only [reduceCtorEq, false_iff, not_forall]
          exact ⟨0, by simp, fun h0 => hc (by simpa [ColOkL] using h0.2.2.1)⟩
      · rw [ite_eq_right (not_not.mpr ha), ite_eq_left hb]
        simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨0, by simp, fun h0 => hb (by simpa [ColOkL] using h0.2.1)⟩
    · rw [ite_eq_left ha]
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, fun h0 => ha (by simpa [ColOkL] using h0.1)⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h



/-- **Everything `pcs::verify_zk_tagged` checks**, given the transcript `t` before the call: the conjunction
`pcsVerify_ok_iff` proves equal to acceptance. `t'` is the transcript after the call. -/
def PcsOkL (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig) (rows cmLogCols : ℕ)
    (claims : List ZClaim) (op : OpeningZk) (t t' : Tr) : Prop :=
  cmLogCols = prm.logCols ∧ prm.nQ ≤ prm.qPad
    ∧ (∀ c ∈ op.columns, c.2.2.2.length = Nat.log2 prm.nn)
    ∧ op.groupVecs.length = (groupZclaims claims rows prm.logCols).length
    ∧ (∀ g, g < op.groupVecs.length → (op.groupVecs.getD g []).length = prm.n + prm.qPad
        ∧ dotF ((op.groupVecs.getD g []).take prm.n) (((groupZclaims claims rows prm.logCols).map (·.1)).getD g [])
          = (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).2.1.getD g Fp2.zero)
    ∧ op.proxVec.length = prm.n + prm.qPad
    ∧ ∃ idx, ((absorbVecs H op.groupVecs (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).2.2).absorbFp2
          H pcsProxLabel op.proxVec).challengeIndices H prm.nQ prm.nn = some (idx, t')
      ∧ op.columns.length = idx.length
      ∧ ∀ k, k < op.columns.length →
          ColOkL lr H tag root rows (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).1
            (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec])) (op.columns.getD k (0, [], zeroDig, [])) (idx.getD k 0)

/-- **The executable opening verifier accepts EXACTLY when every check holds** (for every hash function), for an
encoder that returns one value per clear vector. -/
theorem pcsVerifyR_ok_iff (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (hev : ∀ x vs, (ev x vs).length = vs.length) (root : Dig) (rows cmLogCols : ℕ) (claims : List ZClaim)
    (op : OpeningZk) (t t' : Tr) :
    pcsVerifyR lr H tag prm pt ev root rows cmLogCols claims op t = .ok t'
      ↔ PcsOkL lr H tag prm pt ev root rows cmLogCols claims op t t' := by
  set groups := groupZclaims claims rows prm.logCols with hgroups
  set r := zkRhosAux H rows groups t with hr
  have hlen : r.1.length = groups.length + 1 ∧ r.2.1.length = groups.length := zkRhosAux_length H rows groups t
  unfold pcsVerifyR PcsOkL
  rw [← hgroups, ← hr]
  by_cases h1 : cmLogCols = prm.logCols
  swap
  · simp [h1]
  rw [ite_eq_right (not_not.mpr h1)]
  by_cases h2 : prm.qPad < prm.nQ
  · simp [h2]
  rw [ite_eq_right h2]
  cases hp : badPath (Nat.log2 prm.nn) op.columns with
  | some at_ =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ _ hall
    have := (badPath_none_iff _ _).mpr hall
    rw [hp] at this
    exact absurd this (by simp)
  | none =>
    have hpaths := (badPath_none_iff _ _).mp hp
    simp only
    by_cases h3 : op.groupVecs.length = groups.length
    swap
    · rw [ite_eq_left h3]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ _ _ h3'
      exact absurd h3' h3
    rw [ite_eq_right (not_not.mpr h3)]
    have hgc := groupCheck_none_iff prm.n prm.qPad 0 (groups.map (·.1)) r.2.1 op.groupVecs
      (by rw [List.length_map, h3]) (by rw [hlen.2, h3])
    cases hg : groupCheck prm.n prm.qPad 0 (groups.map (·.1)) r.2.1 op.groupVecs with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ _ _ _ hall
      have := hgc.mpr hall
      rw [hg] at this
      exact absurd this (by simp)
    | none =>
      have hall := hgc.mp hg
      simp only
      by_cases h4 : op.proxVec.length = prm.n + prm.qPad
      swap
      · rw [ite_eq_left h4]
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ _ _ _ _ h4'
        exact absurd h4' h4
      rw [ite_eq_right (not_not.mpr h4)]
      cases hi : ((absorbVecs H op.groupVecs r.2.2).absorbFp2 H pcsProxLabel op.proxVec).challengeIndices H
          prm.nQ prm.nn with
      | none =>
        simp only [reduceCtorEq, false_iff, not_and, not_exists]
        intro _ _ _ _ _ _ idx hidx
        exact absurd hidx (by simp)
      | some it =>
        obtain ⟨idx, t3⟩ := it
        simp only [Option.some.injEq, Prod.mk.injEq]
        by_cases h5 : op.columns.length = idx.length
        swap
        · rw [ite_eq_left h5]
          simp only [reduceCtorEq, false_iff, not_and, not_exists]
          intro _ _ _ _ _ _ idx' hidx h5'
          obtain ⟨rfl, -⟩ := hidx
          exact absurd h5' h5
        rw [ite_eq_right (not_not.mpr h5)]
        have hcc := colsCheckR_none_iff lr H tag root rows r.1 (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec]))
          (fun j => by rw [hev, List.length_append, h3, hlen.1]; rfl) op.columns idx h5
        cases hc : colsCheckR lr H tag root rows r.1 (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec])) op.columns idx with
        | some e =>
          simp only [reduceCtorEq, false_iff, not_and, not_exists]
          intro _ _ _ _ _ _ idx' hidx _ hall'
          obtain ⟨rfl, -⟩ := hidx
          have := hcc.mpr hall'
          rw [hc] at this
          exact absurd this (by simp)
        | none =>
          simp only [Except.ok.injEq]
          constructor
          · rintro rfl
            exact ⟨h1, not_lt.mp h2, hpaths, h3, hall, h4, idx, ⟨rfl, rfl⟩, h5, hcc.mp hc⟩
          · rintro ⟨-, -, -, -, -, -, idx', ⟨rfl, rfl⟩, -, -⟩
            rfl


/-- **`PcsOkL lrV1` is `PcsOk`.** -/
theorem pcsOkL_v1 (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (root : Dig)
    (rows cmLogCols : ℕ) (claims : List ZClaim) (op : OpeningZk) (t t' : Tr) :
    PcsOkL lrV1 H tag prm pt ev root rows cmLogCols claims op t t' ↔ PcsOk H tag prm pt ev root rows cmLogCols claims op t t' :=
  Iff.rfl

end Verify

/-! ## 2. The field link -/

section ColK

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **An accepted column's field equations** (`opening_columns_K` at `ColOkL lr`): at every combination `g`,
`Σ_i ρ_{g,i}·col_i = enc(v_g)(η)` in `K`. -/
theorem opening_columns_KL (hU : U ^ 2 = algebraMap GF K 7) {n : ℕ} (R : RowForm K n) (Q : ℕ) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (hspec : ColEncSpec U R Q pt ev) (rows : ℕ) (rhos : List (List Fp2))
    (vs : List (List Fp2)) (hvs : ∀ v ∈ vs, v.length = n + Q) (hrl : rhos.length = vs.length)
    (hrr : ∀ rho ∈ rhos, rho.length = rows) (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (root : Dig) (c : OCol) (wj : ℕ)
    (hok : ColOkL lr H tag root rows rhos (fun j => ev (pt j) vs) c wj) :
    ∀ g, g < vs.length →
      ∑ i : Fin rows, ((rhos.getD g []).getD i Fp2.zero).toK U * algebraMap GF K (c.2.1.getD i Fp.zero).toGF
        = encK U R Q (vs.getD g []) (algebraMap GF K (pt c.1).toGF) := by
  intro g hg
  obtain ⟨hl, hge⟩ := hspec c.1 vs hvs
  obtain ⟨hcan, hval⟩ := hge g hg
  rw [← hval]
  exact (colEq_iff_K U hU rows _ _ _ hcan (hrr _ (mem_of_getD_lt rhos g (by rw [hrl]; exact hg) [])) hok.2.1).mp
    (hok.2.2.2 g (by rw [hrl]; exact hg))

end ColK

section Accept

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7) (lr : LeafRule) (H : HIn → Dig)
  (tag : MTag)

include hU in
/-- **The regular opening's field link** (L22 §5 item 1). If L10's executable opening verifier's checks hold
(`PcsOk`, for any parameters, any column evaluator meeting `ColEncSpec` with the row form `R`), and the matrix `Ux`
agrees with the opened columns at the sampled indices, then `SoundGroups.lean`'s `GroupsAccept` holds for the encoder
`encLin`, the `OClaims` `oclOf` of the claims' groups (indexed by draw position), the clear vectors and proximity
vector read in `K`, the run's `λ`s and proximity weights (`challenge_fp2` of the `(λ, ρ)` run's digests), and the
sampled indices. -/
theorem pcsOkL_groupsAccept (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2) (lc Q N rows : ℕ)
    (hlc : prm.logCols = lc) (hQ : prm.qPad = Q) (hnn : isPow2 prm.nn = true) (hnQ : 0 < prm.nQ)
    (R : RowForm K (2 ^ lc)) (hspec : ColEncSpec U R Q pt ev) (root : Dig) (claims : List ZClaim) (op : OpeningZk)
    (t t' : Tr) (hok : PcsOkL lr H tag prm pt ev root rows lc claims op t t')
    (pts : Fin N → K) (hpts : ∀ j : Fin N, pts j = algebraMap GF K (pt j).toGF)
    (J : Fin prm.nQ → Fin N)
    (hJ : ∀ k : Fin prm.nQ, (J k : ℕ) = (idxOf prm.nn prm.nQ (sqDs H ((absorbVecs H op.groupVecs
      (zkRhosAux H rows (groupZclaims claims rows lc) t).2.2).absorbFp2 H pcsProxLabel op.proxVec)
        ((prm.nQ + 3) / 4))).getD k 0)
    (Ux : Fin rows → Fin N → K)
    (hUx : ∀ (k : Fin prm.nQ) (i : Fin rows),
      Ux i (J k) = algebraMap GF K (((op.columns.getD k (0, [], zeroDig, [])).2.1).getD i Fp.zero).toGF) :
    GroupsAccept (encLin (Q := Q) pts R) Ux
      (oclOf U rows lc Q (nMem (groupZclaims claims rows lc)) (groupZclaims claims rows lc)).rw
      (oclOf U rows lc Q (nMem (groupZclaims claims rows lc)) (groupZclaims claims rows lc)).cw
      (oclOf U rows lc Q (nMem (groupZclaims claims rows lc)) (groupZclaims claims rows lc)).grp
      (oclOf U rows lc Q (nMem (groupZclaims claims rows lc)) (groupZclaims claims rows lc)).val
      (fun g _ _ => vecK U (2 ^ lc + Q) (op.groupVecs.getD g []))
      (fun _ _ => vecK U (2 ^ lc + Q) op.proxVec)
      (fun p => chK U (sqDs H t (nMem (groupZclaims claims rows lc) + rows)) p)
      (fun i => chK U (sqDs H t (nMem (groupZclaims claims rows lc) + rows)) (nMem (groupZclaims claims rows lc) + i))
      J := by
  subst hlc hQ
  obtain ⟨-, -, -, h3, hgrp, h4, idx, hidx, h5, hcols⟩ := hok
  have hidx' := idx_length_of H prm hnn hnQ _ _ idx hidx
  have hm : ∀ g, g < (groupZclaims claims rows prm.logCols).length →
      ∀ m ∈ ((groupZclaims claims rows prm.logCols).getD g ([], [])).2, m.1.length = rows :=
    fun g hg => (groupZclaims_lens claims rows prm.logCols g hg).2
  have hZ := zkRhosAux_K U hU H rows (groupZclaims claims rows prm.logCols) t hm
  have hrl : (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).1.length
      = (op.groupVecs ++ [op.proxVec]).length := by
    rw [(zkRhosAux_length H rows _ t).1, List.length_append, h3, List.length_singleton]
  have hvs : ∀ v ∈ op.groupVecs ++ [op.proxVec], v.length = 2 ^ prm.logCols + prm.qPad := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hv
      have := (hgrp g hg).1
      rw [getD_eq_get _ _ _ hg] at this
      exact this
    · rw [List.mem_singleton] at hv
      subst hv
      exact h4
  have hlast := hZ.2.2
  have hrr : ∀ rho ∈ (zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).1, rho.length = rows := by
    intro rho hrho
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hrho
    have hg' : g < (groupZclaims claims rows prm.logCols).length + 1 := by
      rw [(zkRhosAux_length H rows _ t).1] at hg; exact hg
    rw [← getD_eq_get _ _ [] hg]
    by_cases hgl : g < (groupZclaims claims rows prm.logCols).length
    · exact (hZ.1 g hgl).1
    · have hge : g = (groupZclaims claims rows prm.logCols).length := by omega
      rw [hge, hlast, List.length_map, List.length_drop, sqDs_length]
      omega
  -- one opened column's field equations
  have hcol : ∀ (k : Fin prm.nQ) (g : ℕ), g < (op.groupVecs ++ [op.proxVec]).length →
      ∑ i : Fin rows, (((zkRhosAux H rows (groupZclaims claims rows prm.logCols) t).1.getD g []).getD i
          Fp2.zero).toK U * Ux i (J k)
        = encK U R prm.qPad ((op.groupVecs ++ [op.proxVec]).getD g []) (pts (J k)) := by
    intro k g hg
    have hk : (k : ℕ) < op.columns.length := by rw [h5, hidx'.2]; exact k.isLt
    have hc := hcols k hk
    have he := opening_columns_KL U hU R prm.qPad pt ev hspec rows _ (op.groupVecs ++ [op.proxVec]) hvs hrl hrr lr H tag
      root _ _ hc g hg
    have hj : (op.columns.getD k (0, [], zeroDig, [])).1 = (J k : ℕ) := by
      rw [hc.1, hJ k, ← hidx'.1]
    rw [hj, ← hpts] at he
    rw [← he]
    exact Finset.sum_congr rfl (fun i _ => by rw [hUx k i])
  refine ⟨?_, ?_, ?_⟩
  · -- the groups' claim checks
    rintro g ⟨p, rfl⟩
    have hg := oclOf_grp_lt U rows prm.logCols prm.qPad (groupZclaims claims rows prm.logCols) p
    have hgv : (oclOf U rows prm.logCols prm.qPad (nMem (groupZclaims claims rows prm.logCols))
        (groupZclaims claims rows prm.logCols)).grp p < op.groupVecs.length := by rw [h3]; exact hg
    rw [groupWant_oclOf U hU H rows prm.logCols prm.qPad _ t hm _ hg]
    have hc := (hgrp _ hgv).2
    rw [getD_map_lt' _ _ _ hg ([], []) []] at hc
    rw [← hc]
    have hvl := (hgrp _ hgv).1
    have hcl := (groupZclaims_lens claims rows prm.logCols _ hg).1
    rw [toK_dotF U hU _ _ (2 ^ prm.logCols) (by rw [List.length_take, hvl]; simp [PcsPrm.n]) hcl]
    show ∑ t : Fin (2 ^ prm.logCols + prm.qPad), vecK U (2 ^ prm.logCols + prm.qPad) _ t
        * cwK U prm.logCols prm.qPad _ t = _
    rw [sum_vecK_cwK]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [getD_take_lt _ _ _ (by simpa [PcsPrm.n] using Finset.mem_range.mp ht)]
  · -- the groups' column checks
    rintro g ⟨p, rfl⟩ k
    have hg := oclOf_grp_lt U rows prm.logCols prm.qPad (groupZclaims claims rows prm.logCols) p
    have hgl : (oclOf U rows prm.logCols prm.qPad (nMem (groupZclaims claims rows prm.logCols))
        (groupZclaims claims rows prm.logCols)).grp p < (op.groupVecs ++ [op.proxVec]).length := by
      rw [List.length_append, h3]; omega
    rw [encLin_vecK, comb_apply']
    have hcg := hcol k _ hgl
    rw [getD_append' _ _ _ _ (by rw [h3]; exact hg)] at hcg
    rw [← hcg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [groupWeights_oclOf U hU H rows prm.logCols prm.qPad _ t hm _ hg i]
  · -- the proximity column check
    intro k
    have hgl : (groupZclaims claims rows prm.logCols).length < (op.groupVecs ++ [op.proxVec]).length := by
      rw [List.length_append, h3]; simp
    rw [encLin_vecK, comb_apply']
    have hcg := hcol k _ hgl
    rw [getD_append_right' _ _ _ _ (le_of_eq h3), h3, Nat.sub_self, hlast] at hcg
    rw [show [op.proxVec].getD 0 [] = op.proxVec from rfl] at hcg
    rw [← hcg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    rw [getD_map_lt' _ _ _ (by rw [List.length_drop, sqDs_length]; have := i.isLt; omega) zeroDig, getD_drop]
    rfl

end Accept

section Named

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **`PcsOk` with the parameters' numbers named** (`Q` queries and pads, codeword length `N`, `m` index squeezes):
the path lengths, the group vectors' count and lengths, the proximity vector's length, the transcript after the index
draw, and each opened column's checks at the index the run's digests give. -/
theorem pcsOkL_named (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp) (ev : Fp → List (List Fp2) → List Fp2)
    (root : Dig) (rows lc : ℕ) (claims : List ZClaim) (op : OpeningZk) (t t' : Tr)
    (hok : PcsOkL lr H tag prm pt ev root rows lc claims op t t') (Q N m : ℕ) (hqp : prm.qPad = Q) (hnQ : prm.nQ = Q)
    (hnn : prm.nn = N) (hpow : isPow2 N = true) (hQ0 : 0 < Q) (hm : (Q + 3) / 4 = m) :
    (∀ c ∈ op.columns, c.2.2.2.length = Nat.log2 N)
      ∧ op.groupVecs.length = (groupZclaims claims rows lc).length
      ∧ (∀ g, g < op.groupVecs.length → (op.groupVecs.getD g []).length = 2 ^ lc + Q)
      ∧ op.proxVec.length = 2 ^ lc + Q
      ∧ t' = runOps H ((absorbVecs H op.groupVecs (zkRhosAux H rows (groupZclaims claims rows lc) t).2.2).absorbFp2 H
          pcsProxLabel op.proxVec) (List.replicate m Op.squeeze)
      ∧ op.columns.length = Q
      ∧ ∀ k, k < Q → ColOkL lr H tag root rows (zkRhosAux H rows (groupZclaims claims rows lc) t).1
          (fun j => ev (pt j) (op.groupVecs ++ [op.proxVec])) (op.columns.getD k (0, [], zeroDig, []))
          ((idxOf N Q (sqDs H ((absorbVecs H op.groupVecs
            (zkRhosAux H rows (groupZclaims claims rows lc) t).2.2).absorbFp2 H pcsProxLabel op.proxVec) m)).getD k 0) := by
  obtain ⟨h1, -, h3, h4, hgrp, h5, idx, hidx, hlen, hcols⟩ := hok
  subst h1 hqp hnn hm
  rw [hnQ, challengeIndices_sqDs H prm.qPad prm.nn _ hpow hQ0] at hidx
  simp only [Option.some.injEq, Prod.mk.injEq] at hidx
  obtain ⟨hi1, hi2⟩ := hidx
  have hl : op.columns.length = prm.qPad := by
    rw [hlen, ← hi1, idxOf_length, sqDs_length]
    omega
  refine ⟨h3, h4, fun g hg => (hgrp g hg).1, h5, hi2.symm, hl, fun k hk => ?_⟩
  rw [hi1]
  exact hcols k (by rw [hl]; exact hk)

include hU in
/-- `pcsOk_groupsAccept` with the claims' count, the queries' count and the index squeezes named. -/
theorem pcsOkL_groupsAccept' (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (prm : PcsPrm) (pt : ℕ → Fp)
    (ev : Fp → List (List Fp2) → List Fp2) (lc Q N rows m : ℕ) (hlc : prm.logCols = lc) (hQ : prm.qPad = Q)
    (hnQ : prm.nQ = Q) (hm : (Q + 3) / 4 = m) (hpow : isPow2 prm.nn = true) (hQ0 : 0 < Q) (R : RowForm K (2 ^ lc))
    (hspec : ColEncSpec U R Q pt ev) (root : Dig) (claims : List ZClaim) (op : OpeningZk) (t t' : Tr)
    (hok : PcsOkL lr H tag prm pt ev root rows lc claims op t t') (pts : Fin N → K)
    (hpts : ∀ j : Fin N, pts j = algebraMap GF K (pt j).toGF) (J : Fin Q → Fin N)
    (hJ : ∀ k : Fin Q, (J k : ℕ) = (idxOf prm.nn Q (sqDs H ((absorbVecs H op.groupVecs
      (zkRhosAux H rows (groupZclaims claims rows lc) t).2.2).absorbFp2 H pcsProxLabel op.proxVec) m)).getD k 0)
    (Ux : Fin rows → Fin N → K)
    (hUx : ∀ (k : Fin Q) (i : Fin rows),
      Ux i (J k) = algebraMap GF K (((op.columns.getD k (0, [], zeroDig, [])).2.1).getD i Fp.zero).toGF)
    (nC : ℕ) (hnC : nMem (groupZclaims claims rows lc) = nC) :
    GroupsAccept (encLin (Q := Q) pts R) Ux
      (oclOf U rows lc Q nC (groupZclaims claims rows lc)).rw (oclOf U rows lc Q nC (groupZclaims claims rows lc)).cw
      (oclOf U rows lc Q nC (groupZclaims claims rows lc)).grp (oclOf U rows lc Q nC (groupZclaims claims rows lc)).val
      (fun g _ _ => vecK U (2 ^ lc + Q) (op.groupVecs.getD g [])) (fun _ _ => vecK U (2 ^ lc + Q) op.proxVec)
      (fun p => chK U (sqDs H t (nC + rows)) p) (fun i => chK U (sqDs H t (nC + rows)) (nC + i)) J := by
  subst hnC hnQ hm
  exact pcsOkL_groupsAccept U hU lr H tag prm pt ev lc prm.nQ N rows hlc hQ hpow hQ0 R hspec root claims op t t' hok pts hpts
    J hJ Ux hUx


end Named

/-! ## 3. The scheduled opening -/

section Sched

variable (lr : LeafRule)

/-- **A regular opening's verifier with its parameters** (indexed by `ι`: the statement, for the boundary opening): it
accepts only when L10's `PcsOk` holds, at parameters with `Q` queries and pads, codeword length `N` (a power of two),
`m` index squeezes, and vectors of at most `2^15` words. -/
structure RtPcsL {ι : Type}
    (V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr) where
  tag : MTag
  prm : PcsPrm
  pt : ℕ → Fp
  ev : Fp → List (List Fp2) → List Fp2
  rows : ℕ
  lc : ℕ
  Q : ℕ
  N : ℕ
  m : ℕ
  hok : ∀ (i : ι) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t t' : Tr),
    V i H root cl o t = .ok t' → PcsOkL lr H tag prm pt ev root rows lc (cl.map toZClaim) (toOZ o) t t'
  hqp : prm.qPad = Q
  hnQ : prm.nQ = Q
  hnn : prm.nn = N
  hpow : isPow2 N = true
  hQ0 : 0 < Q
  hm : (Q + 3) / 4 = m
  hv15 : 2 ^ lc + Q ≤ 2 ^ 15

variable {lr} in
/-- **An accepted opening moves the transcript by its steps**: the batching run of `claims + rows` squeezes, the group
vectors, the proximity vector, the `m` index squeezes; its vectors have at most `2^15` words. -/
theorem RtPcsL.tr {ι : Type} {V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr}
    (p : RtPcsL lr V) (i : ι) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t t' : Tr)
    (h : V i H root cl o t = .ok t') (nC : ℕ) (hnC : cl.length = nC) :
    t' = runOps H t (stpsOps (pcsStps (nC + p.rows) p.m o))
      ∧ (∀ v ∈ o.groupVecs, v.length ≤ 2 ^ 15) ∧ o.proxVec.length ≤ 2 ^ 15 := by
  have hok := p.hok i H root cl o t t' h
  have hn : nMem (groupZclaims (cl.map toZClaim) p.rows p.lc) = nC := by
    unfold nMem
    rw [groupZclaims_count, List.length_map, hnC]
  obtain ⟨-, -, hgv, hpv, htr, -, -⟩ := pcsOkL_named lr H p.tag p.prm p.pt p.ev root p.rows p.lc _ _ t t' hok p.Q p.N p.m
    p.hqp p.hnQ p.hnn p.hpow p.hQ0 p.hm
  rw [pcs_tr_after H p.rows nC p.m _ hn] at htr
  have h15 := p.hv15
  refine ⟨htr, fun v hv => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hv
    have e : (o.groupVecs.getD g []).length = 2 ^ p.lc + p.Q := hgv g hg
    rw [getD_eq_get _ _ _ hg] at e
    rw [e]
    exact h15
  · have e : o.proxVec.length = 2 ^ p.lc + p.Q := hpv
    rw [e]
    exact h15


/-- **`pcsAtR lr` is an `RtPcsL lr`** (`rcPcsAt`'s twin). -/
def rcPcsAtR {ι : Type} (V : ι → (HIn → Dig) → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)
    (tag : MTag) (logN lr' q rows : ℕ)
    (hV : ∀ (i : ι) (H : HIn → Dig) (root : Dig) (cl : List Block.ZClaim) (o : Block.OpeningZk) (t : Tr),
      V i H root cl o t = pcsAtR lr tag logN lr' q H root rows cl o t)
    (hq : 0 < q) (h15 : 2 ^ logN + q ≤ 2 ^ 15) : RtPcsL lr V where
  tag := tag
  prm := ⟨logN, 2 ^ lr', q, q⟩
  pt := cosetPt (rootFp (logN + lr'))
  ev := colEncLag (rootFp logN) (2 ^ logN) q
  rows := rows
  lc := logN
  Q := q
  N := 2 ^ logN * 2 ^ lr'
  m := (q + 3) / 4
  hok := fun i H root cl o t t' h => by
    rw [hV, pcsAtR, mapErr_ok] at h
    exact (pcsVerifyR_ok_iff lr H tag _ _ _ (fun _ vs => by simp [colEncLag]) root rows logN _ _ t t').mp h
  hqp := rfl
  hnQ := rfl
  hnn := rfl
  hpow := by
    show isPow2 (2 ^ logN * 2 ^ lr') = true
    rw [← pow_add]
    exact HonestOpen.isPow2_two_pow _
  hQ0 := hq
  hm := rfl
  hv15 := h15

end Sched

/-! ## 4. Non-vacuity -/

/-- The fixture's column: index `0`, one zero value, salt `toyDig 1`, a depth-`0` path. -/
def pcsFxCol : OCol := (0, [Fp.zero], toyDig 1, [])

/-- The fixture's root: the column's v2 leaf (a one-leaf tree). -/
def pcsFxRoot : Dig := colLeafR lrV2 toyH MTag.legacy [Fp.zero] (toyDig 1)

/-- **Fixture**: the one-leaf tree's column passes the v2 column check, so it meets `ColOkL lrV2`. -/
theorem fx_colOk : ColOkL lrV2 toyH MTag.legacy pcsFxRoot 1 [] (fun _ => []) pcsFxCol 0 := by
  have h : colsCheckR lrV2 toyH MTag.legacy pcsFxRoot 1 [] (fun _ => []) [pcsFxCol] [0] = none := by decide +kernel
  exact (colsCheckR_none_iff lrV2 toyH MTag.legacy pcsFxRoot 1 [] (fun _ => []) (fun _ => rfl) [pcsFxCol] [0] rfl).mp h 0
    (by decide)

/-- **Control**: at the root `toyDig 0` the same column fails the check (its v2 leaf is not `toyDig 0`). -/
theorem fx_colOk_bad : ¬ ColOkL lrV2 toyH MTag.legacy (toyDig 0) 1 [] (fun _ => []) pcsFxCol 0 := by
  intro h
  have h3 := h.2.2.1
  revert h3
  decide +kernel

/-- Non-vacuity: premise = the root is the fixture column's v2 leaf; then the column meets `ColOkL lrV2` (control:
`fx_colOk_bad`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises r := r = pcsFxRoot
  honestAccepts r := ColOkL lrV2 toyH MTag.legacy r 1 [] (fun _ => []) pcsFxCol 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨pcsFxRoot, rfl, fx_colOk⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.PcsOkLJ
