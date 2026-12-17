/-
Profile J v2 (D109), the J7 bundle at S, ruling J7b-3 (a), the `M` window core, part 1: **`M`'s accepted check read
in `K` and `M` alive at the end of the chain, at every leaf rule.**

L22's `Link.maskOk_mFinal` and `Link.mask_subSt_of_ok` read `M`'s acceptance as v1's `MaskOk` (two-query leaf). Their
proofs never read the column's Merkle path check (only its index, length, product and proximity checks), so they hold
for `RtIncLJ.MaskOkL lr` at every leaf rule `lr` (S: `maskFieldR lrV2 tag 23`, `SBPar.jPkR_hPm`). The proofs are v1's,
with `MColOk` read as `MColOkL lr`.

* **`maskOkL_mFinal`** (twin of `Link.maskOk_mFinal`), **`maskL_subSt_of_ok`** (twin of `Link.mask_subSt_of_ok`),
  `maskL_subSt_of_ok'` (the functional count named, twin of `Link.mask_subSt_of_ok'`);
* `maskOkL_of_field`: an accepted `maskFieldR lr tag S` gives `MaskOkL lr` (`RtIncLJ.w16r2MCheckR_ok_iff`).

v1: `maskFieldR lrV1 = maskField` (`LeafRuleV1Eq.maskFieldR_eqV1`), so the v1 instance is the original statement.
No premise carries a conclusion; no probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RtIncLJ`'s (the contract built at `incVAtR lrV2` has W16R2's claim
counts; failure control at `q = 0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.LinkW16MaskChain
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMk

open ZK60.Sound ZK60.Exec ZK60.Exec.Link
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MColOkL MaskOkL w16r2MCheckR_ok_iff)
open scoped ENNReal
open Polynomial

section MField

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7) (lr : LeafRule)

include hU in
/-- **`M`'s executable check at leaf rule `lr`, read in `K`, is `MFinal`** (twin of `Link.maskOk_mFinal`; the
column's path check is not read). -/
theorem maskOkL_mFinal (H : HIn → Dig) (tag : MTag) (root : Dig) (S : ℕ) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (hcan : Block.MaskCanon mo) (t t' : Tr)
    (hok : MaskOkL lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t t') (idx : List ℕ)
    (hidx : ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
      maskProxLabel mo.prox).challengeIndices H mQ mDom = some (idx, t'))
    (hJ : ∀ k : Fin mQ, idx.getD k 0 < 2 ^ 12) (cols : Fin (2 ^ 12) → List Fp)
    (hcols : ∀ k : Fin mQ, cols ⟨idx.getD k 0, hJ k⟩ = (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col) :
    MFinal (mEtaE (K := K)) (mOmega (K := K)) 1023 (mDataOf U S fs.length fs cols) ((t.challengeFp2 H).1.toK U)
      (some (coefPoly (vecK U 1024 mo.q)))
      (fun i => (((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).1).getD i
        Fp2.zero).toK U)
      (some (coefPoly (vecK U 1024 mo.prox))) (fun k : Fin mQ => (⟨idx.getD k 0, hJ k⟩ : Fin (2 ^ 12))) := by
  obtain ⟨hq, hsum, hp, idx', hidx', hlen, hcolok⟩ := hok
  have hii : idx = idx' := by
    have h2 := hidx.symm.trans hidx'
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
    exact h2
  subst hii
  have hfold := cw_fold_spec U hU (t.challengeFp2 H).1 (fs.map toMF) _ Fp2.zero (t.challengeFp2 H).1
    (zeros_shape S mMsg) Fp2.canon_zero
  have hws : WShape S mMsg (combinedWeights S (fs.map toMF) (t.challengeFp2 H).1).1 := hfold.1
  have hvc : (combinedWeights S (fs.map toMF) (t.challengeFp2 H).1).2.Canon := hfold.2.1
  have hrs : ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).1).length
      = 2 * S + 2 := by
    rw [challengeFp2Vec_sqDs, List.length_map, sqDs_length]
  have h512 : IsPrimitiveRoot (rootFp 9).toGF 512 := by simpa using rootFp_isPrimitiveRoot (k := 9) (by norm_num)
  have h4096 : IsPrimitiveRoot (rootFp 12).toGF 4096 := by
    simpa using rootFp_isPrimitiveRoot (k := 12) (by norm_num)
  have hlenQ : (toMO mo).columns.length = mQ := by
    rw [hlen]
    have h3 := hidx
    rw [challengeIndices_sqDs H mQ mDom _ (by decide) (by decide)] at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    rw [← h3.1, idxOf_length, sqDs_length]
    decide
  have hcolK : ∀ k : Fin mQ,
      let c := mo.columns.getD k ⟨0, [], zeroDig, []⟩
      c.j = idx.getD k 0 ∧ c.col.length = 2 * S + 4 ∧
      ((fp2Of c.col (2 * S) (2 * S + 1)).toK U
          + ∑ s : Fin S, (fp2Of c.col (2 * s) (2 * s + 1)).toK U
            * (mInterp (mOmega (K := K)) (vecK U mMsg
                ((combinedWeights S (fs.map toMF) (t.challengeFp2 H).1).1.getD s []))).eval
              (algebraMap GF K (cosetPt (rootFp 12) c.j).toGF)
        = (coefPoly (vecK U (2 * mMsg) mo.q)).eval (algebraMap GF K (cosetPt (rootFp 12) c.j).toGF))
      ∧ ((fp2Of c.col (2 * S + 2) (2 * S + 3)).toK U
          + ∑ i : Fin (2 * S + 2), (((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H
              (2 * S + 2)).1).getD i Fp2.zero).toK U * algebraMap GF K (c.col.getD i Fp.zero).toGF
        = (coefPoly (vecK U (2 * mMsg) mo.prox)).eval (algebraMap GF K (cosetPt (rootFp 12) c.j).toGF)) := by
    intro k
    have hk : (k : ℕ) < (toMO mo).columns.length := by rw [hlenQ]; exact k.isLt
    have hok := hcolok k hk
    rw [getD_toMO] at hok
    obtain ⟨hj, hcl, -, -, hprod, hprox⟩ := hok
    have hmem : mo.columns.getD k ⟨0, [], zeroDig, []⟩ ∈ mo.columns :=
      mem_of_getD_lt mo.columns k (by simpa [toMO] using hk) _
    have hcc : ∀ x ∈ (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col, x.Canon := hcan.2.2 _ hmem
    have key := mcol_iff_K U hU (rootFp 9) (rootFp 12) h512 h4096 S
      (combinedWeights S (fs.map toMF) (t.challengeFp2 H).1).1 hws.1 (fun w hw => (hws.2 w hw).1) mo.q mo.prox
      ((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).1) hq hp hrs
      (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col hcc hcl (mo.columns.getD k ⟨0, [], zeroDig, []⟩).j
    exact ⟨hj, hcl, key.1.mp hprod, key.2.mp hprox⟩
  refine ⟨_, _, rfl, rfl, coefPoly_natDegree_lt (by norm_num) _,
    Nat.le_of_lt_succ (coefPoly_natDegree_lt (by norm_num) _), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [coefPoly_coeff, coefPoly_coeff, dite_eq_left (by norm_num : 0 < 1024),
      dite_eq_left (by norm_num : 512 < 1024), mV_cw U hU S fs cols]
    exact (sum_iff_K U hU mo.q hcan.1 _ hvc).mp hsum
  · intro k
    obtain ⟨hj, -, hprod, -⟩ := hcolK k
    rw [comb_Lb, hcols k]
    simp only [comb_La, hcols k, mW_cw U hU S fs cols, mEtaE_apply]
    rw [← hj]
    exact hprod
  · intro k
    obtain ⟨hj, -, -, hprox⟩ := hcolK k
    rw [comb_apply]
    show (fp2Of (cols ⟨idx.getD k 0, hJ k⟩) (2 * S + 2) (2 * S + 3)).toK U
        + ∑ i : Fin (2 * S + 2), (((((t.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H
            (2 * S + 2)).1).getD i Fp2.zero).toK U
          * algebraMap GF K (((cols ⟨idx.getD k 0, hJ k⟩)).getD i Fp.zero).toGF
      = (coefPoly (vecK U 1024 mo.prox)).eval (algebraMap GF K (cosetPt (rootFp 12) (idx.getD k 0)).toGF)
    rw [hcols k, ← hj]
    exact hprox

end MField

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (lr : LeafRule)

omit [DecidableEq K] in
include hU in
/-- **`M` is alive at the end of the chain when its check accepted at leaf rule `lr`** (twin of
`Link.mask_subSt_of_ok`). -/
theorem maskL_subSt_of_ok (H : HIn → Dig) (tag : MTag) (root : Dig) (S : ℕ) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (hcan : Block.MaskCanon mo) (tM tA : Tr)
    (hok : MaskOkL lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) tM tA) (W : UInt64 → ℕ)
    (h1 : W tM.counter = 1) (h2 : W (tM.squeeze H).2.counter = 2 * S + 2)
    (h3 : W (runOps H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes))
      (List.replicate (2 * S + 2) Op.squeeze)).counter = 64)
    (pre rest : List (TItem × Dig)) (hpre : tRem W pre = some 0)
    (Dm : List (TItem × Dig) → MData K (Fin (2 ^ 12)) (Fin S) (Fin (2 * S + 2)) fs.length 512)
    (cols : Fin (2 ^ 12) → List Fp) (hDm : Dm pre = mDataOf U S fs.length fs cols)
    (hcols : ∀ (k : Fin mQ) (hk : (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD k 0 < 2 ^ 12),
      cols ⟨(idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD k 0, hk⟩
        = (mo.columns.getD k ⟨0, [], zeroDig, []⟩).col) :
    pre.length ≤ (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).length
      ∧ tRem W ((pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).take pre.length) = some 0
      ∧ subSt W (maskCSubX U (Equiv.ofBijective _ hbij) mEtaE mOmega S pre.length Dm (Equiv.refl _) (fun _ => False))
        (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest) := by
  have htake : (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).take pre.length = pre := by
    rw [List.append_assoc, List.take_left' rfl]
  have hdrop : (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).drop pre.length
      = opTrace H tM (stpsOps (mStps S mo)) ++ rest := by
    rw [List.append_assoc, List.drop_left' rfl]
  refine ⟨by simp, by rw [htake]; exact hpre, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · show tRem W ((pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).take pre.length) = some 0
    rw [htake]
    exact hpre
  show liftC ((maskCSubX U (Equiv.ofBijective _ hbij) mEtaE mOmega S pre.length Dm (Equiv.refl _)
      (fun _ => False)).St ((pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).take pre.length))
    (cRd (maskRounds S) W ((pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).drop pre.length))
  rw [hdrop, htake, cRd_mStps H S mo W tM rest h1 h2 h3]
  have hJ : ∀ k : Fin mQ, (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD k 0 < 2 ^ 12 := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    rcases hk : (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64))[(k : ℕ)]? with _ | v
    · simp
    · exact idxOf_lt mDom mQ (by decide) _ v (List.mem_of_getElem? hk)
  have hT4 : runOps H tM (stpsOps (mPre S mo))
      = (((tM.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
          maskProxLabel mo.prox := by
    rw [stpsOps_mPre_split, runOps_append, runOps_append, challengeFp2Vec_sqDs]
    rfl
  have hidx : ((((tM.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H (2 * S + 2)).2.absorbFp2 H
      maskProxLabel mo.prox).challengeIndices H mQ mDom
      = some (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64), tA) := by
    obtain ⟨-, -, -, idx', hidx', -, -⟩ := hok
    have hc := challengeIndices_sqDs H mQ mDom (runOps H tM (stpsOps (mPre S mo))) (by decide) (by decide)
    rw [show (mQ + 3) / 4 = 64 from rfl] at hc
    have e2 : some (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64),
        runOps H (runOps H tM (stpsOps (mPre S mo))) (List.replicate 64 Op.squeeze)) = some (idx', tA) := by
      rw [← hc, hT4]
      exact hidx'
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    rw [← e2.2, ← hT4]
    exact hc
  have hfin := maskOkL_mFinal U hU lr H tag root S fs mo hcan tM tA hok _ hidx hJ cols (fun k => hcols k (hJ k))
  have hq : decPoly U 1024 (mo.q.flatMap Fp2.toBytes) = some (coefPoly (vecK U 1024 mo.q)) :=
    decPoly_enc U 1024 mo.q hcan.1 hok.1
  have hp : decPoly U 1024 (mo.prox.flatMap Fp2.toBytes) = some (coefPoly (vecK U 1024 mo.prox)) :=
    decPoly_enc U 1024 mo.prox hcan.2.1 hok.2.2.1
  have eθ : chalTheta gP (Equiv.ofBijective _ hbij) (vecOf dg0 1 [halves (tM.squeeze H).1])
      = (tM.challengeFp2 H).1.toK U := chal_toK U hbij _
  have er : chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin (2 * S + 2))) (vecOf dg0 (2 * S + 2)
      ((sqDs H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes)) (2 * S + 2)).map halves))
      = fun i : Fin (2 * S + 2) => (((((tM.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q).challengeFp2Vec H
          (2 * S + 2)).1).getD i Fp2.zero).toK U := by
    funext i
    have hil : (i : ℕ) < (sqDs H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes))
        (2 * S + 2)).length := by rw [sqDs_length]; exact i.isLt
    rw [challengeFp2Vec_sqDs]
    have e : (tM.challengeFp2 H).2.absorbFp2 H maskQLabel mo.q
        = (tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes) := rfl
    rw [e]
    simp only [chalRows, vecOf, Equiv.refl_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hil, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hil]
    simp only [Option.map_some, Option.getD_some]
    exact chal_toK U hbij _
  have e4 : (runOps H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes))
      (List.replicate (2 * S + 2) Op.squeeze)).absorb H Block.labMaskProx (mo.prox.flatMap Fp2.toBytes)
      = runOps H tM (stpsOps (mPre S mo)) := by
    rw [stpsOps_mPre_split, runOps_append, runOps_append]
    rfl
  have eJ : idxCode 12 (show 256 ≤ 64 * 4 by norm_num) (vecOf dg0 64
      ((sqDs H ((runOps H ((tM.squeeze H).2.absorb H Block.labMaskQ
        (mo.q.flatMap Fp2.toBytes)) (List.replicate (2 * S + 2) Op.squeeze)).absorb H Block.labMaskProx
        (mo.prox.flatMap Fp2.toBytes)) 64).map halves))
      = fun k : Fin mQ => (⟨(idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD k 0, hJ k⟩
          : Fin (2 ^ 12)) := by
    funext k
    apply Fin.ext
    rw [idxCode_sqDs 12 _ _ (sqDs_length _ _ _), e4]
    rfl
  show MFinal mEtaE mOmega 1023 (Dm pre)
    (chalTheta gP (Equiv.ofBijective _ hbij) (vecOf dg0 1 [halves (tM.squeeze H).1]))
    (decPoly U 1024 (mo.q.flatMap Fp2.toBytes))
    (chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin (2 * S + 2))) (vecOf dg0 (2 * S + 2)
      ((sqDs H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes)) (2 * S + 2)).map halves)))
    (decPoly U 1024 (mo.prox.flatMap Fp2.toBytes))
    (idxCode 12 (show 256 ≤ 64 * 4 by norm_num) (vecOf dg0 64 ((sqDs H ((runOps H ((tM.squeeze H).2.absorb H
      Block.labMaskQ (mo.q.flatMap Fp2.toBytes)) (List.replicate (2 * S + 2) Op.squeeze)).absorb H Block.labMaskProx
      (mo.prox.flatMap Fp2.toBytes)) 64).map halves)))
  rw [hq, hp, hDm, eθ, er, eJ]
  exact hfin

omit [DecidableEq K] in
include hU in
/-- `maskL_subSt_of_ok` with the functional count named (twin of `Link.mask_subSt_of_ok'`). -/
theorem maskL_subSt_of_ok' (H : HIn → Dig) (tag : MTag) (root : Dig) (S : ℕ) (fs : List Block.MaskFunctional)
    (mo : Block.MaskOpening) (hcan : Block.MaskCanon mo) (tM tA : Tr)
    (hok : MaskOkL lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) tM tA) (W : UInt64 → ℕ)
    (h1 : W tM.counter = 1) (h2 : W (tM.squeeze H).2.counter = 2 * S + 2)
    (h3 : W (runOps H ((tM.squeeze H).2.absorb H Block.labMaskQ (mo.q.flatMap Fp2.toBytes))
      (List.replicate (2 * S + 2) Op.squeeze)).counter = 64)
    (pre rest : List (TItem × Dig)) (hpre : tRem W pre = some 0) (k : ℕ) (hk : fs.length = k)
    (Dm : List (TItem × Dig) → MData K (Fin (2 ^ 12)) (Fin S) (Fin (2 * S + 2)) k 512)
    (cols : Fin (2 ^ 12) → List Fp) (hDm : Dm pre = mDataOf U S k fs cols)
    (hcols : ∀ (j : Fin mQ) (hj : (idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD j 0 < 2 ^ 12),
      cols ⟨(idxOf mDom mQ (sqDs H (runOps H tM (stpsOps (mPre S mo))) 64)).getD j 0, hj⟩
        = (mo.columns.getD j ⟨0, [], zeroDig, []⟩).col) :
    pre.length ≤ (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).length
      ∧ tRem W ((pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest).take pre.length) = some 0
      ∧ subSt W (maskCSubX U (Equiv.ofBijective _ hbij) mEtaE mOmega S pre.length Dm (Equiv.refl _) (fun _ => False))
        (pre ++ opTrace H tM (stpsOps (mStps S mo)) ++ rest) := by
  subst hk
  exact maskL_subSt_of_ok U hU hbij lr H tag root S fs mo hcan tM tA hok W h1 h2 h3 pre rest hpre Dm cols hDm hcols

end Alive

/-- **An accepted `maskFieldR lr tag S` is `MaskOkL lr`** on the functionals and opening it read. -/
theorem maskOkL_of_field (lr : LeafRule) (tag : MTag) (S : ℕ) (H : HIn → Dig) (root : Dig)
    (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) (t t' : Tr) (h : maskFieldR lr tag S H root fs mo t = .ok t') :
    MaskOkL lr H tag (rootFp 9) (rootFp 12) root S (fs.map toMF) (toMO mo) t t' := by
  rw [maskFieldR, mapErr_ok, w16r2MCheckR_ok_iff] at h
  exact h

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := RtIncLJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := RtIncLJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMk
