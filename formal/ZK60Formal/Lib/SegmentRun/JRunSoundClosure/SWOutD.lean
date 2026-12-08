/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 30: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `RunStgShieldOutDzcCl`, `RunStgShieldOutDzcB`, `RunStgShieldOutLzcH`, `RunStgShieldOutMargin`): `outc_dzc_clausesG`, `outc_identDfixG`, `outc_dzc_cbG`, `outc_lzc_cubeG`, `outc_lzc_hostG`, `outc_identAoffG`, `outc_pd_cubeG`, `outc_marginG`.

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutC
import ZK60Formal.RunStgShieldOutDzcCl
import ZK60Formal.RunStgShieldOutDzcB
import ZK60Formal.RunStgShieldOutLzcH
import ZK60Formal.RunStgShieldOutMargin
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutD

open ZK60.ProtocolClassify
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (gP GF)
open ZK60.Out (OutCPublic)
open ZK60.Out (OutCPublic sigOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUTC-05 DZC'S DIVISION CLAUSES AT EVERY CUBE POINT, from its define polynomial vanishing at every draw**
(`sD·c_j = 0`, `j < 3`). -/
theorem outc_dzc_clausesG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 5)
    (hzero : ∀ y : Fin (P0.draws 5) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 5 (stgWords U hbij y) = 0)
    (ld : ℕ) (hld0 : Vo.pub.ldo = ld) (c : Fin ld → Bool) (j : ℕ) (hj : j < 3) :
    ((outcDzcRest Vo.pub Vo.geo).map
        (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) ld 1
          (fun i : Fin (stgN P0 5) => (bit (cptS ld c i) : K)))).getD 0 0
      * dzcClG U ((kI (2 * Vo.pub.g0 * Vo.pub.cn)).toK U) ((kI (2 ^ Vo.pub.tn)).toK U)
        ((kI (2 ^ (Vo.pub.tn + 1))).toK U)
        (fun idx => ((outcDzcRest Vo.pub Vo.geo).map
          (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) ld 1
            (fun i : Fin (stgN P0 5) => (bit (cptS ld c i) : K)))).getD (idx - 1) 0) j = 0 := by
  subst hld0
  revert c
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set ldo := O.ldo with hldo
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  intro c
  set alpha := ch.getD 1 Fp2.zero with halpha_def
  set gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8)) with hgU8_def
  set kNum := kI (2 * O.g0 * O.cn) with hkNum
  set kDv := kI (2 ^ O.tn) with hkDv
  set kDen := kI (2 ^ (O.tn + 1)) with hkDen
  have hdraws : P0.draws 5 = ldo + 11 := by rw [hP.1]; show ldo + 10 + 1 = ldo + 11; omega
  have hN : stgN P0 5 = ldo + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit ldo (outcDzcRest O G) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · show (supp O.d (2 ^ ldo)).length = 2 ^ ldo
      simp [supp]
    · rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1; trivial
        · rcases List.mem_cons.mp ht2 with rfl | ht2
          · trivial
          · exact absurd ht2 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3; trivial
  have hok : ∀ t ∈ outcDzcRest O G, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_pub _ _
    · rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1
          exact tabPrivOK_a_rho _ _ _ _
        · rcases List.mem_cons.mp ht2 with rfl | ht2
          · exact tabPrivOK_a_fixed _ _ _ _ _
          · exact absurd ht2 List.not_mem_nil
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3
        exact tabPrivOK_h_rho _ _ _ _ _
  have hcan : ∀ t ∈ outcDzcRest O G, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_append.mp ht with ht12 | ht3
    · rcases List.mem_append.mp ht12 with ht1 | ht2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht1; cases he
      · rcases List.mem_cons.mp ht2 with rfl | ht2; · cases he
        exact absurd ht2 List.not_mem_nil
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht3; cases he
  -- the draw of a batching `m`
  let yOf : (ℕ → K) → Fin (P0.draws 5) → K := fun m i =>
    if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m (i.val - ldo)
  have hym : ∀ (m : ℕ → K) (j : ℕ) (hj : ldo + j < P0.draws 5), yOf m ⟨ldo + j, hj⟩ = m j := by
    intro m j hj
    simp [yOf]
  have hyb : ∀ (m : ℕ → K) a (ha : a < ldo), yOf m ⟨a, by omega⟩ = bit (c ⟨a, ha⟩) := by
    intro m a ha
    simp [yOf, ha]
  have hmu_lt : ∀ kk, kk < 10 → ldo + kk < P0.draws 5 := fun kk hkk => by omega
  have hzeta_lt : ldo + 10 < P0.draws 5 := by omega
  -- the table reader at `(c, 0)` through the whole list, at a draw `y`
  let gOf : (Fin (P0.draws 5) → K) → ℕ → K := fun y idx =>
    ((.eq ((stgWords U hbij y).take ldo) 0 :: outcDzcRest O G).map
      (stgTabK U hbij Vo.bp cs ldo 1 (fun i : Fin (stgN P0 5) => (bit (cptS ldo c i) : K)))).getD idx 0
  have hall : ∀ m : ℕ → K, (∀ j, j < 11 → m j ≠ 0) →
      dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (gOf (yOf m)) = 0 := by
    intro m hm
    have hZ : ∀ i ∈ Z_range (P0.draws 5) ldo 11, yOf m i ≠ 0 := by
      intro i hi
      simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnl : ¬ i.val < ldo := by omega
      show (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m (i.val - ldo)) ≠ 0
      simp only [hnl, ↓reduceDIte]
      exact hm _ (by omega)
    have hdef := outcDefDZC_ok U hbij hU O G ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, hd⟩ hdraws
      (yOf m) hZ
    have hev := stgΦB_sa_evalLG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc
      hIO_vac (OutcV.bga ch) hd 5 ldo 1 5 ldo hhd le_rfl rfl rfl (outcDzcRest O G)
      (dzcPoly (((stgWords U hbij (yOf m)).drop ldo).take 10) ((stgWords U hbij (yOf m)).getD (ldo + 10) Fp2.zero)
        alpha gU8 kNum kDv kDen) (yOf m) hdef hok hcan
      (fun g => g 0 * dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m g)
      (fun vals hv => by
        unfold dzcRestG dzcHsK dzcPairG
        unfold dzcPoly
        obtain ⟨hzc, hzeq⟩ := zfoldW_toK U hU vals ((stgWords U hbij (yOf m)).getD (ldo + 10) Fp2.zero)
        let muW := ((stgWords U hbij (yOf m)).drop ldo).take 10
        let denF := fun (l : ℕ × ℤ × ℤ) => denW vals alpha gU8 (2 + l.1) l.2.1 l.2.2
        obtain ⟨hhsc, hhseq⟩ := foldl_range_add_toK U
          (fun kk =>
            let d1 := denF (dzcLks.getD (2 * kk) (0, 0, 0))
            let d2 := denF (dzcLks.getD (2 * kk + 1) (0, 0, 0))
            (vg muW (3 + kk)).mul ((((vg vals (15 + kk)).mul d1).mul d2).sub (d1.add d2)))
          (fun _ => Fp2.canon_mul _ _) 6
        rw [Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hhsc,
            Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            vg_drop_take_toK U hbij (yOf m) ldo 10 0 (by norm_num) (by omega), hym m 0,
            vg_drop_take_toK U hbij (yOf m) ldo 10 1 (by norm_num) (by omega), hym m 1,
            vg_drop_take_toK U hbij (yOf m) ldo 10 2 (by norm_num) (by omega), hym m 2,
            Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _)) (lbW_canon _ _),
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (Fp2.canon_mul _ _),
            Fp2.toK_add U _ _ (Fp2.canon_add _ _) Fp2.canon_one,
            Fp2.toK_add U _ _ (lbW_canon _ _) (lbW_canon _ _), Fp2.toK_one, Fp2.toK_mul U hU,
            Fp2.toK_sub U _ _ (Fp2.canon_sub _ _ (Fp2.canon_add _ _) (vg_canon hv 3)) (mb_canon _ _),
            Fp2.toK_sub U _ _ (Fp2.canon_add _ _) (vg_canon hv 3),
            Fp2.toK_add U _ _ (vg_canon hv 2) (kI_canon _), mb_toK,
            hhseq,
            Fp2.toK_mul U hU, vg_drop_take_toK U hbij (yOf m) ldo 10 9 (by norm_num) (by omega), hym m 9,
            Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
            hzeq, stgWords_getD_toK U hbij (yOf m) (ldo + 10) hzeta_lt, hym m 10,
            lbW_toK U vals 4, lbW_toK U vals 8]
        simp only [vg_toK_map]
        congr 2
        congr 1
        refine Finset.sum_congr rfl (fun kk hkk => ?_)
        have hk6 : kk < 6 := Finset.mem_range.mp hkk
        simp only [hk6, ↓reduceDIte]
        rw [Fp2.toK_mul U hU,
            vg_drop_take_toK U hbij (yOf m) ldo 10 (3 + kk) (by omega) (by omega), hym m (3 + kk),
            Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) (Fp2.canon_add _ _),
            Fp2.toK_mul U hU, Fp2.toK_mul U hU,
            Fp2.toK_add U _ _ (denW_canon _ _ _ halpha _ _ _) (denW_canon _ _ _ halpha _ _ _),
            denW_toK U vals alpha gU8 halpha hgU8, denW_toK U vals alpha gU8 halpha hgU8, vg_toK_map])
      (fun g hg => by
        have hrh := indDegLE_lbK g hg 4
        have hsg := indDegLE_lbK g hg 8
        have hkd : IndDegLE 1 (fun x => g 14 x * kDen.toK U) := IndDegLE_mulc (hg 14) _
        have hc0 : IndDegLE 2 (fun x => (((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U))
            - ((g 14 x * kDen.toK U) * g 5 x)) - lbK (fun idx => g idx x) 4) :=
          IndDegLE.sub (IndDegLE.sub
            (IndDegLE.mono (IndDegLE.add (IndDegLE_mulc (hg 2) _) (IndDegLE_mulc (hg 14) _)) (by norm_num))
            (IndDegLE.mul hkd (hg 5))) (IndDegLE.mono hrh (by norm_num))
        have hc1 : IndDegLE 2 (fun x => ((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1)
            - (g 14 x * kDen.toK U)) :=
          IndDegLE.mono (IndDegLE.sub (IndDegLE.add (IndDegLE.add hsg hrh) (IndDegLE.const 1)) hkd) (by norm_num)
        have hc2 : IndDegLE 2 (fun x => ((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256)) :=
          IndDegLE.mono (IndDegLE.sub (IndDegLE.sub (IndDegLE.add (hg 2) (IndDegLE.const _)) (hg 3))
            (IndDegLE_mulc (hg 4) _)) (by norm_num)
        have hcl : IndDegLE 2 (fun x =>
            (((m 0 * ((((g 2 x * kNum.toK U) + (g 14 x * kDv.toK U)) - ((g 14 x * kDen.toK U) * g 5 x))
              - lbK (fun idx => g idx x) 4))
              + (m 1 * (((lbK (fun idx => g idx x) 8 + lbK (fun idx => g idx x) 4) + 1) - (g 14 x * kDen.toK U))))
              + (m 2 * (((g 2 x + (kI 32768).toK U) - g 3 x) - (g 4 x * mbC 256))))) :=
          IndDegLE.add (IndDegLE.add (IndDegLE.cmul _ hc0) (IndDegLE.cmul _ hc1)) (IndDegLE.cmul _ hc2)
        have hhs : IndDegLE 3 (fun x => dzcHsK U (alpha.toK U) (gU8.toK U) m (fun idx => g idx x)) := by
          unfold dzcHsK
          refine indDegLE_finset_sum (Finset.range 6) _ (fun kk hkk => ?_)
          have hk6 : kk < 6 := Finset.mem_range.mp hkk
          simp only [hk6, ↓reduceDIte]
          unfold dzcPairG
          have hd1 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
            (2 + (dzcLks.getD (2 * kk) (0, 0, 0)).1) (dzcLks.getD (2 * kk) (0, 0, 0)).2.1
            (dzcLks.getD (2 * kk) (0, 0, 0)).2.2
          have hd2 := indDegLE_denK U (alpha.toK U) (gU8.toK U) g hg
            (2 + (dzcLks.getD (2 * kk + 1) (0, 0, 0)).1) (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.1
            (dzcLks.getD (2 * kk + 1) (0, 0, 0)).2.2
          exact IndDegLE.cmul _ (IndDegLE.sub (IndDegLE.mul (IndDegLE.mul (hg (15 + kk)) hd1) hd2)
            (IndDegLE.mono (IndDegLE.add hd1 hd2) (by norm_num)))
        have hzf : IndDegLE 1 (fun x => ∑ r ∈ Finset.range 12, g (2 + r) x * (m 10) ^ r) :=
          indDegLE_finset_sum (Finset.range 12) _ (fun r _ => IndDegLE_mulc (hg (2 + r)) _)
        have hpad : IndDegLE 3 (fun x => m 9 * ((1 - g 1 x) * (∑ r ∈ Finset.range 12, g (2 + r) x * (m 10) ^ r))) :=
          IndDegLE.mono (IndDegLE.cmul _ (IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) hzf)) (by norm_num)
        have hall3 : IndDegLE 3 (fun x =>
            dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx => g idx x)) := by
          unfold dzcRestG
          exact IndDegLE.add (IndDegLE.add (IndDegLE.mul (hg 1) hcl) hhs) hpad
        exact IndDegLE.mono (IndDegLE.mul (hg 0) hall3) (by norm_num))
    rw [hzero (yOf m), ite_eq_left hfit] at hev
    have he0 : ∀ x : Fin (stgN P0 5) → K,
        ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map (stgTabK U hbij Vo.bp cs ldo 1 x)).getD 0 0
          = eqDrawK ldo ldo 1 (by omega) (yOf m) x :=
      fun x => stgTabK_eq_draw U hbij Vo.bp cs ldo ldo 1 (by omega) le_rfl (yOf m) x
    have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 5) → K => eqDrawK ldo ldo 1 (by omega) (yOf m) x
        * dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx =>
          ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map
            (stgTabK U hbij Vo.bp cs ldo 1 x)).getD idx 0)) := by
      refine hev.trans (congrArg cubeSum (funext fun x => ?_))
      rw [← he0 x]
    have hcube := cube_eqDraw_single (M := P0.draws 5) (N := stgN P0 5) ldo (by omega) hN (yOf m) c (hyb m)
      (fun x : Fin (stgN P0 5) → K =>
        dzcRestG U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m (fun idx =>
          ((.eq ((stgWords U hbij (yOf m)).take ldo) 0 :: outcDzcRest O G).map
            (stgTabK U hbij Vo.bp cs ldo 1 x)).getD idx 0))
    rw [hcube] at hev'
    exact hev'.symm
  -- two batchings that differ only at the clause coordinate `j`
  let m1 : ℕ → K := fun _ => 1
  let m2 : ℕ → K := fun i => if i = j then 2 else 1
  have h2 : (2 : K) ≠ 0 := ZK60.Exec.two_ne_zero_K (K := K)
  have hm1 : ∀ i, i < 11 → m1 i ≠ 0 := fun _ _ => one_ne_zero
  have hm2 : ∀ i, i < 11 → m2 i ≠ 0 := by
    intro i _
    show (if i = j then (2 : K) else 1) ≠ 0
    split_ifs
    · exact h2
    · exact one_ne_zero
  have hW : gOf (yOf m2) = gOf (yOf m1) := by
    have e : (stgWords U hbij (yOf m2)).take ldo = (stgWords U hbij (yOf m1)).take ldo :=
      stgWords_take_congr U hbij (yOf m2) (yOf m1) ldo (fun i hi => by
        show (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m2 (i.val - ldo))
          = (if hi : i.val < ldo then bit (c ⟨i.val, hi⟩) else m1 (i.val - ldo))
        simp only [hi, ↓reduceDIte])
    funext idx
    show ((.eq ((stgWords U hbij (yOf m2)).take ldo) 0 :: outcDzcRest O G).map _).getD idx 0
      = ((.eq ((stgWords U hbij (yOf m1)).take ldo) 0 :: outcDzcRest O G).map _).getD idx 0
    rw [e]
  have e1 := hall m1 hm1
  have e2 := hall m2 hm2
  rw [hW] at e2
  have hp := dzcRestG_clause U (alpha.toK U) (gU8.toK U) (kNum.toK U) (kDv.toK U) (kDen.toK U) m1 m2
    (gOf (yOf m1)) j hj
    (fun i hi => by
      show (if i = j then (2 : K) else 1) = 1
      exact ite_eq_right hi)
  rw [e1, e2, sub_zero] at hp
  have hm23 : m2 j - m1 j = 1 := by
    show (if j = j then (2 : K) else 1) - 1 = 1
    rw [ite_eq_left rfl]
    norm_num
  rw [hm23, one_mul] at hp
  have hgi : ∀ i, 1 ≤ i → (fun idx => ((outcDzcRest O G).map
      (stgTabK U hbij Vo.bp cs ldo 1 (fun i : Fin (stgN P0 5) => (bit (cptS ldo c i) : K)))).getD (idx - 1) 0) i
        = gOf (yOf m1) i := by
    intro i hi
    obtain ⟨j', rfl⟩ : ∃ j', i = j' + 1 := ⟨i - 1, by omega⟩
    rfl
  rw [dzcClG_congr U _ _ _ _ _ j hgi]
  exact hp.symm

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **DZC's `A D` table at its fixed point is the `D` plane at `To`'s entry `0`.** -/
theorem outc_identDfixG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) :
    ((outcDzcRest Vo.pub Vo.geo).map
        (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
          (fun i : Fin N => (bit (cptS 12 c i) : K)))).getD 13 0
      = stgPlKG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_D) 1 w
          (fun _ => false) := by
  rw [getD_map_lt (outcDzcRest Vo.pub Vo.geo) _ 13 (by rw [outcDzcRest_length]; omega) (.pub [])]
  have hT : (outcDzcRest Vo.pub Vo.geo).getD 13 (.pub [])
      = .priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_D, Fp2.one)], 1,
          fixedC (List.replicate OutcPub.toLog Fp2.zero),
          (outcLay Vo.pub Vo.geo.bLogN).aMaskBase
            + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 5 + (0 + (List.range' ocC_X (ocC_MULT - ocC_X)).length)),
          0⟩ := rfl
  rw [hT]
  refine (stgTabK_priv_cptS U hbij hU Vo.bp _ rA ogStage.lc ogStage.Q
    (stgIOXG xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA w) (by decide) 12 c hN _ (by intro _; rfl)
    (List.cons_ne_nil _ _) (by norm_num) (by simp [fixedC, OutcPub.toLog]) (by exact hlc)
    (by
      intro c' hc w' hw'
      simp only [fixedC, List.mem_map, List.mem_replicate] at hc
      obtain ⟨a, ⟨-, rfl⟩, rfl⟩ := hc
      have he := Block.Coord.fixed.inj hw'
      subst he
      exact Fp2.canon_zero)).trans ?_
  rw [privZ_mleF U Vo.bp ogStage.lc rA ogStage.Q _ (by decide) _ (List.cons_ne_nil _ _) (by norm_num)]
  have hz : (fun a : Fin 1 => Block.ptK U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 c i) : K)))
        (fixedC (List.replicate OutcPub.toLog Fp2.zero)) a.val)
      = fun a => (bit ((fun _ : Fin 1 => false) a) : K) := by
    funext a
    have ha : a.val = 0 := by omega
    rw [ha]
    simp [Block.ptK, fixedC, OutcPub.toLog, Block.coordK, Fp2.toK_zero, bit]
  show mleAt _ (fun a : Fin 1 => _) = _
  rw [hz, mleAt_bit]
  have hs : (outcLay Vo.pub Vo.geo.bLogN).aOff ocC_D = (outcLay O 14).aOff ocC_D := by rw [hGb, hOL]
  unfold stgPlKG Block.Join.planeZ Block.Join.privZ
  rw [hs]
  try rfl

/-- **OUTC-05 DZC'S DIVISION CLAUSES IN THE BASE FIELD AT A LIVE CHANNEL**, from its define polynomial vanishing at
every draw: `dzcCB P Dt Dz j c = 0` (`j < 3`, `msbIndex 12 c < d`), with `Dt`'s `Do` planes and `Dz` the `A_out`
planes at the view. -/
theorem outc_dzc_cbG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (hd : List (List Fp2)) (hhd : hd.length = 5)
    (hzero : ∀ y : Fin (P0.draws 5) → K, stgΦB U hbij P0 Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (OutcV.bga ch) hd 5 (stgWords U hbij y) = 0)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hlc : 0 < Vo.bp.logCols)
    {d n₀ nd nl nt : ℕ} (P : OutCPublic d) (hg0 : P.g0 = Vo.pub.g0) (hcn : P.cn = Vo.pub.cn)
    (htn : P.tn = Vo.pub.tn) (hkN : -2 ^ 64 < 2 * P.g0 * P.cn ∧ 2 * P.g0 * P.cn < 2 ^ 64) (htn16 : P.tn ≤ 16)
    (Dt : ZK60.StageX.OutCData n₀ nd 12 nl nt)
    (hpl : ∀ (p : Fin 12) (c : Fin 12 → Bool), Dt.pl p c = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA iA ((outcLay O 14).aOff (ocC_X + p.val)) 12 w c)
    (Dz : GF) (hDz : Dz = stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_D) 1
      w (fun _ => false))
    (c : Fin 12 → Bool) (hc : msbIndex 12 c < Vo.pub.d) (j : Fin 3) :
    ZK60.StageX.dzcCB P Dt Dz j c = 0 := by
  have hN : stgN P0 5 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.ldo + 1 = 13; omega
  have e := outc_dzc_clausesG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    csIO w hlt hd hhd hzero 12 hldo c j.val j.isLt
  rw [outc_suppD U hbij Vo _ hldo hN c, ite_eq_left hc, one_mul, ← hg0, ← hcn, ← htn] at e
  set f := stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
    (fun i : Fin (stgN P0 5) => (bit (cptS 12 c i) : K)) with hf
  have hg : ∀ p, p < 12 → (fun idx => ((outcDzcRest Vo.pub Vo.geo).map f).getD (idx - 1) 0) (2 + p)
      = algebraMap GF K (dzcPlN Dt c p) := by
    intro p hp
    show ((outcDzcRest Vo.pub Vo.geo).map f).getD (2 + p - 1) 0 = _
    rw [show 2 + p - 1 = 1 + p by omega,
      getD_map_lt (outcDzcRest Vo.pub Vo.geo) f (1 + p) (by rw [outcDzcRest_length]; omega) (.pub []),
      dzcRest_getD_plane Vo.pub Vo.geo p hp]
    rw [hf, outc_identAG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c (ocC_X + p) _
      (by rw [← hldo]; interval_cases p <;> rfl), shdOutcA_algG]
    unfold dzcPlN
    rw [dite_eq_left hp, hpl]
  have h14 : (fun idx => ((outcDzcRest Vo.pub Vo.geo).map f).getD (idx - 1) 0) 14 = algebraMap GF K Dz := by
    show ((outcDzcRest Vo.pub Vo.geo).map f).getD 13 0 = _
    rw [hf, outc_identDfixG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c, hDz]
    exact stgPlKG_eq_alg U xE _ _ _ _ _ _ _ _ ogStage_lc_le ogStage_h_le ogStage_radius w _
  rw [dzcClG_eq_cb U P Dt Dz c _ hg h14 hkN htn16 j] at e
  exact (algebraMap GF K).injective (e.trans (map_zero _).symm)

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Lq : ℕ} (xE : ColEx Lq)

/-- **THE HOST TERM'S CUBE SUM** over the twelve-bit cube (`llo = 12`): `Σ_z (G(z)·limb(z) + u0(z)·kc)`. -/
theorem outc_lzc_cubeG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (rA rH iA iH : ℕ) (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hllo : Vo.pub.llo = 12)
    (hlc : 0 < Vo.bp.logCols) (kc : K) :
    cubeSum (fun x : Fin (stgN P0 4) → K =>
      (((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x)).getD 1 0
        * ((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x)).getD 3 0)
      + (((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x)).getD 2 0 * kc))
      = ∑ z : Fin 12 → Bool,
          (((gTab (2 ^ 12) OutcPub.lamBase Vo.pub.limbs Vo.pub.verdict).getD (msbIndex 12 z) Fp2.zero).toK U
              * shdOutcAG U xE O rA iA ocC_LIMB w z
            + ((supp 1 (2 ^ 12)).getD (msbIndex 12 z) Fp2.zero).toK U * kc) := by
  have hN : stgN P0 4 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.llo + 1 = 13; omega
  have hgl : (gTab (2 ^ 12) OutcPub.lamBase Vo.pub.limbs Vo.pub.verdict).length = 2 ^ 12 := by simp [gTab]
  have hsl : (supp 1 (2 ^ 12)).length = 2 ^ 12 := by simp [supp]
  have hr1 : ∀ x : Fin (stgN P0 4) → K, ((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x)).getD 1 0
      = stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1 x
          (.pub (gTab (2 ^ 12) OutcPub.lamBase Vo.pub.limbs Vo.pub.verdict)) := by
    intro x
    show stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x (.pub (gTab (2 ^ Vo.pub.llo) OutcPub.lamBase Vo.pub.limbs Vo.pub.verdict))
      = _
    rw [hllo]
  have hr2 : ∀ x : Fin (stgN P0 4) → K, ((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x)).getD 2 0
      = stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1 x
          (.pub (supp 1 (2 ^ 12))) := by
    intro x
    show stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1 x (.pub (supp 1 (2 ^ Vo.pub.llo))) = _
    rw [hllo]
  simp only [hr1, hr2]
  rw [cube_sel_split 12 hN _ (fun w' hw' => by
    rw [stgTabK_pub_ext1 U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 hN _ w' hw', stgTabK_pub_ext1 U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 hN _ w' hw', zero_mul,
      zero_mul, add_zero])]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have h3 := (outc_lzc_valsG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hllo hlc hN z).1
  have h3' : ((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) Vo.pub.llo 1
      (fun i : Fin (stgN P0 4) => (bit (cptS 12 z i) : K)))).getD 3 0
      = shdOutcAG U xE O rA iA ocC_LIMB w z := by
    rw [← h3]
    unfold shdLzcR
    rw [hllo]
  rw [h3', stgTabK_pub_cptS U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 z hN _ hgl, stgTabK_pub_cptS U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 z hN _ hsl]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUTC-04 LZC'S HOSTED SUM, from its define polynomial vanishing at every draw**: the host term's cube sum is PD's
cube sum. -/
theorem outc_lzc_hostG {L : ℕ} (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L)
    (P0 : Block.BlockParams) (Vo : OutcV) (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon)
    (lc h Q eC rA rH iA iH : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L)
    (hlc : Vo.pub.lt ≤ lc) (hd : List (List Fp2)) (hhd : hd.length = 4)
    (hzero : ∀ y : Fin (P0.draws 4) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
      (OutcV.bga ch) hd 4 (stgWords U hbij y) = 0) :
    cubeSum (fun x : Fin (stgN P0 4) → K =>
      (((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          Vo.pub.llo 1 x)).getD 1 0
        * ((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          Vo.pub.llo 1 x)).getD 3 0)
      + (((outcLzcRest Vo.pub Vo.geo).map (stgTabK U hbij Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v)
          Vo.pub.llo 1 x)).getD 2 0 * ((kI Vo.pub.verdict).add (kI Vo.pub.c)).toK U))
      = cubeSum (stgSpT U hbij P0 Vo.bp (stgCsvG U xE lc h Q eC rA rH iA iH csIO v) (OutcV.bga ch) hd 3) := by
  set O := Vo.pub with hO
  set G := Vo.geo with hG
  set llo := O.llo with hllo
  set cs := stgCsvG U xE lc h Q eC rA rH iA iH csIO v with hcs
  let z : Fin llo → Bool := fun _ => false
  set alpha := ch.getD 1 Fp2.zero with halpha_def
  set gU8 := (ch.getD 0 Fp2.zero).mulBase (Fp.new (UInt64.ofNat tagU8)) with hgU8_def
  set kc := (kI O.verdict).add (kI O.c) with hkc_def
  have hdraws : P0.draws 4 = llo + 3 := by rw [hP.1]; show llo + 2 + 1 = llo + 3; omega
  have hN : stgN P0 4 = llo + 1 := by unfold stgN; rw [stg_slotShape hP]; rfl
  have halpha : alpha.Canon := Fp2.canon_getD hch 1
  have hgU8 : gU8.Canon := Fp2.canon_mulBase _ _
  have hj0 : llo < P0.draws 4 := by omega
  have hj1 : llo + 1 < P0.draws 4 := by omega
  have hj2 : llo + 2 < P0.draws 4 := by omega
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have hfit : tabsFit llo (outcLzcRest O G) := by
    intro t ht
    simp only [outcLzcRest, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · show (liveTab (2 ^ llo) OutcPub.lamBase O.limbs).length = 2 ^ llo
      simp [liveTab]
    · show (gTab (2 ^ llo) OutcPub.lamBase O.limbs O.verdict).length = 2 ^ llo
      simp [gTab]
    · show (supp 1 (2 ^ llo)).length = 2 ^ llo
      simp [supp]
    · trivial
    · trivial
  have hok : ∀ t ∈ outcLzcRest O G, TabPrivOK (fun _ => False) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_rho _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_h_rho _ _ _ _ _
    exact absurd ht List.not_mem_nil
  have hcan : ∀ t ∈ outcLzcRest O G, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  have hk0 := kI_zero_toK U
  have hf1 := fromI64_one_alg (K := K)
  have hgK : gU8.toK U = (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF) := gU8_toK U ch
  set Cpd : K := cubeSum (stgSpT U hbij P0 Vo.bp cs (OutcV.bga ch) hd 3) with hCpd
  set Hs : K := cubeSum (fun x : Fin (stgN P0 4) → K =>
    (((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD 1 0
      * ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD 3 0)
    + (((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD 2 0 * kc.toK U)) with hHs
  have hcl := clauses_host_of_combo (ZK60.Exec.two_ne_zero_K (K := K))
    (((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 4 0
      * (alpha.toK U - (((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 3 0
        + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1)
    ((1 - ((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 0 0)
      * ((outcLzcRest O G).map
        (stgTabK U hbij Vo.bp cs llo 1 (fun i : Fin (stgN P0 4) => (bit (cptS llo z i) : K)))).getD 3 0)
    (Hs - Cpd) ?_
  · exact sub_eq_zero.mp hcl.2.2
  intro μ0 μ1 ν h0 h1 h2
  let y : Fin (P0.draws 4) → K := fun i =>
    if hi : i.val < llo then bit (z ⟨i.val, hi⟩)
    else if i.val = llo then μ0 else if i.val = llo + 1 then μ1 else ν
  have hy0 : y ⟨llo, hj0⟩ = μ0 := by simp [y]
  have hy1 : y ⟨llo + 1, hj1⟩ = μ1 := by simp [y]
  have hy2 : y ⟨llo + 2, hj2⟩ = ν := by simp [y]
  have hyb : ∀ a (ha : a < llo), y ⟨a, by omega⟩ = bit (z ⟨a, ha⟩) := by
    intro a ha
    simp [y, ha]
  have hZ : ∀ i ∈ Z_range (P0.draws 4) llo 3, y i ≠ 0 := by
    intro i hi
    simp only [Z_range, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases e0 : i.val = llo
    · have : i = ⟨llo, hj0⟩ := Fin.ext e0
      rw [this, hy0]; exact h0
    by_cases e1 : i.val = llo + 1
    · have : i = ⟨llo + 1, hj1⟩ := Fin.ext e1
      rw [this, hy1]; exact h1
    · have : i = ⟨llo + 2, hj2⟩ := Fin.ext (by show i.val = llo + 2; omega)
      rw [this, hy2]; exact h2
  have hdef := outcDefLZC_ok U hbij hU O G ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, hd⟩ hdraws y hZ
  have hev := stgΦB_host_evalG U hbij hU xE P0 Vo.bp hP lc h Q eC rA rH iA iH (fun _ => False) csIO v hlc hIO_vac
    (OutcV.bga ch) hd 4 3 (llo + 2) llo 1 4 llo hhd (by norm_num) hj2 (by omega) le_rfl rfl rfl
    (outc_pd_spT_degG U hbij xE hU P0 Vo hP lc h Q eC rA rH iA iH csIO v hlc (OutcV.bga ch) hd)
    (outcLzcRest O G)
    (lzcPoly (((stgWords U hbij y).drop llo).take 2) ((stgWords U hbij y).getD (llo + 2) Fp2.zero) alpha gU8 kc) y
    hdef hok hcan
    (fun g =>
      let helperK := 0 + 1 * ((g 5 * denK U (alpha.toK U) (gU8.toK U) g 4 1 0) - 1)
      let padK := (1 - g 1) * g 4
      let hostK := (g 2 * g 4) + (g 3 * kc.toK U)
      (g 0 * ((y ⟨llo, hj0⟩ * helperK) + (y ⟨llo + 1, hj1⟩ * padK))) + (y ⟨llo + 2, hj2⟩ * hostK))
    (fun vals hv => by
      unfold lzcPoly
      rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU,
          vg_drop_take_toK U hbij y llo 2 0 (by norm_num) (by omega),
          vg_drop_take_toK U hbij y llo 2 1 (by norm_num) (by omega),
          Fp2.toK_add U _ _ Fp2.canon_zero (Fp2.canon_mul _ _), Fp2.toK_zero,
          Fp2.toK_mul U hU, Fp2.toK_one,
          Fp2.toK_sub U _ _ (Fp2.canon_mul _ _) Fp2.canon_one, Fp2.toK_one,
          Fp2.toK_mul U hU, denW_toK U vals alpha gU8 halpha hgU8 4 1 0,
          Fp2.toK_mul U hU, Fp2.toK_sub U _ _ Fp2.canon_one (vg_canon hv 1), Fp2.toK_one,
          Fp2.toK_mul U hU, stgWords_getD_toK U hbij y (llo + 2) hj2,
          Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
          Fp2.toK_mul U hU, Fp2.toK_mul U hU]
      simp only [vg_toK_map, Nat.add_zero])
    (fun g hg => by
      have hh : IndDegLE 2 (fun x => (0 : K) + 1 * ((g 5 x * denK U (alpha.toK U) (gU8.toK U) (fun idx => g idx x) 4 1 0) - 1)) :=
        IndDegLE.add (IndDegLE.const 0)
          (IndDegLE.cmul 1 (IndDegLE.sub (IndDegLE.mul (hg 5) (indDegLE_denK U _ _ g hg 4 1 0)) (IndDegLE.const 1)))
      have hp : IndDegLE 2 (fun x => (1 - g 1 x) * g 4 x) :=
        IndDegLE.mul (IndDegLE.sub (IndDegLE.const 1) (hg 1)) (hg 4)
      have hho : IndDegLE 2 (fun x => (g 2 x * g 4 x) + (g 3 x * kc.toK U)) :=
        IndDegLE.add (IndDegLE.mul (hg 2) (hg 4)) (IndDegLE.mono (IndDegLE_mulc (hg 3) _) (by norm_num))
      exact IndDegLE.mono (IndDegLE.add
        (IndDegLE.mul (hg 0) (IndDegLE.add (IndDegLE.cmul _ hh) (IndDegLE.cmul _ hp)))
        (IndDegLE.mono (IndDegLE.cmul _ hho) (by norm_num))) (by norm_num))
  rw [hzero y, ite_eq_left hfit] at hev
  set F : (Fin (stgN P0 4) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD j 0
    (y ⟨llo, hj0⟩ * (0 + 1 * ((r' 4 * (alpha.toK U - (((kI 0).toK U + gU8.toK U)
        + r' 3 * algebraMap GF K (Fp.fromI64 1).toGF))) - 1)))
      + (y ⟨llo + 1, hj1⟩ * ((1 - r' 0) * r' 3)) with hF
  set Hf : (Fin (stgN P0 4) → K) → K := fun x =>
    let r' : ℕ → K := fun j => ((outcLzcRest O G).map (stgTabK U hbij Vo.bp cs llo 1 x)).getD j 0
    (r' 1 * r' 3) + (r' 2 * kc.toK U) with hHf
  have hev' : (0 : K) = cubeSum (fun x : Fin (stgN P0 4) → K =>
      eqDrawK llo llo 1 (by omega) y x * F x + y ⟨llo + 2, hj2⟩ * Hf x) - y ⟨llo + 2, hj2⟩ * Cpd := hev
  have hsplit : cubeSum (fun x : Fin (stgN P0 4) → K =>
      eqDrawK llo llo 1 (by omega) y x * F x + y ⟨llo + 2, hj2⟩ * Hf x)
      = cubeSum (fun x : Fin (stgN P0 4) → K => eqDrawK llo llo 1 (by omega) y x * F x)
        + y ⟨llo + 2, hj2⟩ * cubeSum Hf := by
    unfold cubeSum
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hcube := cube_eqDraw_single (M := P0.draws 4) (N := stgN P0 4) llo (by omega) hN y z hyb F
  rw [hsplit, hcube] at hev'
  have hHs' : cubeSum Hf = Hs := rfl
  rw [hHs', hF] at hev'
  dsimp only at hev'
  rw [hy0, hy1, hy2, hk0, hf1, hgK] at hev'
  linear_combination (-1 : K) * hev'

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Lq : ℕ} (xE : ColEx Lq)

/-- **An `A_out` table at `(0…0, ρ)` with lift `0` at `(c, 0)` is `shdOutcAG`.** -/
theorem outc_identAoffG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (Vo : OutcV) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hlc : 0 < Vo.bp.logCols) {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (off mr : ℕ)
    (hlog : (outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0 = 12) :
    stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff off, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0,
          fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12, mr, 0⟩)
      = shdOutcAG U xE O rA iA off w c := by
  have hc : fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12 = rhoC 0 ((outcLay Vo.pub Vo.geo.bLogN).aLog.getD off 0) := by
    rw [hlog]; rfl
  rw [hc]
  exact outc_identAG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c off mr hlog

/-- **PD'S CUBE SUM IS `Σ_c y(c)·w(c)`** over the twelve-bit cube (`d_bits = 12`, lift `0`, `d_pad = 4096`). -/
theorem outc_pd_cubeG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (rA rH iA iH : ℕ) (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (bga : Fp2 × Fp2 × Fp2) (hd : List (List Fp2))
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (hdPad : Vo.pub.dPad = 4096) (hlc : 0 < Vo.bp.logCols) :
    cubeSum (stgSpT U hbij P0 Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) bga hd 3)
      = ∑ c : Fin 12 → Bool, shdOutcAG U xE O rA iA ocC_Y w c
          * ((wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d)).getD (msbIndex 12 c) Fp2.zero).toK U := by
  have hIO_vac : StgCsIODeg U hbij Vo.bp.endpointLogN (fun _ => False) csIO :=
    fun _ _ _ _ _ _ _ _ _ hf => absurd hf id
  have heq := (stgSpT_eval_and_degG U hbij hU xE P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (fun _ => False) csIO w hlt hIO_vac bga hd 3 Vo.pub.dBits 1 2 rfl
    [.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_Y, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_Y 0,
       fixedC (List.replicate Vo.pub.lift Fp2.zero) ++ rhoC 0 Vo.pub.dBits,
       (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 3 + 0), 0⟩,
     .pub (wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d))]
    pdPoly [] (outcDefPD_ok Vo.pub Vo.geo)
    (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
      rcases List.mem_cons.mp ht with rfl | ht; · exact tabPrivOK_pub _ _
      exact absurd ht List.not_mem_nil)
    (fun t ht pt s he => by
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      rcases List.mem_cons.mp ht with rfl | ht; · cases he
      exact absurd ht List.not_mem_nil)
    (fun g => g 0 * g 1)
    (fun vals _ => by unfold pdPoly; rw [Fp2.toK_mul U hU, vg_toK_map, vg_toK_map])
    (fun g hg => IndDegLE.mul (hg 0) (hg 1))).1
  rw [heq]
  rw [hdB, hlift]
  have hN : stgN P0 3 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.dBits + 1 = 13; omega
  have hwl : (wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d)).length = 2 ^ 12 := by
    simp [wTab, hdPad]
  have hfit : tabsFit 12
      [.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_Y, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_Y 0,
         fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
         (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 3 + 0), 0⟩,
       .pub (wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d))] := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hwl
    · exact absurd ht List.not_mem_nil
  simp only [hfit, ↓reduceIte]
  rw [cube_sel_split 12 hN _ (fun w' hw' => by
    show _ * stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1 _ (.pub (wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d))) = 0
    rw [stgTabK_pub_ext1 U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 hN _ w' hw', mul_zero])]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  show stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1 (fun i : Fin (stgN P0 3) => (bit (cptS 12 c i) : K)) (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_Y, Fp2.one)],
      (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_Y 0, fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
      (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 3 + 0), 0⟩)
    * stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 1 (fun i : Fin (stgN P0 3) => (bit (cptS 12 c i) : K)) (.pub (wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d))) = _
  rw [outc_identAoffG U hbij xE hU O Vo rA rH iA iH csIO w hGb hOL hlc hN c ocC_Y _ (by rw [← hldo]; rfl),
    stgTabK_pub_cptS U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w) 12 c hN _ hwl]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **OUT-C'S VERDICT MARGIN IN THE BASE FIELD**, from LZC's define polynomial vanishing at every draw. -/
theorem outc_marginG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (hch : ∀ a ∈ ch, a.Canon) (rA rH iA iH : ℕ)
    (csIO : StgVw Lq → Block.Cm → Block.ZClaim → K) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (hd : List (List Fp2)) (hhd : hd.length = 4)
    (hzero : ∀ y : Fin (P0.draws 4) → K, stgΦB U hbij P0 Vo.bp
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO w)
      (OutcV.bga ch) hd 4 (stgWords U hbij y) = 0)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hllo : Vo.pub.llo = 12)
    (hldo : Vo.pub.ldo = 12) (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (hdPad : Vo.pub.dPad = 4096)
    (hlc : 0 < Vo.bp.logCols)
    {d : ℕ} (P : OutCPublic d) (b : ℕ) (hb : b ≤ 1) (hverd : Vo.pub.verdict = b) (hcc : Vo.pub.c = P.c)
    (hcb : |P.c| ≤ 2 ^ 33) (hlim : Vo.pub.limbs = P.limbs) (hlim7 : P.limbs ≤ 7) (hdd : Vo.pub.d = d)
    (hd4 : d ≤ 4096) (hwl : d ≤ Vo.pub.wDelta.length) (hwD : ∀ i : Fin d, Vo.pub.wDelta.getD i.val 0 = P.wΔ i)
    (hwb : ∀ i, |P.wΔ i| ≤ 32767) :
    sigOf b * limbSum (fun j : Fin P.limbs => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA
        ((outcLay O 14).aOff ocC_LIMB) 12 w (msbBits 12 (32 + j.val)))
      + ((b : GF) + (P.c : GF))
      = ∑ i : Fin d, stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_Y) 12 w
          (msbBits 12 i.val) * (P.wΔ i : GF) := by
  have h1 := outc_lzc_hostG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH csIO
    w hlt hd hhd hzero
  rw [outc_lzc_cubeG U hbij xE hU O P0 Vo hP rA rH iA iH csIO w hGb hOL hllo hlc,
    outc_pd_cubeG U hbij xE hU O P0 Vo hP rA rH iA iH csIO w hlt (OutcV.bga ch) hd hGb hOL hldo hdB hlift hdPad
      hlc] at h1
  rw [hverd, hcc, kc_toK U b P.c hb hcb, hlim] at h1
  -- the positions
  have hdinj : Function.Injective (fun i : Fin d => msbBits 12 i.val) := fun a a' h =>
    Fin.ext (msbBits12_eq_of a.val a'.val (by omega) (by omega) h)
  have hminj : Function.Injective (fun j : Fin P.limbs => msbBits 12 (32 + j.val)) := fun a a' h =>
    Fin.ext (by have := msbBits12_eq_of (32 + a.val) (32 + a'.val) (by omega) (by omega) h; omega)
  have htl : (Vo.pub.wDelta.take Vo.pub.d).length = d := by
    rw [List.length_take, hdd]; omega
  refine ZK60.StageX.margin_host_pd (algebraMap GF K) b P.c
    (fun i : Fin d => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_Y) 12 w
      (msbBits 12 i.val)) P.wΔ (fun i : Fin d => msbBits 12 i.val) hdinj
    (fun c => shdOutcAG U xE O rA iA ocC_Y w c)
    (fun c => ((wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d)).getD (msbIndex 12 c) Fp2.zero).toK U)
    (fun i => shdOutcA_algG U xE O rA iA ocC_Y w _) (fun i => ?_) (fun x hx => ?_)
    (fun j : Fin P.limbs => msbBits 12 (32 + j.val)) hminj (msbBits 12 0)
    (fun z => ((gTab (2 ^ 12) OutcPub.lamBase P.limbs b).getD (msbIndex 12 z) Fp2.zero).toK U)
    (fun z => ((supp 1 (2 ^ 12)).getD (msbIndex 12 z) Fp2.zero).toK U)
    (fun z => shdOutcAG U xE O rA iA ocC_LIMB w z)
    (fun j => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_LIMB) 12 w
      (msbBits 12 (32 + j.val)))
    (fun j => ?_) (fun z hz => ?_) (fun z => ?_) (fun j => shdOutcA_algG U xE O rA iA ocC_LIMB w _) h1.symm
  · -- `Wd` at a live channel
    have hi := i.isLt
    show ((wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d)).getD (msbIndex 12 (msbBits 12 i.val)) Fp2.zero).toK U = _
    rw [msbIndex_msbBits 12 i.val (by omega), wTab_getD_toK U _ _ _ (by omega) (fun _ => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD,
        hwD i]
      have := abs_le.mp (hwb i)
      constructor <;> linarith)]
    rw [htl, ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD, hwD i, map_intCast]
  · -- `Wd` off the live channels
    have hge : ¬ msbIndex 12 x < d := by
      intro hlt'
      exact hx ⟨⟨msbIndex 12 x, hlt'⟩, msbBits_msbIndex 12 x⟩
    have hx4 : msbIndex 12 x < Vo.pub.dPad := by rw [hdPad]; exact lt_of_lt_of_eq (msbIndex_lt 12 x) (by norm_num)
    show ((wTab Vo.pub.dPad (Vo.pub.wDelta.take Vo.pub.d)).getD (msbIndex 12 x) Fp2.zero).toK U = 0
    rw [wTab_getD_toK U _ _ _ hx4 (fun h => absurd (lt_of_lt_of_eq h htl) hge), htl, ite_eq_right hge]
  · -- `Gm` at a margin limb
    have hj := j.isLt
    show ((gTab (2 ^ 12) OutcPub.lamBase P.limbs b).getD (msbIndex 12 (msbBits 12 (32 + j.val))) Fp2.zero).toK U = _
    rw [msbIndex_msbBits 12 (32 + j.val) (by omega), gTab_getD_toK U hU _ _ _ _ _ (by omega) hlim7,
      ite_eq_left (by unfold OutcPub.lamBase; omega)]
    unfold OutcPub.lamBase
    rw [show 32 + j.val - 32 = j.val by omega]
  · -- `Gm` off the margin limbs
    have hge : ¬ (OutcPub.lamBase ≤ msbIndex 12 z ∧ msbIndex 12 z < OutcPub.lamBase + P.limbs) := by
      rintro ⟨h1', h2'⟩
      unfold OutcPub.lamBase at h1' h2'
      exact hz ⟨⟨msbIndex 12 z - 32, by omega⟩, by
        show msbBits 12 (32 + (msbIndex 12 z - 32)) = z
        rw [show 32 + (msbIndex 12 z - 32) = msbIndex 12 z by omega, msbBits_msbIndex]⟩
    show ((gTab (2 ^ 12) OutcPub.lamBase P.limbs b).getD (msbIndex 12 z) Fp2.zero).toK U = 0
    rw [gTab_getD_toK U hU _ _ _ _ _ (msbIndex_lt 12 z) hlim7, ite_eq_right hge]
  · -- `u0`
    show ((supp 1 (2 ^ 12)).getD (msbIndex 12 z) Fp2.zero).toK U = _
    rw [supp_getD_toK U _ _ _ (msbIndex_lt 12 z)]
    by_cases h0 : z = msbBits 12 0
    · rw [ite_eq_left h0, h0, msbIndex_msbBits 12 0 (by norm_num), ite_eq_left (by norm_num)]
    · rw [ite_eq_right h0, ite_eq_right]
      intro hlt'
      apply h0
      rw [← msbBits_msbIndex 12 z, show msbIndex 12 z = 0 by omega]

end Sec

/-! ## Non-vacuity -/

/-- Premises (failure control): at `L ≥ 2^20` S's salted extractor reads no column from the empty log. Honest: it reads
an opened column, and this file's twins read it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (c : ColR 6) (rb : Option (List UInt8)),
    cxS tag L h64 1 6 [] rb 0 ≠ c.1
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (iA : ℕ) (v : StgVw L),
      shdOutcLimbG (1 : GF) (cxS tag L h64) O iA v
        = stgPlBG (1 : GF) (cxS tag L h64) ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB)
          12 v

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, fun tag h64 c rb => SWOutA.fx_nil_ne tag h64 c rb⟩,
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun _ _ _ _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutD
