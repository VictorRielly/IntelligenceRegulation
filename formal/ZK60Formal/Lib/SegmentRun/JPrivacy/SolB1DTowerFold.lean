/-
Native tower fold vectors and coefficient messages at the existing bit-table model.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerBase
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFoldEnd
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerBlk

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase
  (towerBaseWords_length towerBaseWords_getD towerBaseWords_canon towerBase_dot_words)
open private dot_append_toK productCoefficients_cube_and_eval productCoefficients_canon
  halfK halfK_two toK_halfScale toK_fp uTail_foldl_toK uAt_canon
  maskCoefficients_canon stepCoefficients_canon toK_qpAdd toK_qpScale
  from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal
open private uAt uPrefix uTail halfScale fp maskCoefficients qpAdd qpScale stepCoefficients transmitted
  from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
open private fixture from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
open private proveMaskedFold_unpack from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerBlk

/-- Native row-major words, ordered by the most significant row bit first. -/
noncomputable def towerFoldWords {n : ℕ} : (d : ℕ) → ZK60.B6b.BitTab shdP_K d n → List Fp2
  | 0, T => idealExtWords (T default)
  | d + 1, T => towerFoldWords d (fun b => T (Fin.cons false b)) ++
      towerFoldWords d (fun b => T (Fin.cons true b))

theorem towerFoldWords_length {n : ℕ} : ∀ (d : ℕ) (T : ZK60.B6b.BitTab shdP_K d n),
    (towerFoldWords d T).length = 2 ^ d * n
  | 0, T => by rw [towerFoldWords,towerBaseWords_length]; simp
  | d + 1, T => by
    rw [towerFoldWords,List.length_append,towerFoldWords_length,towerFoldWords_length,pow_succ]
    ring

theorem towerFoldWords_canon {n : ℕ} : ∀ (d : ℕ) (T : ZK60.B6b.BitTab shdP_K d n),
    ∀ x ∈ towerFoldWords d T, x.Canon
  | 0, T => towerBaseWords_canon _
  | d + 1, T => by
    intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact towerFoldWords_canon d _ x hl
    · exact towerFoldWords_canon d _ x hr

/-- Native pointwise interpolation agrees with bit-table interpolation. -/
theorem towerFold_interp_words {n : ℕ} : ∀ (d : ℕ) (A B : ZK60.B6b.BitTab shdP_K d n) (x : Fp2),
    List.zipWith (fun a b : Fp2 => a.add (x.mul (b.sub a))) (towerFoldWords d A) (towerFoldWords d B) =
      towerFoldWords d (fun b c => A b c + x.toK shdP_U * (B b c - A b c))
  | 0, A, B, x => by
    change List.zipWith _ (idealExtWords (A default)) (idealExtWords (B default)) = idealExtWords _
    apply List.ext_getElem
    · rw [List.length_zipWith,towerBaseWords_length,towerBaseWords_length,towerBaseWords_length,Nat.min_self]
    intro i hi hj
    simp only [List.getElem_zipWith,idealExtWords,List.getElem_ofFn]
    apply Fp2.toK_injective shdP_U shdP_hU (Fp2.canon_add _ _) (ofK_canon shdP_U shdP_hbij _)
    rw [Fp2.toK_add shdP_U _ _ (ofK_canon shdP_U shdP_hbij _) (Fp2.canon_mul _ _),
      Fp2.toK_mul shdP_U shdP_hU,Fp2.toK_sub shdP_U _ _
        (ofK_canon shdP_U shdP_hbij _) (ofK_canon shdP_U shdP_hbij _),toK_ofK,toK_ofK,toK_ofK]
  | d + 1, A, B, x => by
    rw [towerFoldWords,towerFoldWords,List.zipWith_append
      (by rw [towerFoldWords_length,towerFoldWords_length]),towerFold_interp_words,towerFold_interp_words]
    rfl

/-- The original list split is precisely the retained table's top-bit fold. -/
theorem towerFold_shrink_words {n d : ℕ} (T : ZK60.B6b.BitTab shdP_K (d + 1) n) (x : Fp2) :
    shrink (towerFoldWords (d + 1) T) x = towerFoldWords d (ZK60.B6b.shrinkT (x.toK shdP_U) T) := by
  unfold shrink
  rw [towerFoldWords,List.length_append,towerFoldWords_length,towerFoldWords_length]
  have hh : (2 ^ d * n + 2 ^ d * n) / 2 = 2 ^ d * n := by omega
  rw [hh]
  dsimp only
  rw [List.take_left' (towerFoldWords_length d _),List.drop_left' (towerFoldWords_length d _),towerFold_interp_words]
  rfl

/-- The original list dot product equals the retained bit-table sum of products. -/
theorem towerFold_dot_words {n : ℕ} : ∀ (d : ℕ) (C V : ZK60.B6b.BitTab shdP_K d n),
    (dot (towerFoldWords d C) (towerFoldWords d V)).toK shdP_U = ZK60.B6b.tabSum C V
  | 0, C, V => by
    rw [towerFoldWords,towerFoldWords,towerBase_dot_words,toK_ofK]
    exact (Fintype.sum_subsingleton (fun b : Fin 0 → Bool => ∑ c : Fin n, C b c * V b c) default).symm
  | d + 1, C, V => by
    rw [towerFoldWords,towerFoldWords,dot_append_toK shdP_U shdP_hU
      (by rw [towerFoldWords_length,towerFoldWords_length]),towerFold_dot_words,towerFold_dot_words]
    unfold ZK60.B6b.tabSum
    rw [ZK60.B6b.sum_bits_succ]
    simp only [Finset.sum_add_distrib]

/-- Read the native constant, linear and quadratic coefficients in the actual field. -/
noncomputable def towerFoldQuadratic (p : Quadratic) : shdP_K × shdP_K × shdP_K :=
  (p.1.toK shdP_U,p.2.1.toK shdP_U,p.2.2.toK shdP_U)

/-- Three evaluations determine these degree-two coefficient triples. -/
theorem towerFold_quadratic_unique (a b : shdP_K × shdP_K × shdP_K)
    (he : ∀ z : shdP_K, a.1 + z * (a.2.1 + z * a.2.2) = b.1 + z * (b.2.1 + z * b.2.2)) : a = b := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  simp only [zero_mul,add_zero] at h0
  have htwo : (2 : shdP_K) ≠ 0 := by
    intro h
    have hh := halfK_two (K := shdP_K)
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  have hq : 2 * (a.2.2 - b.2.2) = 0 := by linear_combination h2 - 2 * h1 + h0
  have hq' := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left htwo)
  have hl : a.2.1 = b.2.1 := by
    rw [hq'] at h1
    linear_combination h1 - h0
  exact Prod.ext h0 (Prod.ext hl hq')

/-- The original native coefficient producer is the EXACT retained product round.
This compares semantics at three field values, never two recursive implementations by reduction. -/
theorem towerFold_product_words {n d : ℕ} (C V : ZK60.B6b.BitTab shdP_K (d + 1) n) :
    towerFoldQuadratic (productCoefficients (towerFoldWords (d + 1) C) (towerFoldWords (d + 1) V)) =
      ZK60.B6b.prodRound C V := by
  apply towerFold_quadratic_unique
  intro z
  have hlenC : (towerFoldWords (d + 1) C).length = 2 * (2 ^ d * n) := by
    rw [towerFoldWords_length,pow_succ]; ring
  have hlenV : (towerFoldWords (d + 1) V).length = 2 * (2 ^ d * n) := by
    rw [towerFoldWords_length,pow_succ]; ring
  have he := (productCoefficients_cube_and_eval shdP_U shdP_hU
    (towerFoldWords (d + 1) C) (towerFoldWords (d + 1) V) (ofK shdP_U shdP_hbij z) (2 ^ d * n)
    hlenC hlenV (towerFoldWords_canon _ _) (towerFoldWords_canon _ _)).2
  rw [toK_ofK,towerFold_shrink_words,towerFold_shrink_words,towerFold_dot_words,toK_ofK] at he
  exact he.trans (ZK60.B6b.foldRoundAt_prodRound C V z).symm

/-- Native zero-padded word lookup equals the retained U-word reader. -/
theorem towerFold_uWord (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (j : ℕ) :
    ((idealExtWords U).getD j Fp2.zero).toK shdP_U = ZK60.B6b.uWord U j := by
  by_cases hj : j < 2 * k + 1
  · rw [towerBaseWords_getD U j hj,toK_ofK,ZK60.B6b.uWord,dite_eq_left hj]
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [towerBaseWords_length]; omega),
      Option.getD_none,Fp2.toK_zero,ZK60.B6b.uWord,dite_eq_right hj]

/-- Original U prefix at the exact native challenge list, with no nonzero condition. -/
theorem towerFold_uPrefix (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (pt : List Fp2) :
    (uPrefix (idealExtWords U) pt).toK shdP_U =
      ZK60.B6b.uPrefix k (fun j => (pt.getD j Fp2.zero).toK shdP_U) U pt.length := by
  rw [TowerFoldEnd.uPrefix_toK shdP_U shdP_hU _ (towerBaseWords_canon U) pt]
  simp only [ZK60.B6b.uPre,ZK60.B6b.uPrefix,towerFold_uWord]

/-- Original U Boolean-tail accumulator equals the retained tail, at every offset. -/
theorem towerFold_uTail (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (i : ℕ) :
    (uTail (idealExtWords U) k i).toK shdP_U = ZK60.B6b.uTail k U i := by
  unfold uTail
  rw [uTail_foldl_toK shdP_U _ Fp2.zero Fp2.canon_zero (by
    intro ab hab
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hab
    exact uAt_canon (towerBaseWords_canon U) _),Fp2.toK_zero,zero_add,List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  unfold ZK60.B6b.uTail
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.comp_apply,uAt,towerFold_uWord]
  congr 1 <;> congr 1 <;> omega

/-- The native half-scale word is the actual inverse of two. -/
theorem towerFold_half : halfK (K := shdP_K) = (2 : shdP_K)⁻¹ := by
  have hn : (2 : shdP_K) ≠ 0 := by
    intro h
    have hh := halfK_two (K := shdP_K)
    rw [h,zero_mul] at hh
    exact zero_ne_one hh
  apply mul_left_cancel₀ hn
  rw [halfK_two,mul_inv_cancel₀ hn]

/-- The ORIGINAL emitted mask sum is the existing retained U total. -/
theorem towerFold_mask_total (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (hp : 2 ^ k < 2 ^ 64) :
    maskCubeSum k (idealExtWords U) = ofK shdP_U shdP_hbij (ZK60.B6b.uTotal k U) := by
  apply Fp2.toK_injective shdP_U shdP_hU (FoldTotal.maskCubeSum_canon _ _) (ofK_canon shdP_U shdP_hbij _)
  unfold maskCubeSum
  rw [Fp2.toK_add shdP_U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
    Fp2.toK_mul shdP_U shdP_hU,Fp2.toK_mul shdP_U shdP_hU,toK_halfScale shdP_U,
    toK_fp shdP_U _ hp,towerFold_half,towerFold_uWord,towerFold_uTail,toK_ofK]
  simp only [Nat.cast_pow,Nat.cast_ofNat,ZK60.B6b.uTotal]

/-- All native U-round coefficients agree with the retained round at the SAME prefix. -/
theorem towerFold_mask_round (k : ℕ) (U : Fin (2 * k + 1) → shdP_K) (pt : List Fp2)
    (hp : 2 ^ k < 2 ^ 64) :
    towerFoldQuadratic (maskCoefficients k (idealExtWords U) pt) =
      ZK60.B6b.uRound k (fun j => (pt.getD j Fp2.zero).toK shdP_U) U pt.length := by
  have hs : 2 ^ (k - pt.length - 1) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hp
  unfold towerFoldQuadratic maskCoefficients
  dsimp only
  rw [Fp2.toK_add shdP_U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _)]
  simp only [Fp2.toK_mul shdP_U shdP_hU,toK_halfScale shdP_U,toK_fp shdP_U _ hs,
    towerFold_half,towerFold_uPrefix,towerFold_uTail,uAt,towerFold_uWord,Nat.cast_pow,Nat.cast_ofNat]
  unfold ZK60.B6b.uRound
  simp only [Nat.add_comm 1 (2 * pt.length),Nat.add_comm 2 (2 * pt.length)]

/-- The retained masked coefficient triple, before choosing its two wire words. -/
noncomputable def towerFoldMaskedQuad (eps : shdP_K) (g m : shdP_K × shdP_K × shdP_K) : shdP_K × shdP_K × shdP_K :=
  (eps * g.1 + m.1,eps * g.2.1 + m.2.1,eps * g.2.2 + m.2.2)

/-- The original native scaling and addition preserve every coefficient. -/
theorem towerFold_quad_linear (p m : Quadratic) (eps : Fp2)
    (hm : m.1.Canon ∧ m.2.1.Canon ∧ m.2.2.Canon) :
    towerFoldQuadratic (qpAdd (qpScale p eps) m) =
      towerFoldMaskedQuad (eps.toK shdP_U) (towerFoldQuadratic p) (towerFoldQuadratic m) := by
  obtain ⟨h0,h1,h2⟩ := toK_qpAdd shdP_U (qpScale p eps) m
    ⟨Fp2.canon_mul _ _,Fp2.canon_mul _ _,Fp2.canon_mul _ _⟩ hm
  obtain ⟨hs0,hs1,hs2⟩ := toK_qpScale shdP_U shdP_hU p eps
  apply Prod.ext
  · exact h0.trans (congrArg (fun z => z + m.1.toK shdP_U) hs0)
  · apply Prod.ext
    · exact h1.trans (congrArg (fun z => z + m.2.1.toK shdP_U) hs1)
    · exact h2.trans (congrArg (fun z => z + m.2.2.toK shdP_U) hs2)

/-- ALL coefficients of one original native round equal the retained masked round. -/
theorem towerFold_step_quadratic {n d : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (C V : ZK60.B6b.BitTab shdP_K (d + 1) n) (eps : Fp2) (pt : List Fp2)
    (sum : Fp2) (tr : Tr) (pads : List Fp2) (hp : 2 ^ k < 2 ^ 64) :
    towerFoldQuadratic (stepCoefficients k (idealExtWords U) eps
      ⟨pt,sum,tr,towerFoldWords (d + 1) C,towerFoldWords (d + 1) V,pads⟩) =
      towerFoldMaskedQuad (eps.toK shdP_U) (ZK60.B6b.prodRound C V)
        (ZK60.B6b.uRound k (fun j => (pt.getD j Fp2.zero).toK shdP_U) U pt.length) := by
  unfold stepCoefficients
  rw [towerFold_quad_linear _ _ eps (maskCoefficients_canon _ _ _),
    towerFold_product_words,towerFold_mask_round k U pt hp]

/-- The original constant/quadratic wire pair reconstructed from retained coefficients. -/
noncomputable def towerFoldMessage (eps : shdP_K) (g m : shdP_K × shdP_K × shdP_K) : Fp2 × Fp2 :=
  (ofK shdP_U shdP_hbij (eps * g.1 + m.1),ofK shdP_U shdP_hbij (eps * g.2.2 + m.2.2))

/-- Exact ORIGINAL native transmitted words, including a zero mixing challenge. -/
theorem towerFold_step_message {n d : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (C V : ZK60.B6b.BitTab shdP_K (d + 1) n) (eps : Fp2) (pt : List Fp2)
    (sum : Fp2) (tr : Tr) (pads : List Fp2) (hp : 2 ^ k < 2 ^ 64) :
    transmitted (stepCoefficients k (idealExtWords U) eps
      ⟨pt,sum,tr,towerFoldWords (d + 1) C,towerFoldWords (d + 1) V,pads⟩) =
      towerFoldMessage (eps.toK shdP_U) (ZK60.B6b.prodRound C V)
        (ZK60.B6b.uRound k (fun j => (pt.getD j Fp2.zero).toK shdP_U) U pt.length) := by
  have hq := towerFold_step_quadratic k U C V eps pt sum tr pads hp
  have hc := stepCoefficients_canon k (idealExtWords U) eps
    ⟨pt,sum,tr,towerFoldWords (d + 1) C,towerFoldWords (d + 1) V,pads⟩
  apply Prod.ext
  · apply Fp2.toK_injective shdP_U shdP_hU hc.1 (ofK_canon shdP_U shdP_hbij _)
    rw [toK_ofK]
    exact congrArg Prod.fst hq
  · apply Fp2.toK_injective shdP_U shdP_hU hc.2.2 (ofK_canon shdP_U shdP_hbij _)
    rw [toK_ofK]
    exact congrArg (fun p => p.2.2) hq

/-- Only the already bound challenge prefix affects a retained U round. -/
theorem towerFold_uRound_congr (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (rho rho' : ℕ → shdP_K) (i : ℕ) (he : ∀ j < i, rho j = rho' j) :
    ZK60.B6b.uRound k rho U i = ZK60.B6b.uRound k rho' U i := by
  have hp : ZK60.B6b.uPrefix k rho U i = ZK60.B6b.uPrefix k rho' U i := by
    unfold ZK60.B6b.uPrefix
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (Finset.mem_range.mp hj)]
  unfold ZK60.B6b.uRound
  rw [hp]

/-- Exact retained word list at a fixed public sequence of fold challenges. -/
noncomputable def towerFoldMessages {n : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (eps : shdP_K) (rho : ℕ → shdP_K) :
    (d : ℕ) → ZK60.B6b.BitTab shdP_K d n → ZK60.B6b.BitTab shdP_K d n → ℕ → List (Fp2 × Fp2)
  | 0, _, _, _ => []
  | d + 1, C, V, i =>
      towerFoldMessage eps (ZK60.B6b.prodRound C V) (ZK60.B6b.uRound k rho U i) ::
        towerFoldMessages k U eps rho d (ZK60.B6b.shrinkT (rho i) C) (ZK60.B6b.shrinkT (rho i) V) (i + 1)

/-- The retained list is exactly the existing `tabRounds` / `uRound` view,
in the original wire order. -/
theorem towerFoldMessages_tabRounds {n : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (eps : shdP_K) (rho : ℕ → shdP_K) :
    ∀ (d : ℕ) (C V : ZK60.B6b.BitTab shdP_K d n) (i : ℕ),
      towerFoldMessages k U eps rho d C V i = List.ofFn (fun j : Fin d =>
        towerFoldMessage eps (ZK60.B6b.tabRounds d C V (fun t => rho (i + t)) j.val)
          (ZK60.B6b.uRound k rho U (i + j.val)))
  | 0, C, V, i => by rw [towerFoldMessages,List.ofFn_zero]
  | d + 1, C, V, i => by
    rw [towerFoldMessages,List.ofFn_succ]
    apply congrArg₂ List.cons
    · rw [ZK60.B6b.tabRounds]
      simp only [Fin.val_zero,Nat.add_zero,ite_true]
    · rw [towerFoldMessages_tabRounds]
      apply congrArg List.ofFn
      funext j
      simp only [Fin.val_succ,ZK60.B6b.tabRounds,Nat.add_one_ne_zero,ite_false,
        Nat.add_sub_cancel,Nat.add_zero]
      have hr : (fun t => rho (i + 1 + t)) = (fun t => rho (i + (t + 1))) := by
        funext t
        congr 1
        omega
      rw [hr,show i + 1 + j.val = i + (j.val + 1) by omega]

/-- A prefix of the original full point has exactly the same field-valued draws. -/
theorem towerFold_prefix_rho (pt xs : List Fp2) (rho : ℕ → shdP_K)
    (hr : ∀ j < (pt ++ xs).length, ((pt ++ xs).getD j Fp2.zero).toK shdP_U = rho j) :
    ∀ j < pt.length, (pt.getD j Fp2.zero).toK shdP_U = rho j := by
  intro j hj
  have h := hr j (by rw [List.length_append]; omega)
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj] using h

/-- The original next draw is at the first unbound position of the full point. -/
theorem towerFold_next_rho (pt xs : List Fp2) (x : Fp2) (rho : ℕ → shdP_K)
    (hr : ∀ j < ((pt ++ [x]) ++ xs).length, (((pt ++ [x]) ++ xs).getD j Fp2.zero).toK shdP_U = rho j) :
    x.toK shdP_U = rho pt.length := by
  have h := hr pt.length (by simp only [List.length_append,List.length_singleton]; omega)
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp),
    List.getElem?_append_right (le_refl pt.length),Nat.sub_self] at h
  exact h

/-- Successful original rounds return their actual transmitted coefficients. -/
theorem towerFold_makeRound_word (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (st next : RoundState) (word : Fp2 × Fp2)
    (ho : makeRound H k u eps st = some (word,next)) :
    word = transmitted (stepCoefficients k u eps st) := by
  dsimp only [makeRound] at ho
  split at ho
  · cases ho
  · split at ho
    · cases ho
    · exact (Prod.mk.inj (Option.some.inj ho)).1.symm

/-- Normalize only the coefficient/data fields, never the entire native state or run. -/
theorem towerFold_step_message_at {n d : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (C V : ZK60.B6b.BitTab shdP_K (d + 1) n) (eps : Fp2) (st : RoundState)
    (hc : st.coeff = towerFoldWords (d + 1) C) (hd : st.data = towerFoldWords (d + 1) V)
    (hp : 2 ^ k < 2 ^ 64) :
    transmitted (stepCoefficients k (idealExtWords U) eps st) =
      towerFoldMessage (eps.toK shdP_U) (ZK60.B6b.prodRound C V)
        (ZK60.B6b.uRound k (fun j => (st.point.getD j Fp2.zero).toK shdP_U) U st.point.length) := by
  change transmitted (qpAdd (qpScale (productCoefficients st.coeff st.data) eps)
    (maskCoefficients k (idealExtWords U) st.point)) = _
  rw [hc,hd]
  exact towerFold_step_message k U C V eps st.point st.sum st.tr st.pads hp

/-- Every ORIGINAL native round message agrees with the retained list, at ANY
field-valued representation of the SAME final point. Source field normal forms
are intermediate representations; final-point prefix alignment is derived. -/
theorem towerFold_rounds_messages {n : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (hp : 2 ^ k < 2 ^ 64) (rho : ℕ → shdP_K) :
    ∀ (d : ℕ) (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (st : RoundState) (H : HIn → Dig)
      (words : List (Fp2 × Fp2)) (final : RoundState),
      st.coeff = towerFoldWords d C → st.data = towerFoldWords d V →
      makeRounds H k (idealExtWords U) eps d st = some (words,final) →
      (∀ j < final.point.length, (final.point.getD j Fp2.zero).toK shdP_U = rho j) →
      words = towerFoldMessages k U (eps.toK shdP_U) rho d C V st.point.length := by
  intro d
  induction d with
  | zero =>
    intro C V eps st H words final hc hd hok hr
    rw [makeRounds] at hok
    have h := (Prod.mk.inj (Option.some.inj hok)).1
    rw [towerFoldMessages]
    exact h.symm
  | succ d ih =>
    intro C V eps st H words final hc hd hok hr
    have hfull := hok
    rw [makeRounds] at hok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hok
    obtain ⟨⟨word,next⟩,hone,⟨rest,fin⟩,hrec,hres⟩ := hok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hres)
    obtain ⟨xs,hpt,hmore⟩ := TowerFoldEnd.makeRounds_shrink H k (idealExtWords U) eps
      (d + 1) st fin (word :: rest) hfull
    have hprefix : ∀ j < st.point.length, (st.point.getD j Fp2.zero).toK shdP_U = rho j := by
      apply towerFold_prefix_rho st.point xs rho
      rw [← hpt]
      exact hr
    have hword := (towerFold_makeRound_word H k (idealExtWords U) eps st next word hone).trans
      (towerFold_step_message_at k U C V eps st hc hd hp)
    rw [towerFold_uRound_congr k U _ rho st.point.length hprefix] at hword
    obtain ⟨x,hadv,hnpt,hnC,hnV,hnPads⟩ := makeRound_replays H k (idealExtWords U) eps st next word hone
    rw [hc,towerFold_shrink_words] at hnC
    rw [hd,towerFold_shrink_words] at hnV
    have hrest := ih _ _ eps next H rest fin hnC hnV hrec hr
    obtain ⟨ys,hpnext,hother⟩ := TowerFoldEnd.makeRounds_shrink H k (idealExtWords U) eps d next fin rest hrec
    have hx : x.toK shdP_U = rho st.point.length := by
      apply towerFold_next_rho st.point ys x rho
      rw [← hnpt,← hpnext]
      exact hr
    rw [hnpt,List.length_append,List.length_singleton,hx] at hrest
    rw [towerFoldMessages,hword,hrest]

/-- No public-point premise remains when the SAME native final point is read directly. -/
theorem towerFold_rounds_native {n d : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (hp : 2 ^ k < 2 ^ 64) (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (pt : List Fp2)
    (sum : Fp2) (tr : Tr) (pads : List Fp2) (H : HIn → Dig)
    (words : List (Fp2 × Fp2)) (final : RoundState)
    (hok : makeRounds H k (idealExtWords U) eps d
      ⟨pt,sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩ = some (words,final)) :
    words = towerFoldMessages k U (eps.toK shdP_U)
      (fun j => (final.point.getD j Fp2.zero).toK shdP_U) d C V pt.length :=
  towerFold_rounds_messages k U hp _ d C V eps
    ⟨pt,sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩ H words final rfl rfl hok (fun _ _ => rfl)

/-- COMPLETE original round list in the existing retained `tabRounds` order. -/
theorem towerFold_rounds_tabRounds {n d : ℕ} (k : ℕ) (U : Fin (2 * k + 1) → shdP_K)
    (hp : 2 ^ k < 2 ^ 64) (C V : ZK60.B6b.BitTab shdP_K d n) (eps : Fp2) (pt : List Fp2)
    (sum : Fp2) (tr : Tr) (pads : List Fp2) (H : HIn → Dig)
    (words : List (Fp2 × Fp2)) (final : RoundState)
    (hok : makeRounds H k (idealExtWords U) eps d
      ⟨pt,sum,tr,towerFoldWords d C,towerFoldWords d V,pads⟩ = some (words,final)) :
    words = List.ofFn (fun i : Fin d => towerFoldMessage (eps.toK shdP_U)
      (ZK60.B6b.tabRounds d C V (fun j => (final.point.getD (pt.length + j) Fp2.zero).toK shdP_U) i.val)
      (ZK60.B6b.uRound k (fun j => (final.point.getD j Fp2.zero).toK shdP_U) U (pt.length + i.val))) :=
  (towerFold_rounds_native k U hp C V eps pt sum tr pads H words final hok).trans
    (towerFoldMessages_tabRounds k U (eps.toK shdP_U) _ d C V pt.length)

/-- The complete original fold packet from ONLY the existing retained scalar
and retained ordered coefficient pairs. -/
noncomputable def towerFoldProofOfView {k : ℕ}
    (vw : shdP_K × (Fin k → shdP_K × shdP_K)) : FoldP :=
  ⟨ofK shdP_U shdP_hbij vw.1,List.ofFn fun i =>
    (ofK shdP_U shdP_hbij (vw.2 i).1,ofK shdP_U shdP_hbij (vw.2 i).2)⟩

/-- A successful ORIGINAL masked-fold sender is the complete retained packet.
The two padded source serialization facts are intermediate producer facts;
their deployed row-major instantiation remains a separate construction. -/
theorem towerFold_sender_view (H : HIn → Dig) (s : Shp) (coeff data pads : List Fp2)
    (U : Fin (2 * s.rowVars + 1) → shdP_K) (hp : 2 ^ s.rowVars < 2 ^ 64)
    (C V : ZK60.B6b.BitTab shdP_K s.rowVars s.width)
    (hC : padded s coeff = towerFoldWords s.rowVars C) (hV : padded s data = towerFoldWords s.rowVars V)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads (idealExtWords U) start = some (p,out)) :
    ∃ (eps target : Fp2) (tr : Tr),
      start (ofK shdP_U shdP_hbij (ZK60.B6b.uTotal s.rowVars U)) = some (eps,target,tr) ∧
      p = towerFoldProofOfView (ZK60.B6b.uTotal s.rowVars U,fun i : Fin s.rowVars =>
        let rho := fun j => (out.point.getD j Fp2.zero).toK shdP_U
        let g := ZK60.B6b.tabRounds s.rowVars C V rho i.val
        let m := ZK60.B6b.uRound s.rowVars rho U i.val
        (eps.toK shdP_U * g.1 + m.1,eps.toK shdP_U * g.2.2 + m.2.2)) := by
  obtain ⟨eps,target,tr,words,hstart,hm,hpEq⟩ := proveMaskedFold_unpack H s coeff data pads (idealExtWords U) start p out hok
  have hw := towerFold_rounds_messages s.rowVars U hp
    (fun j => (out.point.getD j Fp2.zero).toK shdP_U) s.rowVars C V eps
    ⟨[],target,tr,padded s coeff,padded s data,
      pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩ H words out hC hV hm (fun _ _ => rfl)
  rw [towerFoldMessages_tabRounds] at hw
  simp only [List.length_nil,Nat.zero_add] at hw
  refine ⟨eps,target,tr,?_,?_⟩
  · rw [← towerFold_mask_total s.rowVars U hp]
    exact hstart
  · rw [hpEq,towerFold_mask_total s.rowVars U hp,hw]
    rfl

/-- Iterated native shrinking yields the retained table's final row. -/
theorem towerFold_foldl_words {n : ℕ} : ∀ (d : ℕ) (T : ZK60.B6b.BitTab shdP_K d n)
    (xs : List Fp2), xs.length = d →
    xs.foldl shrink (towerFoldWords d T) = idealExtWords
      (ZK60.B6b.tabFold d T (fun j => (xs.getD j Fp2.zero).toK shdP_U))
  | 0, T, xs, hl => by
    have hx : xs = [] := List.length_eq_zero_iff.mp hl
    rw [hx,List.foldl_nil,towerFoldWords,ZK60.B6b.tabFold]
  | d + 1, T, [], hl => by simp only [List.length_nil] at hl; omega
  | d + 1, T, x :: xs, hl => by
    have hxs : xs.length = d := by simp only [List.length_cons] at hl; omega
    rw [List.foldl_cons,towerFold_shrink_words,towerFold_foldl_words d _ xs hxs,ZK60.B6b.tabFold]
    simp only [List.getD_cons_zero,List.getD_cons_succ]

/-- The native point grows by exactly one draw for each successful round. -/
theorem towerFold_point_length (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ∀ (d : ℕ) (st final : RoundState) (words : List (Fp2 × Fp2)),
      makeRounds H k u eps d st = some (words,final) → final.point.length = st.point.length + d := by
  intro d
  induction d with
  | zero =>
    intro st final words hok
    rw [makeRounds] at hok
    have he := (Prod.mk.inj (Option.some.inj hok)).2
    rw [← he,Nat.add_zero]
  | succ d ih =>
    intro st final words hok
    rw [makeRounds] at hok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hok
    obtain ⟨⟨word,next⟩,hone,⟨rest,fin⟩,hrec,hres⟩ := hok
    have hf := (Prod.mk.inj (Option.some.inj hres)).2
    obtain ⟨x,hadv,hpt,hother⟩ := makeRound_replays H k u eps st next word hone
    have hl := ih next fin rest hrec
    rw [hpt,List.length_append,List.length_singleton] at hl
    rw [← hf,hl]
    omega

/-- ORIGINAL folded coefficient, data AND pad arrays are the exact retained
final rows. This is the native carry source used by the next switch. -/
theorem towerFold_carry_native {n Q d : ℕ} (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (C V : ZK60.B6b.BitTab shdP_K d n) (P : ZK60.B6b.BitTab shdP_K d Q)
    (sum : Fp2) (tr : Tr) (words : List (Fp2 × Fp2)) (final : RoundState)
    (hok : makeRounds H k u eps d
      ⟨[],sum,tr,towerFoldWords d C,towerFoldWords d V,towerFoldWords d P⟩ = some (words,final)) :
    let rho := fun j => (final.point.getD j Fp2.zero).toK shdP_U
    final.coeff = idealExtWords (ZK60.B6b.tabFold d C rho) ∧
      final.data = idealExtWords (ZK60.B6b.tabFold d V rho) ∧
      final.pads = idealExtWords (ZK60.B6b.tabFold d P rho) := by
  intro rho
  obtain ⟨xs,hpt,hC,hV,hP⟩ := TowerFoldEnd.makeRounds_shrink H k u eps d _ final words hok
  simp only [List.nil_append] at hpt
  have hl := towerFold_point_length H k u eps d _ final words hok
  simp only [List.length_nil,Nat.zero_add] at hl
  have hx : xs.length = d := by rw [← hpt]; exact hl
  rw [hC,hV,hP,towerFold_foldl_words d C xs hx,towerFold_foldl_words d V xs hx,towerFold_foldl_words d P xs hx]
  dsimp only [rho]
  rw [hpt]
  exact ⟨rfl,rfl,rfl⟩

/-- The same retained final row at the actual embedded source matrix is the
existing rowFold used by carryCells; no coefficient-family premise is added. -/
theorem towerFold_embedded_row {r n d : ℕ} (iota : Fin r → Fin d → Bool)
    (D : Fin r → Fin n → shdP_K) (rho : ℕ → shdP_K) :
    ZK60.B6b.tabFold d (ZK60.B6b.embedRows iota D) rho =
      ZK60.B6b.rowFold (fun j => ZK60.B6b.rowEqWeight d rho (iota j)) D := by
  funext c
  rw [ZK60.B6b.tabFold_eq,ZK60.B6b.sum_embedRows_mul]
  rfl

/-- Component non-vacuity includes actual native nonzero/zero-mixing senders
and the universal transmitted-word reconstruction at the existing one-bit table. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises wrong := wrong = false
  honestAccepts wrong :=
    fixture 3 wrong = some ((fp 41,fp 23),fp 213,[fp 9],[fp 27]) ∧
    fixture 0 wrong = some ((fp 11,fp 17),fp 105,[fp 9],[fp 27]) ∧
    ∀ (C V : ZK60.B6b.BitTab shdP_K 1 1) (U : Fin 3 → shdP_K) (eps : Fp2),
      transmitted (stepCoefficients 1 (idealExtWords U) eps
        ⟨[],Fp2.zero,Tr.new (fun _ => zeroDig) [],towerFoldWords 1 C,towerFoldWords 1 V,[]⟩) =
      towerFoldMessage (eps.toK shdP_U) (ZK60.B6b.prodRound C V)
        (ZK60.B6b.uRound 1 (fun j => (([] : List Fp2).getD j Fp2.zero).toK shdP_U) U 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨false,rfl,ProverFold.maskedFold_fixture.1,ProverFold.maskedFold_fixture.2.1,
    fun C V U eps => towerFold_step_message 1 U C V eps [] Fp2.zero _ [] (by decide)⟩

/-- The native false-target sender rejects; changing one retained coefficient
changes the ORIGINAL transmitted word pair at a nonzero mixing challenge. -/
theorem nonVacuity_discriminates : fixture 3 true = none ∧
    towerFoldMessage 1 (0,0,0) (0,0,0) ≠ towerFoldMessage 1 (1,0,0) (0,0,0) := by
  refine ⟨ProverFold.maskedFold_fixture.2.2,?_⟩
  intro he
  have h := congrArg (fun w : Fp2 × Fp2 => w.1.toK shdP_U) he
  change (ofK shdP_U shdP_hbij (1 * 0 + 0)).toK shdP_U =
    (ofK shdP_U shdP_hbij (1 * 1 + 0)).toK shdP_U at h
  rw [toK_ofK,toK_ofK,mul_zero,zero_add,one_mul,add_zero] at h
  exact zero_ne_one h

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold
