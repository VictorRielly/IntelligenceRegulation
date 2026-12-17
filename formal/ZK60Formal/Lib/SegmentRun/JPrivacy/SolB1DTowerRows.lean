/-
Original native row-major arrays at the retained padded bit-table representation.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.AstParams
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDRead

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows

open scoped BigOperators
open ZK60 ZK60.Exec ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerBase
  (towerBaseWords_length towerBaseWords_getD towerBaseWords_canon)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerFold
  (towerFoldWords towerFoldWords_length towerFoldWords_canon towerFold_sender_view towerFoldProofOfView
   towerFold_foldl_words towerFold_point_length)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (rowBits_ext_inj)
open private padded_canon all_canon_iff from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal
open private proveMaskedFold_unpack from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerBlk

/-- Native low-half row numbers have a false most-significant bit. -/
theorem towerRows_bits_low (d r : ℕ) (hr : r < 2 ^ d) :
    rowBits (d + 1) r = Fin.cons false (rowBits d r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [rowBits,Fin.val_zero,Fin.cons_zero,Nat.sub_zero,Nat.add_sub_cancel]
    rw [Nat.div_eq_of_lt hr]
    rfl
  · simp only [rowBits,Fin.val_succ,Fin.cons_succ]
    simp only [show d + 1 - (j.val + 1) - 1 = d - j.val - 1 by omega]

/-- Native high-half row numbers have a true most-significant bit. -/
theorem towerRows_bits_high (d r : ℕ) (hr : r < 2 ^ d) :
    rowBits (d + 1) (2 ^ d + r) = Fin.cons true (rowBits d r) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [rowBits,Fin.val_zero,Fin.cons_zero,Nat.sub_zero,Nat.add_sub_cancel]
    have hd : (2 ^ d + r) / 2 ^ d = 1 := by
      rw [Nat.add_comm,Nat.add_div_right _ (Nat.two_pow_pos d),Nat.div_eq_of_lt hr]
    rw [hd]
    rfl
  · simp only [rowBits,Fin.val_succ,Fin.cons_succ]
    simp only [show d + 1 - (j.val + 1) - 1 = d - j.val - 1 by omega]
    apply congrArg (fun a : ℕ => decide (a = 1))
    have hp : 2 ^ d = 2 ^ (d - j.val - 1) * (2 * 2 ^ j.val) := by
      rw [← pow_succ',← pow_add]
      congr 1
      omega
    rw [hp,Nat.add_comm (2 ^ (d - j.val - 1) * (2 * 2 ^ j.val)) r,
      Nat.add_mul_div_left r (2 * 2 ^ j.val) (Nat.two_pow_pos _),Nat.add_mul_mod_self_left]

/-- Exact native word at one row-major index of the retained bit-table array. -/
theorem towerRows_words_getD {n : ℕ} (hn : 0 < n) :
    ∀ (d : ℕ) (T : ZK60.B6b.BitTab shdP_K d n) (i : ℕ) (_hi : i < 2 ^ d * n),
      (towerFoldWords d T).getD i Fp2.zero = ofK shdP_U shdP_hbij
        (T (rowBits d (i / n)) ⟨i % n,Nat.mod_lt _ hn⟩)
  | 0, T, i, hi => by
    have hlt : i < n := by simpa only [pow_zero,one_mul] using hi
    rw [towerFoldWords,towerBaseWords_getD (T default) i hlt]
    have hb : rowBits 0 (i / n) = (default : Fin 0 → Bool) := Subsingleton.elim _ _
    rw [hb]
    have hc : (⟨i % n,Nat.mod_lt _ hn⟩ : Fin n) = ⟨i,hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [hc]
  | d + 1, T, i, hi => by
    rw [towerFoldWords]
    have hpow : 2 ^ (d + 1) * n = 2 ^ d * n + 2 ^ d * n := by rw [pow_succ]; ring
    rw [hpow] at hi
    by_cases hlo : i < 2 ^ d * n
    · rw [List.getD_append _ _ Fp2.zero i (by rw [towerFoldWords_length]; exact hlo),towerRows_words_getD hn d _ i hlo]
      have hr : i / n < 2 ^ d := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hlo)
      rw [towerRows_bits_low d (i / n) hr]
    · have hhi : i - 2 ^ d * n < 2 ^ d * n := by omega
      rw [List.getD_append_right _ _ Fp2.zero i (by rw [towerFoldWords_length]; omega),
        towerFoldWords_length,towerRows_words_getD hn d _ _ hhi]
      have hdiv : i / n = 2 ^ d + (i - 2 ^ d * n) / n := by
        calc
          i / n = ((i - 2 ^ d * n) + 2 ^ d * n) / n := congrArg (fun j => j / n) (by omega)
          _ = 2 ^ d + (i - 2 ^ d * n) / n := by rw [Nat.add_mul_div_right _ _ hn]; omega
      have hmod : i % n = (i - 2 ^ d * n) % n := by
        calc
          i % n = ((i - 2 ^ d * n) + 2 ^ d * n) % n := congrArg (fun j => j % n) (by omega)
          _ = (i - 2 ^ d * n) % n := by rw [Nat.add_mul_mod_self_right]
      have hr : (i - 2 ^ d * n) / n < 2 ^ d := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hhi)
      rw [hdiv,towerRows_bits_high d _ hr]
      have hc : (⟨i % n,Nat.mod_lt _ hn⟩ : Fin n) = ⟨(i - 2 ^ d * n) % n,Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hc]

/-- The original word list read as its exact logical row-major matrix. -/
noncomputable def towerRowsMatrix (rows width : ℕ) (src : List Fp2) : Fin rows → Fin width → shdP_K :=
  fun r c => (src.getD (r.val * width + c.val) Fp2.zero).toK shdP_U

/-- The native source matrix is EXACTLY the existing deployed parameter reader. -/
theorem towerRows_matrix_tableOf (rows width : ℕ) (src : List Fp2) :
    towerRowsMatrix rows width src = ZkSDRead.tableOf src rows width := by
  funext i j
  rfl

/-- Original accepted claim batching and initialWeights supply the EXACT
terms-only weight table used by the existing joint/block parameter readers.
The claim values introduce no extra source-matrix equality premise. -/
theorem towerRows_weights_table (g : Shp) (k width : ℕ)
    (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2)
    (batch : Fp2 × List WTerm) (coeff : List Fp2)
    (hc : claimBatch k width true groups ws = some batch)
    (hw : ProverTower.initialWeights g batch.2 = some coeff) :
    towerRowsMatrix g.rows g.width coeff =
      ZkSDRead.tableOf (ZkSDRead.termsWList g (ZkSDRead.termsOnly groups) ws) g.rows g.width := by
  have hl : ZkSDRead.termsWList g (ZkSDRead.termsOnly groups) ws = coeff := by
    unfold ZkSDRead.termsWList
    rw [← ZkSDRead.claimBatch_snd hc,hw,Option.getD_some]
  rw [hl]
  exact towerRows_matrix_tableOf g.rows g.width coeff

/-- Embedding native row bits preserves real rows and gives zero on every padded row. -/
theorem towerRows_embed_value {r n d : ℕ} (hr : r ≤ 2 ^ d) (D : Fin r → Fin n → shdP_K)
    (j : ℕ) (hj : j < 2 ^ d) (c : Fin n) :
    ZK60.B6b.embedRows (fun i : Fin r => rowBits d i.val) D (rowBits d j) c =
      if h : j < r then D ⟨j,h⟩ c else 0 := by
  by_cases h : j < r
  · rw [dite_eq_left h]
    exact ZK60.B6b.embedRows_apply (fun i i' he => Fin.ext (rowBits_ext_inj
      (lt_of_lt_of_le i.isLt hr) (lt_of_lt_of_le i'.isLt hr) he)) D ⟨j,h⟩ c
  · rw [dite_eq_right h]
    unfold ZK60.B6b.embedRows
    apply Finset.sum_eq_zero
    intro i hi
    rw [ite_eq_right (by intro he; have heq := rowBits_ext_inj (lt_of_lt_of_le i.isLt hr) hj he; omega)]

/-- Native padding and row-major serialization are EXACTLY the existing retained
embedRows table. All native words are preserved, including the zero tail. -/
theorem towerRows_padded_native (s : Shp) (src : List Fp2)
    (hw : 0 < s.width) (hr : s.rows ≤ 2 ^ s.rowVars)
    (hl : src.length = s.rows * s.width) (hc : ∀ x ∈ src, x.Canon) :
    padded s src = towerFoldWords s.rowVars
      (ZK60.B6b.embedRows (fun i : Fin s.rows => rowBits s.rowVars i.val) (towerRowsMatrix s.rows s.width src)) := by
  have hmul : s.rows * s.width ≤ 2 ^ s.rowVars * s.width := Nat.mul_le_mul_right s.width hr
  have hlen : (padded s src).length = 2 ^ s.rowVars * s.width := by
    rw [padded,List.length_append,List.length_replicate,hl]
    omega
  apply List.ext_getElem (by rw [hlen,towerFoldWords_length])
  intro i hi hj
  have hit : i < 2 ^ s.rowVars * s.width := by rw [hlen] at hi; exact hi
  have heL : (padded s src)[i] = (padded s src).getD i Fp2.zero := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have heR : (towerFoldWords s.rowVars
      (ZK60.B6b.embedRows (fun i : Fin s.rows => rowBits s.rowVars i.val) (towerRowsMatrix s.rows s.width src)))[i] =
      (towerFoldWords s.rowVars
      (ZK60.B6b.embedRows (fun i : Fin s.rows => rowBits s.rowVars i.val) (towerRowsMatrix s.rows s.width src))).getD i Fp2.zero := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [heL,heR,towerRows_words_getD hw s.rowVars _ i hit]
  apply Fp2.toK_injective shdP_U shdP_hU (Fp2.canon_getD (padded_canon s src hc) i)
    (ofK_canon shdP_U shdP_hbij _)
  rw [toK_ofK,towerRows_embed_value hr _ (i / s.width)
    (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hit))]
  by_cases hrow : i / s.width < s.rows
  · rw [dite_eq_left hrow]
    have hindex : i < src.length := by rw [hl]; exact Nat.lt_mul_of_div_lt hrow hw
    rw [padded,List.getD_append _ _ Fp2.zero i hindex]
    unfold towerRowsMatrix
    change (src.getD i Fp2.zero).toK shdP_U = (src.getD ((i / s.width) * s.width + i % s.width) Fp2.zero).toK shdP_U
    rw [Nat.mul_comm (i / s.width) s.width,Nat.div_add_mod]
  · rw [dite_eq_right hrow]
    have hindex : src.length ≤ i := by rw [hl]; exact Nat.le_of_not_gt (fun h => hrow (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using h)))
    have hpad : i - src.length < 2 ^ s.rowVars * s.width - s.rows * s.width := by
      rw [padded,List.length_append,List.length_replicate] at hi
      omega
    rw [padded,List.getD_append_right _ _ Fp2.zero i hindex]
    have hget : (List.replicate (2 ^ s.rowVars * s.width - s.rows * s.width) Fp2.zero).getD
        (i - src.length) Fp2.zero = Fp2.zero := List.getD_replicate Fp2.zero hpad
    rw [hget,Fp2.toK_zero]

/-- All native sender input-shape and canonical-word facts follow from success. -/
theorem towerRows_sender_facts (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads u start = some (p,out)) :
    (s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords) ∧
      (∀ x ∈ coeff ++ data ++ pads ++ u, x.Canon) := by
  unfold proveMaskedFold at hok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hok
  obtain ⟨_,hg,_,hgc,hrest⟩ := hok
  have hs : s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords := by
    unfold guard at hg
    split at hg
    · assumption
    · cases hg
  have hc : (coeff ++ data ++ pads ++ u).all canon = true := by
    unfold guard at hgc
    split at hgc
    · assumption
    · cases hgc
  exact ⟨hs,(all_canon_iff _).mp hc⟩

/-- Exact padded retained bit-table of one ORIGINAL native source array. -/
noncomputable def towerRowsTable (s : Shp) (src : List Fp2) : ZK60.B6b.BitTab shdP_K s.rowVars s.width :=
  ZK60.B6b.embedRows (fun i : Fin s.rows => rowBits s.rowVars i.val) (towerRowsMatrix s.rows s.width src)

/-- Pad-width table with the SAME native row-bit index type. -/
noncomputable def towerRowsPadTable (s : Shp) (src : List Fp2) : ZK60.B6b.BitTab shdP_K s.rowVars s.pads :=
  ZK60.B6b.embedRows (fun i : Fin s.rows => rowBits s.rowVars i.val) (towerRowsMatrix s.rows s.pads src)

/-- Original pad-array padding has the SAME row-major representation, at pad width. -/
theorem towerRows_pads_native (s : Shp) (pads : List Fp2)
    (hw : 0 < s.pads) (hr : s.rows ≤ 2 ^ s.rowVars)
    (hl : pads.length = s.rows * s.pads) (hc : ∀ x ∈ pads, x.Canon) :
    pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero =
      towerFoldWords s.rowVars (towerRowsPadTable s pads) := by
  have h := towerRows_padded_native {s with width := s.pads} pads hw hr hl hc
  change pads ++ List.replicate (2 ^ s.rowVars * s.pads - s.rows * s.pads) Fp2.zero =
    towerFoldWords s.rowVars (towerRowsPadTable s pads) at h
  rw [Nat.sub_mul]
  exact h

/-- COMPLETE original sender packet with its source serialization facts DERIVED.
Only public geometry bounds remain; no source/weight/word equality premise. -/
theorem towerRows_sender_view (H : HIn → Dig) (s : Shp) (coeff data pads : List Fp2)
    (U : Fin (2 * s.rowVars + 1) → shdP_K) (hp : 2 ^ s.rowVars < 2 ^ 64)
    (hr : s.rows ≤ 2 ^ s.rowVars) (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads (idealExtWords U) start = some (p,out)) :
    ∃ (eps target : Fp2) (tr : Tr),
      start (ofK shdP_U shdP_hbij (ZK60.B6b.uTotal s.rowVars U)) = some (eps,target,tr) ∧
      p = towerFoldProofOfView (ZK60.B6b.uTotal s.rowVars U,fun i : Fin s.rowVars =>
        let rho := fun j => (out.point.getD j Fp2.zero).toK shdP_U
        let g := ZK60.B6b.tabRounds s.rowVars (towerRowsTable s coeff) (towerRowsTable s data) rho i.val
        let m := ZK60.B6b.uRound s.rowVars rho U i.val
        (eps.toK shdP_U * g.1 + m.1,eps.toK shdP_U * g.2.2 + m.2.2)) := by
  obtain ⟨hs,hcanon⟩ := towerRows_sender_facts H s coeff data pads (idealExtWords U) start p out hok
  have hc : ∀ x ∈ coeff, x.Canon := fun x hx => hcanon x (by simp only [List.mem_append]; tauto)
  have hd : ∀ x ∈ data, x.Canon := fun x hx => hcanon x (by simp only [List.mem_append]; tauto)
  exact towerFold_sender_view H s coeff data pads U hp (towerRowsTable s coeff) (towerRowsTable s data)
    (towerRows_padded_native s coeff hs.2.1 hr hs.2.2.2.1 hc)
    (towerRows_padded_native s data hs.2.1 hr hs.2.2.2.2.1 hd) start p out hok

/-- ALL original final coefficient/data/pad arrays are DERIVED retained rows,
with no caller serialization or field equality premise. -/
theorem towerRows_sender_carry (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (hr : s.rows ≤ 2 ^ s.rowVars) (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads u start = some (p,out)) :
    let rho := fun j => (out.point.getD j Fp2.zero).toK shdP_U
    out.coeff = idealExtWords (ZK60.B6b.tabFold s.rowVars (towerRowsTable s coeff) rho) ∧
      out.data = idealExtWords (ZK60.B6b.tabFold s.rowVars (towerRowsTable s data) rho) ∧
      out.pads = idealExtWords (ZK60.B6b.tabFold s.rowVars (towerRowsPadTable s pads) rho) := by
  intro rho
  obtain ⟨hs,hcanon⟩ := towerRows_sender_facts H s coeff data pads u start p out hok
  have hc : ∀ x ∈ coeff, x.Canon := fun x hx => hcanon x (by simp only [List.mem_append]; tauto)
  have hd : ∀ x ∈ data, x.Canon := fun x hx => hcanon x (by simp only [List.mem_append]; tauto)
  have hp : ∀ x ∈ pads, x.Canon := fun x hx => hcanon x (by simp only [List.mem_append]; tauto)
  have hC := towerRows_padded_native s coeff hs.2.1 hr hs.2.2.2.1 hc
  have hD := towerRows_padded_native s data hs.2.1 hr hs.2.2.2.2.1 hd
  have hP := towerRows_pads_native s pads hs.2.2.1 hr hs.2.2.2.2.2.1 hp
  obtain ⟨eps,target,tr,words,hstart,hm,hpEq⟩ := proveMaskedFold_unpack H s coeff data pads u start p out hok
  obtain ⟨xs,hpt,hCoeff,hData,hPads⟩ := TowerFoldEnd.makeRounds_shrink H s.rowVars u eps s.rowVars _ out words hm
  simp only [List.nil_append] at hpt
  have hlen := towerFold_point_length H s.rowVars u eps s.rowVars _ out words hm
  simp only [List.length_nil,Nat.zero_add] at hlen
  have hx : xs.length = s.rowVars := by rw [← hpt]; exact hlen
  rw [hC,towerFold_foldl_words _ _ xs hx] at hCoeff
  rw [hD,towerFold_foldl_words _ _ xs hx] at hData
  change out.pads = xs.foldl shrink (pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero) at hPads
  rw [hP,towerFold_foldl_words _ _ xs hx] at hPads
  dsimp only [rho]
  rw [hpt]
  exact ⟨hCoeff,hData,hPads⟩

/-- ORIGINAL native carry rows at the SAME rowFold used by carryCells. -/
theorem towerRows_sender_rowFold (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (hr : s.rows ≤ 2 ^ s.rowVars) (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads u start = some (p,out)) :
    let L := fun i : Fin s.rows => ZK60.B6b.rowEqWeight s.rowVars
      (fun j => (out.point.getD j Fp2.zero).toK shdP_U) (rowBits s.rowVars i.val)
    out.coeff = idealExtWords (ZK60.B6b.rowFold L (towerRowsMatrix s.rows s.width coeff)) ∧
      out.data = idealExtWords (ZK60.B6b.rowFold L (towerRowsMatrix s.rows s.width data)) ∧
      out.pads = idealExtWords (ZK60.B6b.rowFold L (towerRowsMatrix s.rows s.pads pads)) := by
  intro L
  obtain ⟨hc,hd,hp⟩ := towerRows_sender_carry H s coeff data pads u hr start p out hok
  dsimp only [towerRowsTable,towerRowsPadTable] at hc hd hp
  rw [SolB1DTowerFold.towerFold_embedded_row] at hc hd hp
  exact ⟨hc,hd,hp⟩

/-- Canonical word serialization follows the original sum-type partition order. -/
theorem towerRows_sum_words {n m : ℕ} (a : Fin n → shdP_K) (b : Fin m → shdP_K) :
    idealExtWords (fun i : Fin (n + m) => Sum.elim a b (finSumFinEquiv.symm i)) =
      idealExtWords a ++ idealExtWords b := by
  unfold idealExtWords
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext i
    rw [show i.castLE (Nat.le_add_right n m) = i.castAdd m from Fin.ext rfl]
    dsimp only
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · apply congrArg List.ofFn
    funext i
    dsimp only
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- Serialize a function on either branch of the native sum partition. -/
theorem towerRows_sum_lookup_words {n m : ℕ} (v : Fin n ⊕ Fin m → shdP_K) :
    idealExtWords (fun i => v (finSumFinEquiv.symm i)) =
      idealExtWords (fun i => v (.inl i)) ++ idealExtWords (fun i => v (.inr i)) := by
  have he : (fun i : Fin (n + m) => v (finSumFinEquiv.symm i)) =
      (fun i => Sum.elim (fun j => v (.inl j)) (fun j => v (.inr j)) (finSumFinEquiv.symm i)) := by
    funext i
    cases finSumFinEquiv.symm i <;> rfl
  rw [he]
  exact towerRows_sum_words _ _

/-- Serialize a native sum partition through its existing layout equivalences. -/
theorem towerRows_sum_serial {A B : Type} {n m : ℕ} (a : A ≃ Fin n) (b : B ≃ Fin m)
    (v : A ⊕ B → shdP_K) :
    idealExtWords (fun i : Fin (n + m) => v (((Equiv.sumCongr a b).trans finSumFinEquiv).symm i)) =
      idealExtWords (fun i => v (.inl (a.symm i))) ++ idealExtWords (fun i => v (.inr (b.symm i))) := by
  exact towerRows_sum_lookup_words (fun x => v ((Equiv.sumCongr a b).symm x))

/-- The ACTUAL parameter module's serialCells writes data, pads, U, U-pads,
and filler in precisely the original native switch order. -/
theorem towerRows_serial_words {n Q k fl : ℕ} (v : ZK60.B6b.Cells n Q k fl → shdP_K) :
    idealExtWords (fun i => v ((AstParams.serialCells n Q k fl).symm i)) =
      idealExtWords (fun j => v (.inl j)) ++
        (idealExtWords (fun j => v (.inr (.inl j))) ++
          (idealExtWords (fun j => v (.inr (.inr (.inl j)))) ++
            (idealExtWords (fun j => v (.inr (.inr (.inr (.inl j))))) ++
              idealExtWords (fun j => v (.inr (.inr (.inr (.inr j)))))))) := by
  let e3 := (finSumFinEquiv : Fin Q ⊕ Fin fl ≃ Fin (Q + fl))
  let e2 := (Equiv.sumCongr (Equiv.refl (Fin (2 * k + 1))) e3).trans finSumFinEquiv
  let e1 := (Equiv.sumCongr (Equiv.refl (Fin Q)) e2).trans finSumFinEquiv
  have h1 := towerRows_sum_serial (Equiv.refl (Fin n)) e1 v
  have h2 := towerRows_sum_serial (Equiv.refl (Fin Q)) e2 (fun x => v (.inr x))
  have h3 := towerRows_sum_serial (Equiv.refl (Fin (2 * k + 1))) e3 (fun x => v (.inr (.inr x)))
  have h4 := towerRows_sum_lookup_words (fun x : Fin Q ⊕ Fin fl => v (.inr (.inr (.inr x))))
  change idealExtWords (fun i => v (((Equiv.sumCongr (Equiv.refl (Fin n)) e1).trans finSumFinEquiv).symm i)) = _
  rw [h1,h2,h3,h4]
  rfl

/-- The ACTUAL parameter module's matrixLayout is the original native row-major
matrix of those same serialized carried cells. -/
theorem towerRows_serial_matrix {r w n Q k fl : ℕ}
    (h : r * w = n + (Q + ((2 * k + 1) + (Q + fl))))
    (v : ZK60.B6b.Cells n Q k fl → shdP_K) :
    towerRowsMatrix r w (idealExtWords (fun i => v ((AstParams.serialCells n Q k fl).symm i))) =
      fun i j => v (AstParams.matrixLayout h (i,j)) := by
  funext i j
  have hval : (finProdFinEquiv (i,j)).val = i.val * w + j.val := by
    change j.val + w * i.val = i.val * w + j.val
    ac_rfl
  have hb : i.val * w + j.val < n + (Q + ((2 * k + 1) + (Q + fl))) := by
    rw [← h]
    rw [← hval]
    exact (finProdFinEquiv (i,j)).isLt
  unfold towerRowsMatrix
  rw [towerBaseWords_getD _ _ hb,toK_ofK]
  apply congrArg v
  apply congrArg (AstParams.serialCells n Q k fl).symm
  apply Fin.ext
  change i.val * w + j.val = j.val + w * i.val
  ac_rfl

/-- Actual carryCells serialize every logical component in native switch order. -/
theorem towerRows_carry_serial {r n q N Q k fl : ℕ} (P : ZK60.B6b.LaterPub shdP_K r n q N)
    (D : Fin r → Fin n → shdP_K) (c : ZK60.B6b.LaterCoins shdP_K r Q k) (fill : Fin fl → shdP_K) :
    idealExtWords (fun i => ZK60.B6b.carryCells P D c fill ((AstParams.serialCells n Q k fl).symm i)) =
      idealExtWords (ZK60.B6b.rowFold P.L D) ++
        (idealExtWords (ZK60.B6b.rowFold P.L c.1) ++
          (idealExtWords c.2.1 ++ (idealExtWords c.2.2 ++ idealExtWords fill))) := by
  rw [towerRows_serial_words]
  rfl

/-- The ACTUAL matrixLayout reads the SAME data/pads/U/U-pads/filler concatenation,
at EVERY next-row and column, with no layout-equality premise. -/
theorem towerRows_carry_matrix {r n q N Q k fl rNext wNext : ℕ}
    (h : rNext * wNext = n + (Q + ((2 * k + 1) + (Q + fl))))
    (P : ZK60.B6b.LaterPub shdP_K r n q N) (D : Fin r → Fin n → shdP_K)
    (c : ZK60.B6b.LaterCoins shdP_K r Q k) (fill : Fin fl → shdP_K) :
    towerRowsMatrix rNext wNext (idealExtWords (ZK60.B6b.rowFold P.L D) ++
        (idealExtWords (ZK60.B6b.rowFold P.L c.1) ++
          (idealExtWords c.2.1 ++ (idealExtWords c.2.2 ++ idealExtWords fill)))) =
      fun i j => ZK60.B6b.carryCells P D c fill (AstParams.matrixLayout h (i,j)) := by
  rw [← towerRows_carry_serial P D c fill]
  exact towerRows_serial_matrix h _

/-- The SIX ORIGINAL installed source/W2/W3 shapes used by the native producers. -/
def towerRowsShapes : List Shp :=
  [IdealL1DrawsBridge.jJointSrcShp,IdealL1DrawsBridge.jJointW2Shp,IdealFullTowerDrawsBridge.jJointW3Shp,
   IdealL1DrawsBridge.jBlockSrcShp,IdealL1DrawsBridge.jBlockW2Shp,IdealFullTowerDrawsBridge.jBlockW3Shp]

/-- All actual installed fold geometries meet the only remaining numeric bounds. -/
theorem towerRows_geometry (s : Shp) (hs : s ∈ towerRowsShapes) :
    s.rows ≤ 2 ^ s.rowVars ∧ 2 ^ s.rowVars < 2 ^ 64 := by
  simp only [towerRowsShapes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- At ALL installed native fold shapes, geometry and source serialization are
internally discharged. The actual retained-model matrix identification remains separate. -/
theorem towerRows_sender_installed (H : HIn → Dig) (s : Shp) (hs : s ∈ towerRowsShapes)
    (coeff data pads : List Fp2) (U : Fin (2 * s.rowVars + 1) → shdP_K)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (p : FoldP) (out : RoundState)
    (hok : proveMaskedFold H s coeff data pads (idealExtWords U) start = some (p,out)) :
    ∃ (eps target : Fp2) (tr : Tr),
      start (ofK shdP_U shdP_hbij (ZK60.B6b.uTotal s.rowVars U)) = some (eps,target,tr) ∧
      p = towerFoldProofOfView (ZK60.B6b.uTotal s.rowVars U,fun i : Fin s.rowVars =>
        let rho := fun j => (out.point.getD j Fp2.zero).toK shdP_U
        let g := ZK60.B6b.tabRounds s.rowVars (towerRowsTable s coeff) (towerRowsTable s data) rho i.val
        let m := ZK60.B6b.uRound s.rowVars rho U i.val
        (eps.toK shdP_U * g.1 + m.1,eps.toK shdP_U * g.2.2 + m.2.2)) := by
  obtain ⟨hr,hp⟩ := towerRows_geometry s hs
  exact towerRows_sender_view H s coeff data pads U hp hr start p out hok

/-- Three real rows of width two exercise the non-power-of-two padding boundary. -/
def towerRowsFixtureShape : Shp := ⟨.w2,3,2,1,1,4⟩

def towerRowsFixtureData : List Fp2 := [Fp2.one,Fp2.zero,Fp2.one,Fp2.zero,Fp2.one,Fp2.zero]

/-- The control changes ONLY the final padded word from zero to one. -/
noncomputable def towerRowsFixtureCandidate (changed : Bool) : List Fp2 :=
  if changed then towerRowsFixtureData ++ [Fp2.zero,Fp2.one] else
    towerFoldWords towerRowsFixtureShape.rowVars (towerRowsTable towerRowsFixtureShape towerRowsFixtureData)

/-- Component non-vacuity proves exact padding at a real boundary AND all SIX
installed geometry bounds. It does not assert the final deployed tower instance. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises changed := changed = false
  honestAccepts changed := towerRowsFixtureCandidate changed = padded towerRowsFixtureShape towerRowsFixtureData ∧
    ∀ s ∈ towerRowsShapes, s.rows ≤ 2 ^ s.rowVars ∧ 2 ^ s.rowVars < 2 ^ 64

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨false,rfl,?_,towerRows_geometry⟩
  exact (towerRows_padded_native towerRowsFixtureShape towerRowsFixtureData (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by
      intro x hx
      simp only [towerRowsFixtureData,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)).symm

/-- Changing that SAME padded word breaks the ORIGINAL native padded array. -/
theorem nonVacuity_discriminates :
    towerRowsFixtureCandidate true ≠ padded towerRowsFixtureShape towerRowsFixtureData := by
  intro he
  have hp : padded towerRowsFixtureShape towerRowsFixtureData = towerRowsFixtureData ++ [Fp2.zero,Fp2.zero] := by
    decide +kernel
  change towerRowsFixtureData ++ [Fp2.zero,Fp2.one] = _ at he
  rw [hp] at he
  have hbad : ([Fp2.zero,Fp2.one] : List Fp2) ≠ [Fp2.zero,Fp2.zero] := by decide +kernel
  have htail := congrArg (List.drop towerRowsFixtureData.length) he
  simp only [List.drop_left] at htail
  exact hbad htail

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows
