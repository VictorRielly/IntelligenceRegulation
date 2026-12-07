/-
Honest completeness of the B6b tower, part 3: the end of the honest masked fold.

`FoldTotal.proveMaskedFold_total` shows the honest fold returns on a true incoming target. The verifier half needs
what it returns:
* `makeRounds_shrink`: the folded coefficients, data and pads are the iterated `shrink` at the drawn points;
* `foldRounds_coeff_free`: the verifier's replay of the rounds does not depend on the coefficients it folds (the
  first rungs replay with `[]`);
* `uPrefix_toK`: the prover's U prefix read in `K` is the model's `uPre`;
* **`proveMaskedFold_end`**: on a true incoming target the fold returns, the verifier's `foldRounds` replays it from
  the padded coefficients to the same point, sum and transcript, and the final sum is `ε·⟨coeff', data'⟩ + uPre`
  at the point (`FoldTotal.RoundInv` at the last round).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWeights

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFoldEnd

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.B6b (uPre)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JHonest.FoldTotal
open private uAt uPrefix uTail from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold
open private all_canon_iff padded_canon getD_canon uPrefix_canon halfK uPrefix_snoc dot_padded_toK
  makeRounds_total_K toK_halfScale toK_fp from ZK60Formal.Lib.SegmentRun.JHonest.FoldTotal

/-! ## 1. The rounds shrink at the drawn points -/

theorem makeRounds_shrink (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ∀ (n : ℕ) (s final : RoundState) (words : List (Fp2 × Fp2)),
      makeRounds H k u eps n s = some (words, final) →
      ∃ xs : List Fp2, final.point = s.point ++ xs ∧ final.coeff = xs.foldl shrink s.coeff ∧
        final.data = xs.foldl shrink s.data ∧ final.pads = xs.foldl shrink s.pads := by
  intro n
  induction n with
  | zero =>
    intro s final words h
    simp only [makeRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨[], by simp, rfl, rfl, rfl⟩
  | succ m ih =>
    intro s final words h
    simp only [makeRounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, next⟩, hmr, ⟨ws, final'⟩, hmrs, hEq⟩ := h
    have hf : final' = final := (Prod.mk.inj (Option.some.inj hEq)).2
    subst hf
    obtain ⟨x, -, hPt, hC, hD, hP⟩ := makeRound_replays H k u eps s next w hmr
    obtain ⟨xs, h1, h2, h3, h4⟩ := ih next final' ws hmrs
    refine ⟨x :: xs, ?_, ?_, ?_, ?_⟩
    · rw [h1, hPt, List.append_assoc, List.singleton_append]
    · rw [h2, hC, List.foldl_cons]
    · rw [h3, hD, List.foldl_cons]
    · rw [h4, hP, List.foldl_cons]

/-! ## 2. The verifier's replay does not depend on the coefficients it folds -/

theorem foldRounds_coeff_free (H : HIn → Dig) :
    ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (T : Fp2) (t : Tr) (c c2 : List Fp2) (pt' : List Fp2) (T' : Fp2)
      (t' : Tr) (c' : List Fp2), foldRounds H ms pt T t c = some (pt', T', t', c') →
      ∃ c2', foldRounds H ms pt T t c2 = some (pt', T', t', c2')
  | [], pt, T, t, c, c2, pt', T', t', c', h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    exact ⟨c2, rfl⟩
  | m :: ms, pt, T, t, c, c2, pt', T', t', c', h => by
    simp only [foldRounds] at h ⊢
    rcases ha : advance H m T t with _ | ⟨x, T1, t1⟩
    · rw [ha] at h
      exact absurd h (by simp)
    rw [ha] at h
    exact foldRounds_coeff_free H ms _ T1 t1 _ _ pt' T' t' c' h

/-! ## 3. U's prefix read in `K` -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

omit [Algebra GF K] in
private theorem uPre_congr_lt (uw ρ ρ' : ℕ → K) (n : ℕ) (h : ∀ j < n, ρ j = ρ' j) :
    uPre uw ρ n = uPre uw ρ' n := by
  unfold uPre
  congr 1
  exact sum_congr rfl (fun j hj => by rw [h j (mem_range.mp hj)])

omit [Algebra GF K] in
private theorem uPre_succ (uw ρ : ℕ → K) (n : ℕ) :
    uPre uw ρ (n + 1) = uPre uw ρ n + ρ n * (uw (2 * n + 1) + uw (2 * n + 2) * ρ n) := by
  unfold uPre
  rw [sum_range_succ]
  ring

include hU in
/-- **U's prefix at the point, read in `K`**, is the model's `uPre` on U's words. -/
theorem uPrefix_toK (u : List Fp2) (hu : ∀ x ∈ u, x.Canon) (pt : List Fp2) :
    (uPrefix u pt).toK U =
      uPre (fun j => (u.getD j Fp2.zero).toK U) (fun j => (pt.getD j Fp2.zero).toK U) pt.length := by
  induction pt using List.reverseRecOn with
  | nil =>
    unfold uPrefix uPre
    simp
  | append_singleton pt x ih =>
    rw [uPrefix_snoc]
    dsimp only [uAt]
    rw [Fp2.toK_add U _ _ (uPrefix_canon hu) (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
      Fp2.toK_add U _ _ (getD_canon hu _) (Fp2.canon_mul _ _), Fp2.toK_mul U hU, ih, List.length_append,
      List.length_singleton, uPre_succ]
    have hlt : ∀ j < pt.length, (fun j => (pt.getD j Fp2.zero).toK U) j =
        (fun j => ((pt ++ [x]).getD j Fp2.zero).toK U) j := by
      intro j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hx : ((pt ++ [x]).getD pt.length Fp2.zero) = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    rw [uPre_congr_lt _ _ _ _ hlt, hx, show 1 + 2 * pt.length = 2 * pt.length + 1 by ring,
      show 2 + 2 * pt.length = 2 * pt.length + 2 by ring]

end K

/-! ## 4. The end of the honest fold -/

private theorem uTail_end (u : List Fp2) (k : ℕ) : uTail u k k = Fp2.zero := by
  unfold uTail
  rw [Nat.sub_self]
  rfl

/-- **The honest masked fold's end**: on a true incoming target (`FoldTotal.proveMaskedFold_total`'s premises) the
fold returns, the verifier's `foldRounds` replays its rounds from the padded coefficients to the same point, sum and
transcript, the folded coefficients, data and pads are the iterated `shrink` at the point, and the final sum is
`ε·⟨coeff', data'⟩ + uPre` at the point, read in every `K` with `U² = 7`. -/
theorem proveMaskedFold_end (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr))
    (hRows : s.rows > 1) (hW : s.width > 0) (hP : s.pads > 0)
    (hPowGe : s.rows ≤ 2 ^ s.rowVars) (hPowLt : 2 ^ s.rowVars < 2 ^ 64)
    (hcLen : coeff.length = s.rows * s.width) (hdLen : data.length = s.rows * s.width)
    (hpLen : pads.length = s.rows * s.pads) (huLen : u.length = s.maskWords)
    (hCanon : (coeff ++ data ++ pads ++ u).all canon = true)
    (eps target : Fp2) (tr : Tr)
    (hStart : start (maskCubeSum s.rowVars u) = some (eps, target, tr))
    (hTarget : target = (eps.mul (dot coeff data)).add (maskCubeSum s.rowVars u)) :
    ∃ words next,
      proveMaskedFold H s coeff data pads u start = some (⟨maskCubeSum s.rowVars u, words⟩, next) ∧
      words.length = s.rowVars ∧
      foldRounds H words [] target tr (padded s coeff) = some (next.point, next.sum, next.tr, next.coeff) ∧
      next.point.length = s.rowVars ∧
      next.coeff = next.point.foldl shrink (padded s coeff) ∧
      next.data = next.point.foldl shrink (padded s data) ∧
      next.pads = next.point.foldl shrink (pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero) ∧
      next.data.length = s.width ∧ next.pads.length = s.pads ∧
      (next.data ++ next.pads).all canon = true ∧ next.sum.Canon ∧ next.tr.key = tr.key ∧
      ∀ (K : Type) [Field K] [Algebra GF K] (U : K), U ^ 2 = algebraMap GF K 7 →
        next.sum.toK U = eps.toK U * (dot next.coeff next.data).toK U +
          uPre (fun j => (u.getD j Fp2.zero).toK U) (fun j => (next.point.getD j Fp2.zero).toK U)
            next.point.length := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb =>
      seven_not_square b (by rw [← hb]; ring))⟩
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)
  let U : K := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)
  have hU : U ^ 2 = algebraMap GF K 7 := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
    exact sub_eq_zero.mp hr
  have hall := (all_canon_iff _).mp hCanon
  have hcc : ∀ y ∈ coeff, y.Canon := fun y hy => hall y (by simp [hy])
  have hdc : ∀ y ∈ data, y.Canon := fun y hy => hall y (by simp [hy])
  have hpc : ∀ y ∈ pads, y.Canon := fun y hy => hall y (by simp [hy])
  have huc : ∀ y ∈ u, y.Canon := fun y hy => hall y (by simp [hy])
  set z := pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero with hz
  set initial : RoundState := ⟨[], target, tr, padded s coeff, padded s data, z⟩ with hinit
  have hzLen : z.length = 2 ^ s.rowVars * s.pads := by
    simp only [z, List.length_append, List.length_replicate, hpLen]
    have hmul : (2 ^ s.rowVars - s.rows) * s.pads = 2 ^ s.rowVars * s.pads - s.rows * s.pads :=
      Nat.sub_mul _ _ _
    have hle : s.rows * s.pads ≤ 2 ^ s.rowVars * s.pads := Nat.mul_le_mul_right _ hPowGe
    omega
  have hpCLen : (padded s coeff).length = 2 ^ s.rowVars * s.width := by
    unfold padded
    simp only [List.length_append, List.length_replicate, hcLen]
    have hle : s.rows * s.width ≤ 2 ^ s.rowVars * s.width := Nat.mul_le_mul_right _ hPowGe
    omega
  have hpDLen : (padded s data).length = 2 ^ s.rowVars * s.width := by
    unfold padded
    simp only [List.length_append, List.length_replicate, hdLen]
    have hle : s.rows * s.width ≤ 2 ^ s.rowVars * s.width := Nat.mul_le_mul_right _ hPowGe
    omega
  have hzC : ∀ y ∈ z, y.Canon := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hpc y h1
    · rw [List.mem_replicate] at h2; rw [h2.2]; exact Fp2.canon_zero
  have hTargetC : target.Canon := by rw [hTarget]; exact Fp2.canon_add _ _
  have hSumInit : initial.sum.toK U =
      eps.toK U * (dot initial.coeff initial.data).toK U +
      ((2 ^ (s.rowVars - 0) : ℕ) : K) * (uPrefix u []).toK U +
      (((2 ^ (s.rowVars - 0) : ℕ) : K) * halfK) * (uTail u s.rowVars 0).toK U := by
    show target.toK U = _
    rw [hTarget, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (maskCubeSum_canon _ _),
      Fp2.toK_mul U hU, dot_padded_toK U hU s coeff data hcLen hdLen]
    unfold maskCubeSum uPrefix
    dsimp only [List.zipIdx_nil, List.foldl_nil]
    rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU, Fp2.toK_mul U hU, toK_halfScale U, toK_fp U _ hPowLt]
    simp only [Nat.sub_zero]
    ring
  have hInv0 : RoundInv U s.rowVars s.width s.pads u eps initial :=
    ⟨Nat.zero_le _, by simpa [initial] using hpCLen, by simpa [initial] using hpDLen,
      by simpa [initial] using hzLen,
      hTargetC, padded_canon s coeff hcc, padded_canon s data hdc, hzC, hSumInit⟩
  obtain ⟨words, written, hMR, hWLen, hPtLen, hKeyEq, hInvF⟩ :=
    makeRounds_total_K U hU H s.rowVars s.width s.pads u eps s.rowVars initial hPowLt huc
      (by simp [initial]) hInv0
  have hRep := replayFold_of_makeRounds H s.rowVars u eps s.rowVars initial written words hMR
  have hFR := makeRounds_replays H s.rowVars u eps s.rowVars initial written words hMR
  obtain ⟨xs, hxs, hxc, hxd, hxp⟩ := makeRounds_shrink H s.rowVars u eps s.rowVars initial written words hMR
  have hpt : written.point = xs := by simpa [initial] using hxs
  have hPtK : written.point.length = s.rowVars := by simpa [initial] using hPtLen
  have hDLenF : written.data.length = s.width := by
    have := hInvF.dataLen
    rw [hPtK] at this
    simpa using this
  have hPLenF : written.pads.length = s.pads := by
    have := hInvF.padsLen
    rw [hPtK] at this
    simpa using this
  have hOutCanon : (written.data ++ written.pads).all canon = true := by
    rw [all_canon_iff]
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hInvF.dataCanon y h1
    · exact hInvF.padsCanon y h2
  have hG1 : s.rows > 1 ∧ s.width > 0 ∧ s.pads > 0 ∧ coeff.length = s.rows * s.width ∧
      data.length = s.rows * s.width ∧ pads.length = s.rows * s.pads ∧ u.length = s.maskWords :=
    ⟨hRows, hW, hP, hcLen, hdLen, hpLen, huLen⟩
  have hG2 : written.data.length = s.width ∧ written.pads.length = s.pads := ⟨hDLenF, hPLenF⟩
  -- the final sum, exactly
  have hEnd : written.sum = (eps.mul (dot written.coeff written.data)).add (uPrefix u written.point) := by
    apply Fp2.toK_injective U hU hInvF.sumCanon (Fp2.canon_add _ _)
    have hs := hInvF.sumEq
    rw [hPtK, Nat.sub_self, uTail_end, Fp2.toK_zero] at hs
    rw [hs, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (uPrefix_canon huc), Fp2.toK_mul U hU]
    simp
  refine ⟨words, written, ?_, hWLen, by simpa [initial] using hFR, hPtK, ?_, ?_, ?_, hDLenF, hPLenF,
    hOutCanon, hInvF.sumCanon, by simpa [initial] using hKeyEq, ?_⟩
  · unfold proveMaskedFold
    simp only [guard, ite_eq_left hG1, ite_eq_left hCanon, hStart, Option.bind_eq_bind, Option.bind_some, pure]
    rw [hMR]
    simp only [Option.bind_some]
    rw [hRep]
    simp only [Option.bind_some, ite_eq_left hG2]
  · rw [hpt, hxc]
  · rw [hpt, hxd]
  · rw [hpt, hxp]
  · intro K' _ _ U' hU'
    rw [hEnd, Fp2.toK_add U' _ _ (Fp2.canon_mul _ _) (uPrefix_canon huc), Fp2.toK_mul U' hU',
      uPrefix_toK U' hU' u huc]

/-! ## 5. Non-vacuity: the premises hold at a concrete two-row fold, which then returns -/

private def tfeH : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩
private def tfeS : Shp := ⟨.joint, 2, 1, 1, 1, 2⟩
private def tfeL : List Fp2 := [Fp2.one, Fp2.one]
private def tfeU : List Fp2 := [Fp2.one, Fp2.one, Fp2.one]
private def tfeStart (sum : Fp2) : Option (Fp2 × Fp2 × Tr) :=
  some (Fp2.one, (Fp2.one.mul (dot tfeL tfeL)).add sum, Tr.new tfeH [])

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tfeS.rows > 1 ∧ tfeS.width > 0 ∧ tfeS.pads > 0 ∧ tfeS.rows ≤ 2 ^ tfeS.rowVars ∧
    2 ^ tfeS.rowVars < 2 ^ 64 ∧ tfeL.length = tfeS.rows * tfeS.width ∧ tfeL.length = tfeS.rows * tfeS.pads ∧
    tfeU.length = tfeS.maskWords ∧ (tfeL ++ tfeL ++ tfeL ++ tfeU).all canon = true
  honestAccepts _ := (proveMaskedFold tfeH tfeS tfeL tfeL tfeL tfeU tfeStart).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hp : nonVacuitySpec.premises () := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide⟩
  refine ⟨(), hp, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
  obtain ⟨words, next, hpf, -⟩ := proveMaskedFold_end tfeH tfeS tfeL tfeL tfeL tfeU tfeStart h1 h2 h3 h4 h5 h6 h6 h7 h8 h9
    Fp2.one _ (Tr.new tfeH []) rfl rfl
  show (proveMaskedFold tfeH tfeS tfeL tfeL tfeL tfeU tfeStart).isSome = true
  rw [hpf]
  rfl

end ZK60.Lib.SegmentRun.JHonest.TowerFoldEnd
