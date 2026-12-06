/-
J8 Honest Producer, Batch 48 Lane B: deterministic totality of `ProverFold.proveMaskedFold`
(`makeRound`, `makeRounds`, `replayFold`, and `proveMaskedFold`).

Proves that the masked B6b sumcheck prover has ZERO random refusal sites: whenever the input shape,
vectors, and `start` callback are canonical and sum-consistent (`target = eps · dot coeff data + maskCubeSum`),
`makeRounds` passes every `cubeSumQuadratic poly = s.sum` check, advances the transcript canonically via
`TowerTotal.advance_total`, replays identically through `replayFold`, and exits with exact folded lengths
`data.length = s.width` and `pads.length = s.pads`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.ExecMle
import ZK60Formal.Lib.SegmentRun.JHonest.TowerTotal

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.FoldTotal

open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverFold
open ZK60.Lib.SegmentRun.JHonest.TowerTotal
open private fp qpAdd qpScale uAt uPrefix uTail halfScale maskCoefficients stepCoefficients transmitted
  from ZK60Formal.Lib.SegmentRun.JHonest.ProverFold

/-! ## 1. Canonicality helpers -/

private theorem canon_true_iff (x : Fp2) : canon x = true ↔ x.Canon := by
  unfold canon Fp2.Canon Fp.Canon
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem all_canon_iff (xs : List Fp2) : xs.all canon = true ↔ ∀ x ∈ xs, x.Canon := by
  simp only [List.all_eq_true, canon_true_iff]

private theorem fp_canon (i : ℕ) : (fp i).Canon :=
  Fp2.canon_fromBase _ (Fp.new_canon _)

private theorem halfScale_canon (s : Fp2) : (halfScale s).Canon :=
  Fp2.canon_mulBase s _

private theorem getD_canon {xs : List Fp2} (hxs : ∀ x ∈ xs, x.Canon) (i : ℕ) :
    (xs.getD i Fp2.zero).Canon := by
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[i]? with
  | none => exact Fp2.canon_zero
  | some v => exact hxs v (List.mem_of_getElem? h)

private theorem uAt_canon {u : List Fp2} (hu : ∀ x ∈ u, x.Canon) (i : ℕ) :
    (uAt u i).1.Canon ∧ (uAt u i).2.Canon :=
  ⟨getD_canon hu _, getD_canon hu _⟩

private theorem uPrefix_canon {u pt : List Fp2} (hu : ∀ x ∈ u, x.Canon) :
    (uPrefix u pt).Canon := by
  unfold uPrefix
  suffices ∀ (l : List (Fp2 × ℕ)) (init : Fp2), init.Canon →
      (l.foldl (fun acc (xi : Fp2 × ℕ) =>
        let (a, b) := uAt u xi.2
        acc.add (xi.1.mul (a.add (b.mul xi.1)))) init).Canon by
    exact this pt.zipIdx (u.getD 0 Fp2.zero) (getD_canon hu 0)
  intro l
  induction l with
  | nil => intro init hi; exact hi
  | cons p ps ih =>
    intro init _
    exact ih _ (Fp2.canon_add _ _)

private theorem uTail_canon (u : List Fp2) (k startAt : ℕ) : (uTail u k startAt).Canon := by
  unfold uTail
  suffices ∀ (l : List (Fp2 × Fp2)) (init : Fp2), init.Canon →
      (l.foldl (fun acc (ab : Fp2 × Fp2) => (acc.add ab.1).add ab.2) init).Canon by
    exact this _ Fp2.zero Fp2.canon_zero
  intro l
  induction l with
  | nil => intro init hi; exact hi
  | cons p ps ih =>
    intro init _
    exact ih _ (Fp2.canon_add _ _)

theorem maskCubeSum_canon (k : ℕ) (u : List Fp2) : (maskCubeSum k u).Canon :=
  Fp2.canon_add _ _

private theorem productCoefficients_canon (coeff data : List Fp2) :
    let p := productCoefficients coeff data
    p.1.Canon ∧ p.2.1.Canon ∧ p.2.2.Canon := by
  unfold productCoefficients
  suffices ∀ (l : List ((Fp2 × Fp2) × (Fp2 × Fp2))) (acc : Quadratic),
      (acc.1.Canon ∧ acc.2.1.Canon ∧ acc.2.2.Canon) →
      let r := l.foldl (fun a p =>
        let (cl, cr) := p.1
        let (dl, dr) := p.2
        let dc := cr.sub cl
        let dd := dr.sub dl
        qpAdd a (cl.mul dl, (dc.mul dl).add (cl.mul dd), dc.mul dd)) acc
      r.1.Canon ∧ r.2.1.Canon ∧ r.2.2.Canon by
    exact this _ (Fp2.zero, Fp2.zero, Fp2.zero) ⟨Fp2.canon_zero, Fp2.canon_zero, Fp2.canon_zero⟩
  intro l
  induction l with
  | nil => intro acc ha; exact ha
  | cons p ps ih =>
    intro acc _
    exact ih _ ⟨Fp2.canon_add _ _, Fp2.canon_add _ _, Fp2.canon_add _ _⟩

private theorem maskCoefficients_canon (k : ℕ) (u pt : List Fp2) :
    let p := maskCoefficients k u pt
    p.1.Canon ∧ p.2.1.Canon ∧ p.2.2.Canon :=
  ⟨Fp2.canon_add _ _, Fp2.canon_mul _ _, Fp2.canon_mul _ _⟩

private theorem stepCoefficients_canon (k : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) :
    let p := stepCoefficients k u eps s
    p.1.Canon ∧ p.2.1.Canon ∧ p.2.2.Canon :=
  ⟨Fp2.canon_add _ _, Fp2.canon_add _ _, Fp2.canon_add _ _⟩

private theorem cubeSumQuadratic_canon (p : Quadratic) : (cubeSumQuadratic p).Canon :=
  Fp2.canon_add _ _

private theorem dot_canon (c v : List Fp2) : (dot c v).Canon := by
  unfold dot
  suffices ∀ (l : List (Fp2 × Fp2)) (init : Fp2), init.Canon →
      (l.foldl (fun a p => a.add (p.1.mul p.2)) init).Canon by
    exact this _ Fp2.zero Fp2.canon_zero
  intro l
  induction l with
  | nil => intro init hi; exact hi
  | cons p ps ih => intro init _; exact ih _ (Fp2.canon_add _ _)

private theorem shrink_canon (v : List Fp2) (x : Fp2) : ∀ y ∈ shrink v x, y.Canon := by
  intro y hy
  unfold shrink at hy
  rw [List.mem_iff_getElem] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  simp only [List.getElem_zipWith]
  exact Fp2.canon_add _ _

private theorem shrink_length (v : List Fp2) (x : Fp2) : (shrink v x).length = v.length / 2 := by
  unfold shrink
  simp only [List.length_zipWith, List.length_take, List.length_drop]
  omega

private theorem padded_canon (s : Shp) (w : List Fp2) (hw : ∀ x ∈ w, x.Canon) :
    ∀ x ∈ padded s w, x.Canon := by
  intro x hx
  unfold padded at hx
  rcases List.mem_append.mp hx with h1 | h2
  · exact hw x h1
  · rw [List.mem_replicate] at h2
    rw [h2.2]
    exact Fp2.canon_zero

/-! ## 2. Algebraic identities in `K = GF[U]/(U² − 7)` -/

section FieldAlg

variable {K : Type} [Field K] [Algebra GF K] (U : K)

private def halfK : K := algebraMap GF K (Fp.new 9223372034707292161).toGF

private theorem halfK_two : (2 : K) * halfK (K := K) = 1 := by
  have hgf : (2 : GF) * (Fp.new 9223372034707292161).toGF = 1 := by
    rw [Fp.toGF_new]
    decide
  unfold halfK
  have hmap := congrArg (algebraMap GF K) hgf
  simpa only [map_mul, map_ofNat, map_one] using hmap

private theorem toK_fp (i : ℕ) (hi : i < 2 ^ 64) : (fp i).toK U = (i : K) :=
  Fp2.toK_fromU64_ofNat U i hi

private theorem toK_halfScale (s : Fp2) : (halfScale s).toK U = s.toK U * halfK :=
  Fp2.toK_mulBase U s _

private theorem toK_dbl (x : Fp2) (hx : x.Canon) : (dbl x).toK U = 2 * x.toK U := by
  unfold dbl
  rw [Fp2.toK_add U x x hx hx]
  ring

private theorem toK_cubeSumQuadratic (p : Quadratic) (h1 : p.1.Canon) (h2 : p.2.1.Canon) (h3 : p.2.2.Canon) :
    (cubeSumQuadratic p).toK U = 2 * p.1.toK U + p.2.1.toK U + p.2.2.toK U := by
  unfold cubeSumQuadratic dbl
  rw [Fp2.toK_add U _ _ (Fp2.canon_add _ _) (Fp2.canon_add _ _),
    Fp2.toK_add U _ _ h1 h1, Fp2.toK_add U _ _ h2 h3]
  ring

private theorem toK_qpAdd (a b : Quadratic)
    (ha : a.1.Canon ∧ a.2.1.Canon ∧ a.2.2.Canon)
    (hb : b.1.Canon ∧ b.2.1.Canon ∧ b.2.2.Canon) :
    (qpAdd a b).1.toK U = a.1.toK U + b.1.toK U ∧
    (qpAdd a b).2.1.toK U = a.2.1.toK U + b.2.1.toK U ∧
    (qpAdd a b).2.2.toK U = a.2.2.toK U + b.2.2.toK U :=
  ⟨Fp2.toK_add U _ _ ha.1 hb.1, Fp2.toK_add U _ _ ha.2.1 hb.2.1, Fp2.toK_add U _ _ ha.2.2 hb.2.2⟩

section WithU

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

private theorem toK_qpScale (a : Quadratic) (s : Fp2) :
    (qpScale a s).1.toK U = s.toK U * a.1.toK U ∧
    (qpScale a s).2.1.toK U = s.toK U * a.2.1.toK U ∧
    (qpScale a s).2.2.toK U = s.toK U * a.2.2.toK U :=
  ⟨Fp2.toK_mul U hU _ _, Fp2.toK_mul U hU _ _, Fp2.toK_mul U hU _ _⟩

/-! ### 2a. `dot` and `productCoefficients` -/

private theorem dot_foldl_toK (l : List (Fp2 × Fp2)) (init : Fp2) (hi : init.Canon) :
    (l.foldl (fun a p => a.add (p.1.mul p.2)) init).toK U =
      init.toK U + (l.map (fun p => p.1.toK U * p.2.toK U)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (Fp2.canon_add _ _), Fp2.toK_add U _ _ hi (Fp2.canon_mul _ _), Fp2.toK_mul U hU]
    ring

private theorem dot_toK (c v : List Fp2) :
    (dot c v).toK U = ((List.zip c v).map (fun p => p.1.toK U * p.2.toK U)).sum := by
  unfold dot
  rw [dot_foldl_toK U hU _ Fp2.zero Fp2.canon_zero, Fp2.toK_zero, zero_add]

private theorem dot_append_toK {c1 c2 v1 v2 : List Fp2} (hlen : c1.length = v1.length) :
    (dot (c1 ++ c2) (v1 ++ v2)).toK U = (dot c1 v1).toK U + (dot c2 v2).toK U := by
  rw [dot_toK U hU, dot_toK U hU, dot_toK U hU, List.zip_append hlen, List.map_append, List.sum_append]

private theorem dot_replicate_zero_toK (n : ℕ) :
    (dot (List.replicate n Fp2.zero) (List.replicate n Fp2.zero)).toK U = 0 := by
  rw [dot_toK U hU]
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.zip_cons_cons, List.map_cons, List.sum_cons,
      Fp2.toK_zero, mul_zero, zero_add]
    exact ih

private theorem dot_padded_toK (s : Shp) (coeff data : List Fp2)
    (hc : coeff.length = s.rows * s.width) (hd : data.length = s.rows * s.width) :
    (dot (padded s coeff) (padded s data)).toK U = (dot coeff data).toK U := by
  unfold padded
  rw [dot_append_toK U hU (by omega), dot_replicate_zero_toK U hU, add_zero]

private theorem prod_foldl_cube_and_eval
    (cl cr dl dr : List Fp2) (acc : Quadratic) (x : Fp2)
    (hcl : ∀ y ∈ cl, y.Canon) (hcr : ∀ y ∈ cr, y.Canon)
    (hdl : ∀ y ∈ dl, y.Canon) (hdr : ∀ y ∈ dr, y.Canon)
    (ha : acc.1.Canon ∧ acc.2.1.Canon ∧ acc.2.2.Canon)
    (h1 : cl.length = cr.length) (h2 : cl.length = dl.length) (h3 : dl.length = dr.length) :
    let res := (List.zip (List.zip cl cr) (List.zip dl dr)).foldl (fun a p =>
      let (cl0, cr0) := p.1
      let (dl0, dr0) := p.2
      let dc := cr0.sub cl0
      let dd := dr0.sub dl0
      qpAdd a (cl0.mul dl0, (dc.mul dl0).add (cl0.mul dd), dc.mul dd)) acc
    (2 * res.1.toK U + res.2.1.toK U + res.2.2.toK U =
      2 * acc.1.toK U + acc.2.1.toK U + acc.2.2.toK U +
        (dot cl dl).toK U + (dot cr dr).toK U) ∧
    (res.1.toK U + x.toK U * (res.2.1.toK U + x.toK U * res.2.2.toK U) =
      acc.1.toK U + x.toK U * (acc.2.1.toK U + x.toK U * acc.2.2.toK U) +
        (dot (List.zipWith (fun l r => l.add (x.mul (r.sub l))) cl cr)
             (List.zipWith (fun l r => l.add (x.mul (r.sub l))) dl dr)).toK U) := by
  induction cl generalizing cr dl dr acc with
  | nil =>
    cases cr with
    | cons _ _ => simp at h1
    | nil =>
      cases dl with
      | cons _ _ => simp at h2
      | nil =>
        cases dr with
        | cons _ _ => simp at h3
        | nil =>
          simp only [List.zip_nil_left, List.foldl_nil, List.zipWith_nil_left, dot_toK U hU,
            List.map_nil, List.sum_nil, add_zero]
          exact ⟨trivial, trivial⟩
  | cons c0 cs ih =>
    cases cr with
    | nil => simp at h1
    | cons c1 crs =>
      cases dl with
      | nil => simp at h2
      | cons d0 ds =>
        cases dr with
        | nil => simp at h3
        | cons d1 drs =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
          have hc0 : c0.Canon := hcl c0 (by simp)
          have hc1 : c1.Canon := hcr c1 (by simp)
          have hd0 : d0.Canon := hdl d0 (by simp)
          have hd1 : d1.Canon := hdr d1 (by simp)
          have hcs : ∀ y ∈ cs, y.Canon := fun y hy => hcl y (by simp [hy])
          have hcrs : ∀ y ∈ crs, y.Canon := fun y hy => hcr y (by simp [hy])
          have hds : ∀ y ∈ ds, y.Canon := fun y hy => hdl y (by simp [hy])
          have hdrs : ∀ y ∈ drs, y.Canon := fun y hy => hdr y (by simp [hy])
          set dc := c1.sub c0
          set dd := d1.sub d0
          set term : Quadratic := (c0.mul d0, (dc.mul d0).add (c0.mul dd), dc.mul dd)
          set acc' : Quadratic := qpAdd acc term
          have ha' : acc'.1.Canon ∧ acc'.2.1.Canon ∧ acc'.2.2.Canon :=
            ⟨Fp2.canon_add _ _, Fp2.canon_add _ _, Fp2.canon_add _ _⟩
          have ht : term.1.Canon ∧ term.2.1.Canon ∧ term.2.2.Canon :=
            ⟨Fp2.canon_mul _ _, Fp2.canon_add _ _, Fp2.canon_mul _ _⟩
          have hstep := ih crs ds drs acc' hcs hcrs hds hdrs ha' h1 h2 h3
          have hqp := toK_qpAdd U acc term ha ht
          have hdcK : dc.toK U = c1.toK U - c0.toK U := Fp2.toK_sub U c1 c0 hc1 hc0
          have hddK : dd.toK U = d1.toK U - d0.toK U := Fp2.toK_sub U d1 d0 hd1 hd0
          have ht0K : term.1.toK U = c0.toK U * d0.toK U := Fp2.toK_mul U hU _ _
          have ht1K : term.2.1.toK U = (c1.toK U - c0.toK U) * d0.toK U + c0.toK U * (d1.toK U - d0.toK U) := by
            show ((dc.mul d0).add (c0.mul dd)).toK U = _
            rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
              Fp2.toK_mul U hU, Fp2.toK_mul U hU, hdcK, hddK]
          have ht2K : term.2.2.toK U = (c1.toK U - c0.toK U) * (d1.toK U - d0.toK U) := by
            show (dc.mul dd).toK U = _
            rw [Fp2.toK_mul U hU, hdcK, hddK]
          have hshc : (c0.add (x.mul (c1.sub c0))).toK U = c0.toK U + x.toK U * (c1.toK U - c0.toK U) := by
            rw [Fp2.toK_add U _ _ hc0 (Fp2.canon_mul _ _), Fp2.toK_mul U hU, hdcK]
          have hshd : (d0.add (x.mul (d1.sub d0))).toK U = d0.toK U + x.toK U * (d1.toK U - d0.toK U) := by
            rw [Fp2.toK_add U _ _ hd0 (Fp2.canon_mul _ _), Fp2.toK_mul U hU, hddK]
          simp only [List.zip_cons_cons, List.foldl_cons, List.zipWith_cons_cons]
          constructor
          · rw [hstep.1, hqp.1, hqp.2.1, hqp.2.2, ht0K, ht1K, ht2K]
            simp only [dot_toK U hU, List.zip_cons_cons, List.map_cons, List.sum_cons]
            ring
          · rw [hstep.2, hqp.1, hqp.2.1, hqp.2.2, ht0K, ht1K, ht2K]
            simp only [dot_toK U hU, List.zip_cons_cons, List.map_cons, List.sum_cons]
            rw [hshc, hshd]
            ring

private theorem productCoefficients_cube_and_eval
    (coeff data : List Fp2) (x : Fp2) (h : ℕ)
    (hc : coeff.length = 2 * h) (hd : data.length = 2 * h)
    (hcc : ∀ y ∈ coeff, y.Canon) (hdc : ∀ y ∈ data, y.Canon) :
    let p := productCoefficients coeff data
    (2 * p.1.toK U + p.2.1.toK U + p.2.2.toK U = (dot coeff data).toK U) ∧
    (p.1.toK U + x.toK U * (p.2.1.toK U + x.toK U * p.2.2.toK U) =
      (dot (shrink coeff x) (shrink data x)).toK U) := by
  have hh : data.length / 2 = h := by omega
  have hhc : coeff.length / 2 = h := by omega
  have h1 : (coeff.take h).length = (coeff.drop h).length := by simp [hc]; omega
  have h2 : (coeff.take h).length = (data.take h).length := by simp [hc, hd]
  have h3 : (data.take h).length = (data.drop h).length := by simp [hd]; omega
  have hcl : ∀ y ∈ coeff.take h, y.Canon := fun y hy => hcc y (List.mem_of_mem_take hy)
  have hcr : ∀ y ∈ coeff.drop h, y.Canon := fun y hy => hcc y (List.mem_of_mem_drop hy)
  have hdl : ∀ y ∈ data.take h, y.Canon := fun y hy => hdc y (List.mem_of_mem_take hy)
  have hdr : ∀ y ∈ data.drop h, y.Canon := fun y hy => hdc y (List.mem_of_mem_drop hy)
  have hmain := prod_foldl_cube_and_eval U hU
    (coeff.take h) (coeff.drop h) (data.take h) (data.drop h)
    (Fp2.zero, Fp2.zero, Fp2.zero) x hcl hcr hdl hdr
    ⟨Fp2.canon_zero, Fp2.canon_zero, Fp2.canon_zero⟩ h1 h2 h3
  unfold productCoefficients shrink
  rw [hh, hhc]
  constructor
  · rw [hmain.1]
    simp only [Fp2.toK_zero, mul_zero, add_zero, zero_add]
    have hsplit := dot_append_toK U hU (c1 := coeff.take h) (c2 := coeff.drop h)
      (v1 := data.take h) (v2 := data.drop h) h2
    rw [List.take_append_drop, List.take_append_drop] at hsplit
    exact hsplit.symm
  · rw [hmain.2]
    simp only [Fp2.toK_zero, mul_zero, add_zero, zero_add]

/-! ### 2b. `uPrefix`, `uTail`, and `maskCoefficients` -/

omit hU in
private theorem uPrefix_snoc (u pt : List Fp2) (x : Fp2) :
    uPrefix u (pt ++ [x]) =
      let (a, b) := uAt u pt.length
      (uPrefix u pt).add (x.mul (a.add (b.mul x))) := by
  unfold uPrefix
  rw [List.zipIdx_append, List.foldl_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, zero_add, List.foldl_cons, List.foldl_nil]

omit hU in
private theorem uTail_foldl_toK (l : List (Fp2 × Fp2)) (init : Fp2)
    (hi : init.Canon) (hl : ∀ p ∈ l, p.1.Canon ∧ p.2.Canon) :
    (l.foldl (fun acc ab => (acc.add ab.1).add ab.2) init).toK U =
      init.toK U + (l.map (fun ab => ab.1.toK U + ab.2.toK U)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hps : ∀ q ∈ ps, q.1.Canon ∧ q.2.Canon := fun q hq => hl q (by simp [hq])
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (Fp2.canon_add _ _) hps,
      Fp2.toK_add U _ _ (Fp2.canon_add _ _) hp.2,
      Fp2.toK_add U _ _ hi hp.1]
    ring

omit hU in
private theorem uTail_step_toK (u : List Fp2) (k i : ℕ) (hi : i < k)
    (hu : ∀ y ∈ u, y.Canon) :
    (uTail u k i).toK U =
      (uAt u i).1.toK U + (uAt u i).2.toK U + (uTail u k (i + 1)).toK U := by
  unfold uTail
  have hsub : k - i = (k - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  have h1 : ∀ p ∈ (uAt u (0 + i) ::
      (List.range (k - (i + 1))).map ((fun j => uAt u (j + i)) ∘ Nat.succ)),
      p.1.Canon ∧ p.2.Canon := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact uAt_canon hu _
    · rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
      exact uAt_canon hu _
  have h2 : ∀ p ∈ ((List.range (k - (i + 1))).map (fun j => uAt u (j + (i + 1)))),
      p.1.Canon ∧ p.2.Canon := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    exact uAt_canon hu _
  rw [uTail_foldl_toK U _ Fp2.zero Fp2.canon_zero h1,
    uTail_foldl_toK U _ Fp2.zero Fp2.canon_zero h2]
  simp only [Fp2.toK_zero, zero_add, List.map_cons, List.sum_cons, zero_add]
  have hmapEq : (List.range (k - (i + 1))).map ((fun j => uAt u (j + i)) ∘ Nat.succ) =
      (List.range (k - (i + 1))).map (fun j => uAt u (j + (i + 1))) := by
    apply List.map_congr_left
    intro j _
    show uAt u (j + 1 + i) = uAt u (j + (i + 1))
    congr 1
    omega
  rw [hmapEq]

private theorem maskCoefficients_cube_and_eval (k : ℕ) (u pt : List Fp2) (x : Fp2)
    (hi : pt.length < k) (hpow : 2 ^ k < 2 ^ 64)
    (hu : ∀ y ∈ u, y.Canon) :
    let m := maskCoefficients k u pt
    let sc : K := (2 ^ (k - pt.length) : ℕ)
    let sc' : K := (2 ^ (k - (pt.length + 1)) : ℕ)
    (2 * m.1.toK U + m.2.1.toK U + m.2.2.toK U =
      sc * (uPrefix u pt).toK U + (sc * halfK) * (uTail u k pt.length).toK U) ∧
    (m.1.toK U + x.toK U * (m.2.1.toK U + x.toK U * m.2.2.toK U) =
      sc' * (uPrefix u (pt ++ [x])).toK U + (sc' * halfK) * (uTail u k (pt.length + 1)).toK U) := by
  have hle : k - pt.length - 1 ≤ k := by omega
  have hpow' : 2 ^ (k - pt.length - 1) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hle) hpow
  have hexp : k - pt.length = (k - pt.length - 1) + 1 := by omega
  have hscEq : ((2 ^ (k - pt.length) : ℕ) : K) = 2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) := by
    rw [hexp, pow_succ]
    push_cast
    ring
  have hsubEq : k - (pt.length + 1) = k - pt.length - 1 := by omega
  have hfp : (fp (2 ^ (k - pt.length - 1))).toK U = ((2 ^ (k - pt.length - 1) : ℕ) : K) :=
    toK_fp U _ hpow'
  have hm0 : (maskCoefficients k u pt).1.toK U =
      ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
      (((2 ^ (k - pt.length - 1) : ℕ) : K) * halfK) * (uTail u k (pt.length + 1)).toK U := by
    unfold maskCoefficients
    dsimp only
    rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU, Fp2.toK_mul U hU, toK_halfScale U, hfp]
  have hm1 : (maskCoefficients k u pt).2.1.toK U =
      ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uAt u pt.length).1.toK U := by
    unfold maskCoefficients
    dsimp only
    rw [Fp2.toK_mul U hU, hfp]
  have hm2 : (maskCoefficients k u pt).2.2.toK U =
      ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uAt u pt.length).2.toK U := by
    unfold maskCoefficients
    dsimp only
    rw [Fp2.toK_mul U hU, hfp]
  have h2half := halfK_two (K := K)
  have htail := uTail_step_toK U u k pt.length hi hu
  have hpref : (uPrefix u (pt ++ [x])).toK U =
      (uPrefix u pt).toK U + x.toK U * ((uAt u pt.length).1.toK U + (uAt u pt.length).2.toK U * x.toK U) := by
    rw [uPrefix_snoc]
    dsimp only
    rw [Fp2.toK_add U _ _ (uPrefix_canon hu) (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU,
      Fp2.toK_add U _ _ (uAt_canon hu _).1 (Fp2.canon_mul _ _),
      Fp2.toK_mul U hU]
  constructor
  · rw [hm0, hm1, hm2, hscEq, htail]
    calc
      2 * (((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
          ((2 ^ (k - pt.length - 1) : ℕ) : K) * halfK * (uTail u k (pt.length + 1)).toK U) +
        ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uAt u pt.length).1.toK U +
        ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uAt u pt.length).2.toK U
      _ = 2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
          ((2 ^ (k - pt.length - 1) : ℕ) : K) * ((2 * halfK) * (uTail u k (pt.length + 1)).toK U +
            (uAt u pt.length).1.toK U + (uAt u pt.length).2.toK U) := by ring
      _ = 2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
          ((2 ^ (k - pt.length - 1) : ℕ) : K) * (1 * (uTail u k (pt.length + 1)).toK U +
            (uAt u pt.length).1.toK U + (uAt u pt.length).2.toK U) := by rw [h2half]
      _ = 2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
          ((2 ^ (k - pt.length - 1) : ℕ) : K) * ((2 * halfK) *
            ((uAt u pt.length).1.toK U + (uAt u pt.length).2.toK U + (uTail u k (pt.length + 1)).toK U)) := by
            rw [h2half]; ring
      _ = 2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) * (uPrefix u pt).toK U +
          2 * ((2 ^ (k - pt.length - 1) : ℕ) : K) * halfK *
            ((uAt u pt.length).1.toK U + (uAt u pt.length).2.toK U + (uTail u k (pt.length + 1)).toK U) := by
            ring
  · rw [hm0, hm1, hm2, hsubEq, hpref]
    ring

/-! ## 3. Round invariant and totality of `makeRound` / `makeRounds` / `replayFold` -/

end WithU

/-- The inductive invariant maintained across all `k` rounds of `ProverFold.makeRounds`. -/
structure RoundInv (k width pads : ℕ) (u : List Fp2) (eps : Fp2) (s : RoundState) : Prop where
  ptLen : s.point.length ≤ k
  coeffLen : s.coeff.length = 2 ^ (k - s.point.length) * width
  dataLen : s.data.length = 2 ^ (k - s.point.length) * width
  padsLen : s.pads.length = 2 ^ (k - s.point.length) * pads
  sumCanon : s.sum.Canon
  coeffCanon : ∀ y ∈ s.coeff, y.Canon
  dataCanon : ∀ y ∈ s.data, y.Canon
  padsCanon : ∀ y ∈ s.pads, y.Canon
  sumEq : s.sum.toK U =
    eps.toK U * (dot s.coeff s.data).toK U +
    ((2 ^ (k - s.point.length) : ℕ) : K) * (uPrefix u s.point).toK U +
    (((2 ^ (k - s.point.length) : ℕ) : K) * halfK) * (uTail u k s.point.length).toK U

section Rounds

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

omit [Field K] [Algebra GF K] hU in
private theorem makeRound_eq_some_of (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (s : RoundState) (x target : Fp2) (tr : Tr)
    (hcube : cubeSumQuadratic (stepCoefficients k u eps s) = s.sum)
    (hadv : advance H (transmitted (stepCoefficients k u eps s)) s.sum s.tr = some (x, target, tr)) :
    makeRound H k u eps s =
      some (transmitted (stepCoefficients k u eps s),
        ⟨s.point ++ [x], target, tr, shrink s.coeff x, shrink s.data x, shrink s.pads x⟩) := by
  unfold makeRound
  dsimp only
  rw [ite_eq_right (not_not.mpr hcube), hadv]

private theorem makeRound_total_K (H : HIn → Dig) (k width pads : ℕ) (u : List Fp2) (eps : Fp2)
    (s : RoundState) (hpow : 2 ^ k < 2 ^ 64)
    (hu : ∀ y ∈ u, y.Canon) (hlt : s.point.length < k)
    (hinv : RoundInv U k width pads u eps s) :
    ∃ m next,
      makeRound H k u eps s = some (m, next) ∧
      next.point.length = s.point.length + 1 ∧
      next.tr.key = s.tr.key ∧
      RoundInv U k width pads u eps next := by
  set poly := stepCoefficients k u eps s
  have hpc := productCoefficients_canon s.coeff s.data
  have hmc := maskCoefficients_canon k u s.point
  have hsc := stepCoefficients_canon k u eps s
  have hqpS : (qpScale (productCoefficients s.coeff s.data) eps).1.Canon ∧
      (qpScale (productCoefficients s.coeff s.data) eps).2.1.Canon ∧
      (qpScale (productCoefficients s.coeff s.data) eps).2.2.Canon :=
    ⟨Fp2.canon_mul _ _, Fp2.canon_mul _ _, Fp2.canon_mul _ _⟩
  have hpolyK := toK_qpAdd U _ _ hqpS hmc
  have hscaleK := toK_qpScale U hU (productCoefficients s.coeff s.data) eps
  have hexp : k - s.point.length = (k - s.point.length - 1) + 1 := by omega
  have hpow2 : 2 ^ (k - s.point.length) = 2 * 2 ^ (k - s.point.length - 1) := by
    conv_lhs => rw [hexp]
    rw [pow_succ, mul_comm]
  have hlenC : s.coeff.length = 2 * (2 ^ (k - s.point.length - 1) * width) := by
    rw [hinv.coeffLen, hpow2, Nat.mul_assoc]
  have hlenD : s.data.length = 2 * (2 ^ (k - s.point.length - 1) * width) := by
    rw [hinv.dataLen, hpow2, Nat.mul_assoc]
  have hlenP : s.pads.length = 2 * (2 ^ (k - s.point.length - 1) * pads) := by
    rw [hinv.padsLen, hpow2, Nat.mul_assoc]
  have hprod0 := productCoefficients_cube_and_eval U hU s.coeff s.data Fp2.zero
    (2 ^ (k - s.point.length - 1) * width) hlenC hlenD hinv.coeffCanon hinv.dataCanon
  have hmask0 := maskCoefficients_cube_and_eval U hU k u s.point Fp2.zero hlt hpow hu
  -- 1. `cubeSumQuadratic poly = s.sum` via `Fp2.toK_injective`
  have hcubeK : (cubeSumQuadratic poly).toK U = s.sum.toK U := by
    rw [toK_cubeSumQuadratic U poly hsc.1 hsc.2.1 hsc.2.2]
    dsimp only [poly, stepCoefficients]
    rw [hpolyK.1, hpolyK.2.1, hpolyK.2.2, hscaleK.1, hscaleK.2.1, hscaleK.2.2, hinv.sumEq]
    have hsum1 := hprod0.1
    have hsum2 := hmask0.1
    calc
      2 * (eps.toK U * (productCoefficients s.coeff s.data).1.toK U + (maskCoefficients k u s.point).1.toK U) +
        (eps.toK U * (productCoefficients s.coeff s.data).2.1.toK U + (maskCoefficients k u s.point).2.1.toK U) +
        (eps.toK U * (productCoefficients s.coeff s.data).2.2.toK U + (maskCoefficients k u s.point).2.2.toK U)
      _ = eps.toK U * (2 * (productCoefficients s.coeff s.data).1.toK U +
            (productCoefficients s.coeff s.data).2.1.toK U + (productCoefficients s.coeff s.data).2.2.toK U) +
          (2 * (maskCoefficients k u s.point).1.toK U +
            (maskCoefficients k u s.point).2.1.toK U + (maskCoefficients k u s.point).2.2.toK U) := by ring
      _ = eps.toK U * (dot s.coeff s.data).toK U +
          (((2 ^ (k - s.point.length) : ℕ) : K) * (uPrefix u s.point).toK U +
            ((2 ^ (k - s.point.length) : ℕ) : K) * halfK * (uTail u k s.point.length).toK U) := by
          rw [hsum1, hsum2]
      _ = _ := by ring
  have hcube : cubeSumQuadratic poly = s.sum :=
    Fp2.toK_injective U hU (cubeSumQuadratic_canon poly) hinv.sumCanon hcubeK
  -- 2. `advance H (transmitted poly) s.sum s.tr` succeeds via `TowerTotal.advance_total`
  have hAdv := TowerTotal.advance_total H (transmitted poly) s.sum s.tr
    ((canon_true_iff _).mpr hsc.1) ((canon_true_iff _).mpr hsc.2.2)
  rcases hAdv with ⟨hAdvEq, _, hNextSumCanonB, hKeyEq⟩
  set t1 := s.tr.absorbFp2 H (ascii "b6b-source-fold-round") [poly.1, poly.2.2]
  set r := t1.challengeFp2 H
  set lin := (s.sum.sub (dbl poly.1)).sub poly.2.2
  set nextSum := poly.1.add (r.1.mul (lin.add (r.1.mul poly.2.2)))
  set next : RoundState := ⟨s.point ++ [r.1], nextSum, r.2, shrink s.coeff r.1, shrink s.data r.1, shrink s.pads r.1⟩
  have hlinK : lin.toK U = poly.2.1.toK U := by
    have hdblC : (dbl poly.1).Canon := Fp2.canon_add _ _
    have hsub1C : (s.sum.sub (dbl poly.1)).Canon := Fp2.canon_sub _ _ hinv.sumCanon hdblC
    rw [Fp2.toK_sub U _ _ hsub1C hsc.2.2, Fp2.toK_sub U _ _ hinv.sumCanon hdblC,
      toK_dbl U _ hsc.1, ← hcubeK, toK_cubeSumQuadratic U poly hsc.1 hsc.2.1 hsc.2.2]
    ring
  have hlinC : lin.Canon := Fp2.canon_sub _ _ (Fp2.canon_sub _ _ hinv.sumCanon (Fp2.canon_add _ _)) hsc.2.2
  have hnextSumK : nextSum.toK U = poly.1.toK U + r.1.toK U * (poly.2.1.toK U + r.1.toK U * poly.2.2.toK U) := by
    rw [Fp2.toK_add U _ _ hsc.1 (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
      Fp2.toK_add U _ _ hlinC (Fp2.canon_mul _ _), Fp2.toK_mul U hU, hlinK]
  have hprodR := productCoefficients_cube_and_eval U hU s.coeff s.data r.1
    (2 ^ (k - s.point.length - 1) * width) hlenC hlenD hinv.coeffCanon hinv.dataCanon
  have hmaskR := maskCoefficients_cube_and_eval U hU k u s.point r.1 hlt hpow hu
  have hmr : makeRound H k u eps s = some (transmitted poly, next) :=
    makeRound_eq_some_of H k u eps s r.1 nextSum r.2 hcube hAdvEq
  refine ⟨transmitted poly, next, hmr, by simp [next], hKeyEq, ?_⟩
  have hsubEq : k - (s.point ++ [r.1]).length = k - s.point.length - 1 := by simp; omega
  refine ⟨by simp [next]; omega, ?_, ?_, ?_, (canon_true_iff _).mp hNextSumCanonB,
    shrink_canon _ _, shrink_canon _ _, shrink_canon _ _, ?_⟩
  · show (shrink s.coeff r.1).length = 2 ^ (k - (s.point ++ [r.1]).length) * width
    rw [shrink_length, hlenC, hsubEq]; omega
  · show (shrink s.data r.1).length = 2 ^ (k - (s.point ++ [r.1]).length) * width
    rw [shrink_length, hlenD, hsubEq]; omega
  · show (shrink s.pads r.1).length = 2 ^ (k - (s.point ++ [r.1]).length) * pads
    rw [shrink_length, hlenP, hsubEq]; omega
  · show nextSum.toK U = _
    simp only [next, List.length_append, List.length_singleton]
    rw [hnextSumK]
    dsimp only [poly, stepCoefficients]
    rw [hpolyK.1, hpolyK.2.1, hpolyK.2.2, hscaleK.1, hscaleK.2.1, hscaleK.2.2]
    have hp2 := hprodR.2
    have hm2 := hmaskR.2
    calc
      eps.toK U * (productCoefficients s.coeff s.data).1.toK U + (maskCoefficients k u s.point).1.toK U +
        r.1.toK U * (eps.toK U * (productCoefficients s.coeff s.data).2.1.toK U + (maskCoefficients k u s.point).2.1.toK U +
          r.1.toK U * (eps.toK U * (productCoefficients s.coeff s.data).2.2.toK U + (maskCoefficients k u s.point).2.2.toK U))
      _ = eps.toK U * ((productCoefficients s.coeff s.data).1.toK U +
            r.1.toK U * ((productCoefficients s.coeff s.data).2.1.toK U + r.1.toK U * (productCoefficients s.coeff s.data).2.2.toK U)) +
          ((maskCoefficients k u s.point).1.toK U +
            r.1.toK U * ((maskCoefficients k u s.point).2.1.toK U + r.1.toK U * (maskCoefficients k u s.point).2.2.toK U)) := by ring
      _ = eps.toK U * (dot (shrink s.coeff r.1) (shrink s.data r.1)).toK U +
          (((2 ^ (k - (s.point.length + 1)) : ℕ) : K) * (uPrefix u (s.point ++ [r.1])).toK U +
            ((2 ^ (k - (s.point.length + 1)) : ℕ) : K) * halfK * (uTail u k (s.point.length + 1)).toK U) := by
          rw [hp2, hm2]
      _ = _ := by ring

private theorem makeRounds_total_K (H : HIn → Dig) (k width pads : ℕ) (u : List Fp2) (eps : Fp2)
    (n : ℕ) (s : RoundState) (hpow : 2 ^ k < 2 ^ 64)
    (hu : ∀ y ∈ u, y.Canon) (hrem : s.point.length + n ≤ k)
    (hinv : RoundInv U k width pads u eps s) :
    ∃ words final,
      makeRounds H k u eps n s = some (words, final) ∧
      words.length = n ∧
      final.point.length = s.point.length + n ∧
      final.tr.key = s.tr.key ∧
      RoundInv U k width pads u eps final := by
  induction n generalizing s with
  | zero =>
    exact ⟨[], s, rfl, rfl, by omega, rfl, hinv⟩
  | succ m ih =>
    obtain ⟨w, next, hmr, hpt, hkey1, hinv1⟩ :=
      makeRound_total_K U hU H k width pads u eps s hpow hu (by omega) hinv
    obtain ⟨ws, final, hmrs, hlen, hpt2, hkey2, hinv2⟩ :=
      ih next (by omega) hinv1
    refine ⟨w :: ws, final, ?_, by simp [hlen], by omega, hkey2.trans hkey1, hinv2⟩
    simp only [makeRounds, hmr, hmrs, Option.bind_eq_bind, Option.bind_some]

end Rounds

end FieldAlg

/-! ## 4. Replay soundness and top-level `proveMaskedFold_total` -/

/-- Any successful `makeRounds` trace replays identically through `foldRounds`. -/
theorem makeRounds_replays (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2) :
    ∀ (n : ℕ) (s final : RoundState) (words : List (Fp2 × Fp2)),
      makeRounds H k u eps n s = some (words, final) →
      foldRounds H words s.point s.sum s.tr s.coeff =
        some (final.point, final.sum, final.tr, final.coeff) := by
  intro n
  induction n with
  | zero =>
    intro s final words h
    simp only [makeRounds, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | succ m ih =>
    intro s final words h
    simp only [makeRounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w, next⟩, hmr, ⟨ws, final'⟩, hmrs, hEq⟩ := h
    rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
    obtain ⟨x, hAdv, hPt, hC, _, _⟩ := makeRound_replays H k u eps s next w hmr
    have hRest := ih next final' ws hmrs
    rw [hPt, hC] at hRest
    simp only [foldRounds, hAdv]
    exact hRest

/-- Any successful `makeRounds` trace replays to the exact same `RoundState` via `replayFold`. -/
theorem replayFold_of_makeRounds (H : HIn → Dig) (k : ℕ) (u : List Fp2) (eps : Fp2)
    (n : ℕ) (s final : RoundState) (words : List (Fp2 × Fp2))
    (h : makeRounds H k u eps n s = some (words, final)) :
    replayFold H s final words = some final := by
  unfold replayFold
  rw [makeRounds_replays H k u eps n s final words h]
  rfl

/-- **Deterministic totality of `ProverFold.proveMaskedFold`**: ZERO random refusal sites.
Whenever the shape is valid (`s.rows > 1`, `s.width > 0`, `s.pads > 0`, `s.rows ≤ 2 ^ s.rowVars`,
`2 ^ s.rowVars < 2 ^ 64`), the vectors have exact lengths and are canonical, and `start` returns
a canonical `(eps, target, tr)` with `target = (eps.mul (dot coeff data)).add (maskCubeSum s.rowVars u)`,
`proveMaskedFold` ALWAYS returns `some (foldP, next)` with exact folded lengths and key preservation. -/
theorem proveMaskedFold_total (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr))
    (hRows : s.rows > 1) (hW : s.width > 0) (hP : s.pads > 0)
    (hPowGe : s.rows ≤ 2 ^ s.rowVars) (hPowLt : 2 ^ s.rowVars < 2 ^ 64)
    (hcLen : coeff.length = s.rows * s.width)
    (hdLen : data.length = s.rows * s.width)
    (hpLen : pads.length = s.rows * s.pads)
    (huLen : u.length = s.maskWords)
    (hCanon : (coeff ++ data ++ pads ++ u).all canon = true)
    (eps target : Fp2) (tr : Tr)
    (hStart : start (maskCubeSum s.rowVars u) = some (eps, target, tr))
    (hTarget : target = (eps.mul (dot coeff data)).add (maskCubeSum s.rowVars u)) :
    ∃ foldP next,
      proveMaskedFold H s coeff data pads u start = some (foldP, next) ∧
      foldP.maskSum = maskCubeSum s.rowVars u ∧
      foldP.rounds.length = s.rowVars ∧
      next.point.length = s.rowVars ∧
      next.data.length = s.width ∧
      next.pads.length = s.pads ∧
      next.sum.Canon ∧
      next.tr.key = tr.key ∧
      (next.data ++ next.pads).all canon = true := by
  -- Instantiate concrete `K = GF[U] / (U² - 7)` using `AdjoinRoot`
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
  set z := pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero
  set initial : RoundState := ⟨[], target, tr, padded s coeff, padded s data, z⟩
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
  have hDLenF : written.data.length = s.width := by
    have := hInvF.dataLen
    rw [hPtLen] at this
    simpa [initial] using this
  have hPLenF : written.pads.length = s.pads := by
    have := hInvF.padsLen
    rw [hPtLen] at this
    simpa [initial] using this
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
  refine ⟨⟨maskCubeSum s.rowVars u, words⟩, written, ?_, rfl, hWLen, by simpa [initial] using hPtLen,
    hDLenF, hPLenF, hInvF.sumCanon, hKeyEq, hOutCanon⟩
  unfold proveMaskedFold
  simp only [guard, ite_eq_left hG1, ite_eq_left hCanon, hStart, Option.bind_eq_bind, Option.bind_some, pure]
  rw [hMR]
  simp only [Option.bind_some]
  rw [hRep]
  simp only [Option.bind_some, ite_eq_left hG2]

/-! ## 5. Non-vacuity and negative control -/

private def fxShp : Shp :=
  { role := .joint, rows := 2, width := 1, pads := 1, checks := 1, codeLog := 2 }

private def fxFp (i : ℕ) : Fp2 := Fp2.fromBase (Fp.new (UInt64.ofNat i))

private def fxCoeff : List Fp2 := [fxFp 2, fxFp 3]
private def fxData : List Fp2 := [fxFp 5, fxFp 7]
private def fxPads : List Fp2 := [fxFp 19, fxFp 23]
private def fxU : List Fp2 := [fxFp 11, fxFp 13, fxFp 17]

private theorem fx_proveMaskedFold_total_witness :
    ∃ foldP next,
      proveMaskedFold StageSlot.fixtureHash fxShp fxCoeff fxData fxPads fxU
        (fun sum => some (fxFp 3, ((fxFp 3).mul (dot fxCoeff fxData)).add sum, StageSlot.fixtureStart))
      = some (foldP, next) ∧
      foldP.rounds.length = 1 ∧ next.data.length = 1 ∧ next.pads.length = 1 := by
  obtain ⟨foldP, next, hEq, _, hRL, _, hDL, hPL, _, _, _⟩ :=
    proveMaskedFold_total StageSlot.fixtureHash fxShp fxCoeff fxData fxPads fxU
      (fun sum => some (fxFp 3, ((fxFp 3).mul (dot fxCoeff fxData)).add sum, StageSlot.fixtureStart))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fxFp 3) (((fxFp 3).mul (dot fxCoeff fxData)).add (maskCubeSum fxShp.rowVars fxU))
      StageSlot.fixtureStart rfl rfl
  exact ⟨foldP, next, hEq, hRL, hDL, hPL⟩

/-- Negative control: an inconsistent target (`+ 1` off from the sum) causes `proveMaskedFold` to refuse. -/
theorem fx_proveMaskedFold_wrong_sum_refuses :
    proveMaskedFold StageSlot.fixtureHash fxShp fxCoeff fxData fxPads fxU
      (fun sum => some (fxFp 3, (((fxFp 3).mul (dot fxCoeff fxData)).add sum).add Fp2.one, StageSlot.fixtureStart))
    = none := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Shp
  premises s := s = fxShp ∧ s.rows > 1 ∧ s.rows ≤ 2 ^ s.rowVars
  honestAccepts s :=
    (∃ foldP next,
      proveMaskedFold StageSlot.fixtureHash s fxCoeff fxData fxPads fxU
        (fun sum => some (fxFp 3, ((fxFp 3).mul (dot fxCoeff fxData)).add sum, StageSlot.fixtureStart))
      = some (foldP, next) ∧
      foldP.rounds.length = 1 ∧ next.data.length = 1 ∧ next.pads.length = 1) ∧
    proveMaskedFold StageSlot.fixtureHash s fxCoeff fxData fxPads fxU
      (fun sum => some (fxFp 3, (((fxFp 3).mul (dot fxCoeff fxData)).add sum).add Fp2.one, StageSlot.fixtureStart))
    = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨fxShp, ⟨rfl, by decide, by decide⟩, fx_proveMaskedFold_total_witness, fx_proveMaskedFold_wrong_sum_refuses⟩

end ZK60.Lib.SegmentRun.JHonest.FoldTotal
