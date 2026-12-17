/-
Honest completeness of the B6b tower, part 8: the first rungs' claim batch is true, and the first rung's sparse BAT
weights agree with the later rung's dense form, read in `K`.

* `termAmt_scale`, `termSum_scale`, `claimTerms_sum`: a term's contribution is linear in its amount, so a claim's
  terms weighted by a draw `x` contribute `x` times the claim's own terms;
* `claim_true_K`: a TRUE claim (`HonestTowerInputK.TowerClaimsTrue`) contributes its value;
* `claimBatch_eq`, `foldl_target_toK`: the batched target and terms `claimBatch` returns, written out;
* **`claimBatch_true`**: on true claims, the batched target is the claim of the dense initial weights of the batched
  terms on the data: `dot (initialWeights ts) data = target`;
* **`dotK_firstW_later`**: the first rung's outgoing weights (`firstW`: the sparse terms scaled by `sc·ε·eq(ρ, row)`)
  read the same claim as the later form `laterWeights` on the folded dense initial weights.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerDense
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInputK
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstNext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerFirstK

open Finset
open ZK60.Exec ZK60.B6b.TowerExec
open ZK60.B6b (uPre)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.FirstW (amtF amtF_canon dotK_firstW termAmt_canon)
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (termAmt_amtF_toK)
open ZK60.Lib.SegmentRun.JTower (firstW)
open ZK60.Lib.SegmentRun.JHonest.TowerDense
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (TowerClaimsTrue)

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-! ## 1. Terms are linear in their amounts -/

theorem termAmt_scale (j r c lg : ℕ) (pt : Option (List Fp2)) (x a : Fp2) :
    (termAmt j (r, c, lg, pt, x.mul a)).toK U = x.toK U * (termAmt j (r, c, lg, pt, a)).toK U := by
  unfold termAmt
  dsimp only
  split_ifs
  · rcases pt with _ | pt
    · exact Fp2.toK_mul U hU _ _
    · dsimp only
      simp only [Fp2.toK_mul U hU]
      ring
  · rw [Fp2.toK_zero U, mul_zero]

theorem termSum_scale (w : ℕ) (y : ℕ → K) (r c lg : ℕ) (pt : Option (List Fp2)) (x a : Fp2) :
    termSum U w y (r, c, lg, pt, x.mul a) = x.toK U * termSum U w y (r, c, lg, pt, a) := by
  have e : ∀ b : Fp2, termSum U w y (r, c, lg, pt, b) =
      ∑ j ∈ range (2 ^ lg), (termAmt (c + j) (r, c, lg, pt, b)).toK U * y (r * w + (c + j)) := fun _ => rfl
  rw [e, e, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [termAmt_scale U hU]
  ring

/-- A claim's terms weighted by `x` contribute `x` times its terms at weight one. -/
theorem claimTerms_sum (w : ℕ) (y : ℕ → K) (b : ℕ) (x : Fp2) (ms : List TermJ) :
    ((claimTerms b x ms).map (termSum U w y)).sum = x.toK U * ((claimTerms b Fp2.one ms).map (termSum U w y)).sum := by
  induction ms with
  | nil => simp [claimTerms]
  | cons m ms ih =>
    have e : ∀ z : Fp2, claimTerms b z (m :: ms) = (b + m.row, m.column, m.log, m.point, z.mul m.coef) ::
        claimTerms b z ms := fun _ => rfl
    rw [e, e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, termSum_scale U hU,
      termSum_scale U hU (w := w) (a := m.coef) (x := Fp2.one), Fp2.toK_one]
    ring

/-- **A true claim contributes its value.** -/
theorem claim_true_K (g : Shp) (data : List Fp2) (hdl : data.length = g.rows * g.width) (b : ℕ)
    (c : List TermJ × Fp2) (hc : ∃ w, ProverTower.initialWeights g (claimTerms b Fp2.one c.1) = some w ∧
      dot w data = c.2) :
    ((claimTerms b Fp2.one c.1).map (termSum U g.width fun n => (data.getD n Fp2.zero).toK U)).sum = c.2.toK U := by
  obtain ⟨w, hw, hd⟩ := hc
  have hts : ∀ t ∈ claimTerms b Fp2.one c.1, t.2.2.2.2.Canon := by
    intro t ht
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp ht
    exact Fp2.canon_mul _ _
  obtain ⟨hwl, -, hdk⟩ := dotK_initialWeights U g _ w hw hts (fun n => (data.getD n Fp2.zero).toK U)
  rw [← hdk, ← hd, (ZK60.B6b.TowerExec.toK_dot U hU w data (by rw [hwl, hdl])).1]
  rfl

end K

/-! ## 2. The batched target and terms -/

/-- What `claimBatch` returns, written out. -/
theorem claimBatch_eq (k width : ℕ) (az : Bool) (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2)
    (tgt : Fp2) (ts : List WTerm) (h : claimBatch k width az groups ws = some (tgt, ts)) :
    tgt = (List.zip (groups.flatMap fun g => g.2.map fun c => (g.1, c)) ws).foldl
        (fun s p => s.add (p.2.mul p.1.2.2)) Fp2.zero ∧
      ts = (List.zip (groups.flatMap fun g => g.2.map fun c => (g.1, c)) ws).flatMap
        fun p => claimTerms p.1.1 p.2 p.1.2.1 := by
  unfold claimBatch at h
  simp only [Option.bind_eq_bind, guard, Option.pure_def] at h
  split_ifs at h
  all_goals first
    | (simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩)
    | (exfalso; simp at h)

section K2

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
include hU

theorem foldl_target_toK : ∀ (ps : List ((ℕ × (List TermJ × Fp2)) × Fp2)) (acc : Fp2), acc.Canon →
    (ps.foldl (fun s p => s.add (p.2.mul p.1.2.2)) acc).toK U =
      acc.toK U + (ps.map fun p => p.2.toK U * p.1.2.2.toK U).sum ∧
    (ps.foldl (fun s p => s.add (p.2.mul p.1.2.2)) acc).Canon
  | [], acc, ha => ⟨by simp, ha⟩
  | p :: ps, acc, ha => by
    obtain ⟨h1, h2⟩ := foldl_target_toK ps (acc.add (p.2.mul p.1.2.2)) (Fp2.canon_add _ _)
    refine ⟨?_, h2⟩
    rw [List.foldl_cons, h1, Fp2.toK_add U _ _ ha (Fp2.canon_mul _ _), Fp2.toK_mul U hU, List.map_cons,
      List.sum_cons]
    ring

omit hU in
theorem sum_flatMap_map {α β : Type} (f : α → List β) (h : β → K) :
    ∀ ps : List α, ((ps.flatMap f).map h).sum = (ps.map fun p => ((f p).map h).sum).sum
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_map f h ps, List.map_cons, List.sum_cons]

/-- **The batched claim is true**: on true claims (every group true at its row base) the batched target is the claim
of the dense initial weights of the batched terms on the data. -/
theorem claimBatch_true (g : Shp) (data : List Fp2) (hdl : data.length = g.rows * g.width) (k width : ℕ) (az : Bool)
    (groups : List (ℕ × List (List TermJ × Fp2))) (ws : List Fp2) (tgt : Fp2) (ts : List WTerm)
    (h : claimBatch k width az groups ws = some (tgt, ts))
    (hT : ∀ gr ∈ groups, TowerClaimsTrue g data gr.1 gr.2) (coeff : List Fp2)
    (hw : ProverTower.initialWeights g ts = some coeff) :
    dot coeff data = tgt ∧ tgt.Canon := by
  obtain ⟨htg, hts⟩ := claimBatch_eq k width az groups ws tgt ts h
  set pairs := List.zip (groups.flatMap fun g => g.2.map fun c => (g.1, c)) ws with hpairs
  obtain ⟨htK, htC⟩ := foldl_target_toK U hU pairs Fp2.zero Fp2.canon_zero
  rw [← htg] at htK htC
  refine ⟨Fp2.toK_injective U hU (ZK60.B6b.TowerExec.toK_dot U hU coeff data ?_).2 htC ?_, htC⟩
  · obtain ⟨hl, -, -⟩ := dotK_initialWeights U g ts coeff hw (fun t ht => by
      rw [hts] at ht
      obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp ht
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
      exact Fp2.canon_mul _ _) (fun _ => 0)
    rw [hl, hdl]
  have htsC : ∀ t ∈ ts, t.2.2.2.2.Canon := by
    intro t ht
    rw [hts] at ht
    obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp ht
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
    exact Fp2.canon_mul _ _
  set y : ℕ → K := fun n => (data.getD n Fp2.zero).toK U with hy
  obtain ⟨hl, -, hdk⟩ := dotK_initialWeights U g ts coeff hw htsC y
  rw [(ZK60.B6b.TowerExec.toK_dot U hU coeff data (by rw [hl, hdl])).1, htK, Fp2.toK_zero U, zero_add]
  have e1 : ∑ i ∈ range coeff.length, (coeff.getD i Fp2.zero).toK U * (data.getD i Fp2.zero).toK U = dotK U coeff y :=
    rfl
  rw [e1, hdk, hts, sum_flatMap_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [claimTerms_sum U hU]
  have hm1 := (List.of_mem_zip hp).1
  obtain ⟨gr, hgr, hc⟩ := List.mem_flatMap.mp hm1
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hc
  rw [← hce]
  dsimp only
  rw [claim_true_K U hU g data hdl gr.1 c (hT gr hgr c hc)]

/-! ## 3. The first rung's sparse weights read as the later form on the dense weights -/

/-- **The first rung's outgoing weights read the later form's claim**: `firstW` (the sparse terms scaled by
`sc·ε·eq(ρ, row)`) and `laterWeights` on the folded dense initial weights `ρ.foldl shrink (padded s coeff)` read the
same value on every cell reading. -/
theorem dotK_firstW_later (s : Shp) (ts : List WTerm) (coeff : List Fp2)
    (hw0 : ProverTower.initialWeights s ts = some coeff) (hts : ∀ t ∈ ts, t.2.2.2.2.Canon)
    (w xs : List Fp2) (sc eps : Fp2) (hw : ∀ x ∈ w, x.Canon) (hxs : xs.length = s.rowVars)
    (hxc : ∀ x ∈ xs, x.Canon) (hrows : s.rows ≤ 2 ^ s.rowVars)
    (hm : s.width + s.pads + (1 + 2 * xs.length) ≤ w.length) (hcw : s.width ≤ w.length) (hsc : sc.Canon)
    (y : ℕ → K) :
    dotK U (firstW s w ts sc eps xs) y = dotK U (laterWeights s w (xs.foldl shrink (padded s coeff)) xs sc eps) y := by
  have hb : ∀ t ∈ ts, t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width := by
    have hall : (ts.all fun t => decide (t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width)) = true := by
      cases hc : (ts.all fun t => decide (t.1 < s.rows ∧ t.2.1 + 2 ^ t.2.2.1 ≤ s.width))
      · exfalso
        unfold ProverTower.initialWeights at hw0
        rw [hc] at hw0
        simp [guard] at hw0
      · rfl
    exact fun t ht => of_decide_eq_true (List.all_eq_true.mp hall t ht)
  obtain ⟨hcl, hcc, -⟩ := dotK_initialWeights U s ts coeff hw0 hts (fun _ => 0)
  obtain ⟨hcfl, -, hcfv⟩ := coeff_padded_toK U hU s coeff xs hxs hcl hrows hcc
  rw [dotK_firstW U hU s w ts sc eps xs hw hm hsc y,
    dotK_laterWeights U hU s w _ xs sc eps hw (by rw [hcfl]; exact hcw) hm hsc y]
  set ρ : ℕ → K := fun j => (xs.getD j Fp2.zero).toK U with hρ
  have hmid : ∑ j ∈ range s.width, ((ts.map (amtF sc eps xs)).map fun m => (termAmt j m).toK U).sum * y j =
      sc.toK U * eps.toK U * dotK U (xs.foldl shrink (padded s coeff)) y := by
    have hd : dotK U (xs.foldl shrink (padded s coeff)) y =
        ∑ i ∈ range s.width, (∑ r ∈ range s.rows, eqP ρ xs.length r * (coeff.getD (r * s.width + i) Fp2.zero).toK U)
          * y i := by
      unfold dotK
      rw [hcfl]
      exact sum_congr rfl fun i hi => by rw [hcfv i (mem_range.mp hi)]
    rw [hd, dense_fold U s ts coeff hw0 hts hb ρ xs.length y]
    have e : ∀ j ∈ range s.width, ((ts.map (amtF sc eps xs)).map fun m => (termAmt j m).toK U).sum * y j =
        (ts.map fun t => sc.toK U * eps.toK U * eqP ρ xs.length t.1 * ((termAmt j t).toK U * y j)).sum := by
      intro j _
      rw [List.map_map, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      show (termAmt j (amtF sc eps xs t)).toK U * y j = _
      rw [termAmt_amtF_toK U hU sc eps xs j t, eqW_eqP U hU xs hxc t.1]
      ring
    rw [sum_congr rfl e]
    have e2 : ∀ L : List WTerm, ∑ j ∈ range s.width,
        (L.map fun t => sc.toK U * eps.toK U * eqP ρ xs.length t.1 * ((termAmt j t).toK U * y j)).sum =
        (L.map fun t => sc.toK U * eps.toK U * eqP ρ xs.length t.1 *
          ∑ j ∈ range s.width, (termAmt j t).toK U * y j).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t L ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [sum_add_distrib, ih, ← mul_sum]
    rw [e2, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [sparse_span U t s.width (hb t ht).2 y]
    ring
  rw [hmid]
  ring

end K2

/-! ## 4. Non-vacuity: a term scaled by two contributes twice -/

theorem termAmt_scale_fixture :
    termAmt 0 (0, 0, 0, none, (Fp2.one.add Fp2.one).mul Fp2.one) = Fp2.one.add Fp2.one := by decide +kernel

/-- Non-vacuity: a term scaled by two contributes twice at its row; failure control: past the term's span
(`j = start + 2 ^ log`) it contributes zero. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := WTerm
  premises t := t = (0, 0, 0, none, (Fp2.one.add Fp2.one).mul Fp2.one)
  honestAccepts t := termAmt 0 t = Fp2.one.add Fp2.one ∧ termAmt (t.2.1 + 2 ^ t.2.2.1) t ≠ Fp2.one.add Fp2.one

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨_, rfl, termAmt_scale_fixture, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.TowerFirstK
