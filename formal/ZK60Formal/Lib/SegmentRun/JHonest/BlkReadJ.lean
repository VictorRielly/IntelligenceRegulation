/-
The block reader bridge, generic part (blocks, item 1 of the J8 lane record, session 15): J's block claim reader
`BlockSources.readLogical` (the uncommitted legacy view of a compact source: data words, then the virtual constant
mask rows) IS the legacy claim reader `Link.claimSem` on any matrix that holds the same word at every index the claim
reads, when the claim is aligned to the matrix's rows and every part shares the head part's column key (the ruled
alignment `JTowerSound.ClaimW.ClaimAl`; `claimW_legW` reads all parts against the head part's key).

* `mapM_some`, `wAt`, `partVal`, `Readable`, **`readLogical_eq`**: a claim whose parts are all readable is read as the
  sum of its parts' values (`coef·Σ_d eq(point, d)·word(offset + d)`).
* `foldl_add_toK`, `partVal_toK`: that sum read in `K`.
* `legW_sumY`, **`claimSem_legW`**: the legacy claim value is `Σ_parts Σ_f Y(f)·legW(f)` over the matrix's flat words,
  and a part's weights collect `coef·Σ_d eq(point, d)·Y(offset + d)`.
* **`readLogical_claimSem`**: the two agree.

Non-vacuity: a one-word source and a one-part claim of log size `0` at offset `0` are read as the word; failure
control: at offset `1` (past the source) the part is not readable and the claim is read as nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimTab
import ZK60Formal.Lib.SegmentRun.JHonest.PlaneTermJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkReadJ

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords legacyWord readLogical)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP eqW_eqP)
open ZK60.Lib.SegmentRun.JTowerSound.LegW (legW PartAl)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (ClaimAl PartWF claimW_legW sum_grid sum_listMap)
open ZK60.B6b.TowerExec (eqW)
open Finset

/-! ## 1. `readLogical` on readable parts -/

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x List.mem_cons_self, mapM_some f g l (fun y hy => h y (List.mem_cons_of_mem x hy))]
    rfl

/-- The word the legacy view reads at `m` (`0` where it reads none). -/
def wAt (g : SourceLayout) (v : SourceWords) (m : ℕ) : Fp := (legacyWord g v m).getD Fp.zero

/-- One part's value as `readLogical` computes it. -/
def partVal (g : SourceLayout) (v : SourceWords) (p : Block.ZPart) : Fp2 :=
  p.coef.mul (ZK60.B6b.TowerExec.dot ((List.range (2 ^ p.logSize)).map (eqW p.point))
    ((List.range (2 ^ p.logSize)).map fun i => Fp2.fromBase (wAt g v (p.offset + i))))

/-- A part `readLogical` reads: its guard holds and the legacy view has a word at every index of its cube. -/
def Readable (g : SourceLayout) (v : SourceWords) (p : Block.ZPart) : Prop :=
  p.logSize < 64 ∧ p.point.length = p.logSize ∧ ∀ i < 2 ^ p.logSize, (legacyWord g v (p.offset + i)).isSome = true

/-- **A claim of readable parts is read as the sum of its parts' values.** -/
theorem readLogical_eq (g : SourceLayout) (v : SourceWords) (z : Block.ZClaim)
    (h : ∀ p ∈ z.parts, Readable g v p) :
    readLogical g v z = some ((z.parts.map (partVal g v)).foldl Fp2.add Fp2.zero) := by
  have hp : ∀ p ∈ z.parts, (do
      guard (p.logSize < 64 ∧ p.point.length = p.logSize)
      let vals ← (List.range (2 ^ p.logSize)).mapM fun i => (legacyWord g v (p.offset + i)).map Fp2.fromBase
      some (p.coef.mul (ZK60.B6b.TowerExec.dot ((List.range (2 ^ p.logSize)).map (eqW p.point)) vals)) :
        Option Fp2) = some (partVal g v p) := by
    intro p hp
    obtain ⟨h64, hlen, hs⟩ := h p hp
    have hvals : (List.range (2 ^ p.logSize)).mapM (fun i => (legacyWord g v (p.offset + i)).map Fp2.fromBase) =
        some ((List.range (2 ^ p.logSize)).map fun i => Fp2.fromBase (wAt g v (p.offset + i))) := by
      refine mapM_some _ _ _ fun i hi => ?_
      have hsi := hs i (List.mem_range.mp hi)
      unfold wAt
      cases hw : legacyWord g v (p.offset + i) with
      | none => rw [hw] at hsi; cases hsi
      | some w => rfl
    have hg : (guard (p.logSize < 64 ∧ p.point.length = p.logSize) : Option Unit) = some () :=
      (ZK60.B6b.TowerExec.guard_some_iff _ ()).mpr ⟨h64, hlen⟩
    rw [hg]
    show (List.range (2 ^ p.logSize)).mapM (fun i => (legacyWord g v (p.offset + i)).map Fp2.fromBase) >>= _ = _
    rw [hvals]
    rfl
  unfold readLogical
  rw [mapM_some _ (partVal g v) z.parts hp]
  rfl

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

theorem foldl_add_toK : ∀ (l : List Fp2) (a : Fp2), a.Canon → (∀ x ∈ l, x.Canon) →
    (l.foldl Fp2.add a).toK U = a.toK U + (l.map (Fp2.toK U)).sum
  | [], a, _, _ => by simp
  | x :: l, a, ha, hl => by
    rw [List.foldl_cons, foldl_add_toK l (a.add x) (Fp2.canon_add _ _) (fun y hy => hl y (List.mem_cons_of_mem x hy)),
      Fp2.toK_add U a x ha (hl x List.mem_cons_self), List.map_cons, List.sum_cons, add_assoc]

include hU in
/-- **A part's value in `K`**: `coef·Σ_d eq(point, d)·word(offset + d)`. -/
theorem partVal_toK (g : SourceLayout) (v : SourceWords) (p : Block.ZPart) (hlen : p.point.length = p.logSize)
    (hpc : ∀ a ∈ p.point, a.Canon) :
    (partVal g v p).toK U = p.coef.toK U * ∑ d ∈ range (2 ^ p.logSize),
      eqP (fun a => (p.point.getD a Fp2.zero).toK U) p.logSize d * algebraMap GF K (wAt g v (p.offset + d)).toGF := by
  unfold partVal
  rw [Fp2.toK_mul U hU, (ZK60.B6b.TowerExec.toK_dot U hU _ _ (by simp)).1]
  simp only [List.length_map, List.length_range]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' := mem_range.mp hd
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd', List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hd']
  simp only [Option.map_some, Option.getD_some]
  rw [eqW_eqP U hU p.point hpc d, hlen, Fp2.toK_fromBase]

/-! ## 2. The legacy claim value on flat words -/

/-- **A part's weights collect** `coef·Σ_d eq(point, d)·Y(offset + d)` over any range holding its cube. -/
theorem legW_sumY (q : ZPart) (M : ℕ) (Yf : ℕ → K) (hM : q.offset + 2 ^ q.logSize ≤ M)
    (hlen : q.point.length = q.logSize) :
    ∑ f ∈ range M, Yf f * legW U q f = q.coef.toK U * ∑ d ∈ range (2 ^ q.logSize),
      eqP (fun a => (q.point.getD a Fp2.zero).toK U) q.logSize d * Yf (q.offset + d) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [sum_range_add, sum_range_add]
  rw [sum_eq_zero (s := range q.offset) fun f hf => by
      unfold legW
      rw [ite_eq_right (by have := mem_range.mp hf; omega), mul_zero],
    sum_eq_zero (s := range e) fun f _ => by
      unfold legW
      rw [ite_eq_right (by omega), mul_zero], zero_add, add_zero, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold legW
  rw [ite_eq_left ⟨by omega, by have := mem_range.mp hd; omega⟩, hlen, Nat.add_sub_cancel_left]
  ring

include hU in
/-- **The legacy claim value on flat words**: for an aligned claim of well-formed parts on a matrix of `R` rows of
`2^N` words, `Σ_parts Σ_f Y(f / 2^N, f mod 2^N)·legW(f)`. -/
theorem claimSem_legW (R N : ℕ) (hN : 0 < N) (Y : ℕ → ℕ → K) (z : Block.ZClaim)
    (hwf : ∀ q ∈ (toZClaim z).parts, PartWF q) (hal : ClaimAl R N (toZClaim z)) :
    Link.claimSem U R N 0 (fun i t => Y i t) z =
      ((toZClaim z).parts.map fun q => ∑ f ∈ range (R * 2 ^ N), Y (f / 2 ^ N) (f % 2 ^ N) * legW U q f).sum := by
  unfold Link.claimSem
  have h1 : ∀ i : Fin R, Link.claimRw U R N z i * ∑ t : Fin (2 ^ N + 0), Y i t * Link.claimCw U R N 0 z t
      = ∑ t ∈ range (2 ^ N), Y i t * ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum := by
    intro i
    rw [mul_sum]
    have e : ∀ t : Fin (2 ^ N + 0), Link.claimRw U R N z i * (Y i t * Link.claimCw U R N 0 z t)
        = (fun t : ℕ => Y i t * ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum) t := by
      intro t
      beta_reduce
      rw [← claimW_legW U hU z R N 0 hN hwf hal i t (lt_of_lt_of_eq t.isLt (Nat.add_zero _))]
      ring
    rw [sum_congr rfl fun t _ => e t]
    exact (Fin.sum_univ_eq_sum_range
      (fun t : ℕ => Y i t * ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum) (2 ^ N + 0)).trans
      (by rw [Nat.add_zero])
  rw [sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => ∑ t ∈ range (2 ^ N), Y i t * ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum) R]
  have e2 : ∀ i ∈ range R, ∑ t ∈ range (2 ^ N), Y i t * ((toZClaim z).parts.map fun q => legW U q (i * 2 ^ N + t)).sum
      = ∑ t ∈ range (2 ^ N), (fun f => Y (f / 2 ^ N) (f % 2 ^ N) *
          ((toZClaim z).parts.map fun q => legW U q f).sum) (i * 2 ^ N + t) := by
    intro i _
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
    beta_reduce
    rw [show (i * 2 ^ N + t) / 2 ^ N = i by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ht', Nat.zero_add],
      show (i * 2 ^ N + t) % 2 ^ N = t by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']]
  rw [sum_congr rfl e2, sum_grid (2 ^ N)
    (fun f => Y (f / 2 ^ N) (f % 2 ^ N) * ((toZClaim z).parts.map fun q => legW U q f).sum) R]
  simp only [mul_comm (Y _ _)]
  rw [← sum_listMap (range (R * 2 ^ N)) (fun q f => legW U q f * Y (f / 2 ^ N) (f % 2 ^ N))]
  refine sum_congr rfl fun f _ => ?_
  rw [← List.sum_map_mul_right]

include hU in
/-- **J's block reader IS the legacy claim reader** on a matrix holding the legacy view's words, for an aligned claim of
well-formed parts inside the matrix. -/
theorem readLogical_claimSem (g : SourceLayout) (v : SourceWords) (R N : ℕ) (hN : 0 < N) (Y : ℕ → ℕ → K)
    (z : Block.ZClaim)
    (hwf : ∀ q ∈ z.parts, q.logSize < 64 ∧ q.point.length = q.logSize ∧ (∀ a ∈ q.point, a.Canon) ∧ q.coef.Canon)
    (hal : ClaimAl R N (toZClaim z))
    (hin : ∀ q ∈ z.parts, q.offset + 2 ^ q.logSize ≤ R * 2 ^ N)
    (hW : ∀ q ∈ z.parts, ∀ d < 2 ^ q.logSize, ∃ w, legacyWord g v (q.offset + d) = some w ∧
      algebraMap GF K w.toGF = Y ((q.offset + d) / 2 ^ N) ((q.offset + d) % 2 ^ N)) :
    ((readLogical g v z).getD Fp2.zero).toK U = Link.claimSem U R N 0 (fun i t => Y i t) z := by
  have hR : ∀ p ∈ z.parts, Readable g v p := by
    intro p hp
    obtain ⟨h64, hlen, -, -⟩ := hwf p hp
    refine ⟨h64, hlen, fun i hi => ?_⟩
    obtain ⟨w, hw, -⟩ := hW p hp i hi
    rw [hw]
    rfl
  have hwf' : ∀ q ∈ (toZClaim z).parts, PartWF q := by
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, hlen, hpc, hcc⟩ := hwf q0 hq0
    exact ⟨hcc, hpc, Or.inr hlen⟩
  rw [readLogical_eq g v z hR, Option.getD_some,
    foldl_add_toK U _ Fp2.zero Fp2.canon_zero (fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact Fp2.canon_mul _ _),
    Fp2.toK_zero, zero_add, claimSem_legW U hU R N hN Y z hwf' hal]
  show _ = ((z.parts.map toZPart).map _).sum
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨-, hlen, hpc, -⟩ := hwf p hp
  show (partVal g v p).toK U = ∑ f ∈ range (R * 2 ^ N), Y (f / 2 ^ N) (f % 2 ^ N) * legW U (toZPart p) f
  rw [partVal_toK U hU g v p hlen hpc,
    legW_sumY U (toZPart p) (R * 2 ^ N) (fun f => Y (f / 2 ^ N) (f % 2 ^ N)) (hin p hp) hlen]
  show p.coef.toK U * _ = p.coef.toK U * _
  congr 1
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨w, hw, hY⟩ := hW p hp d (mem_range.mp hd)
  show _ * algebraMap GF K (wAt g v (p.offset + d)).toGF = _ * Y ((p.offset + d) / 2 ^ N) ((p.offset + d) % 2 ^ N)
  rw [← hY]
  unfold wAt
  rw [hw]
  rfl

end K

/-! ## Non-vacuity -/

/-- A one-word source. -/
def fxSrcR : SourceWords := ⟨[Fp.new 5], [], []⟩

/-- A one-part claim of log size `0` at offset `o`. -/
def fxClaim (o : ℕ) : Block.ZClaim := ⟨[⟨o, 0, Fp2.one, []⟩], Fp2.zero⟩

/-- The layout of the one-word source (one data row of one word). -/
def fxLay : SourceLayout := ⟨0, 1, 0, 1⟩

/-- Witness: the part at offset `0` is readable and the claim is read; failure control: at offset `1` the claim is read
as nothing. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises o := o = 0
  honestAccepts o := (readLogical fxLay fxSrcR (fxClaim o)).isSome = true ∧
    (readLogical fxLay fxSrcR (fxClaim 1)).isNone = true

set_option maxRecDepth 8192 in
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, by decide +kernel, by decide +kernel⟩

end ZK60.Lib.SegmentRun.JHonest.BlkReadJ
