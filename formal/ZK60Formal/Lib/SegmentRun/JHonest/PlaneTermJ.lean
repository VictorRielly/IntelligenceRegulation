/-
The plane bridge for a selected slot (item 1 of the J8 lane record, session 12): J's selected private word, the
masked terminal `OwnedSlot.terminalFor` of the source plane with the consumed J pair as its own-round mask word, IS the
legacy claim reader's value of the same table on a boundary matrix whose data rows hold the plane and whose two mask
rows are constant at the pair's limbs.

* `terminalExtend_toK`, `foldl_ext0_toK`, `oneMinusProd_toK`, `maskCoef_toK`, `value_toK`: the terminal value read in
  `K` is `eval·Π(1 − e) + pair·maskCoef`.
* `evalFold_toK`, `evalPlaneTable_single`: the plane evaluation is `Σ_i eq(point, i)·plane_i` (MSB first, `eqP`).
* `claimSem_single`: the legacy `claimSem` of a one-slice table (offset `0`, coefficient `1`, `a + c` variables on rows
  of `2^c` columns) with its two mask rows.
* `terminal_claimSem`: the two agree when the matrix's data rows are the plane and its mask rows are the pair's limbs.
* `patchSelected_eq`: J's patched private words ARE the legacy private words of a reader that agrees off the selected
  table and reads the selected table as above.
* `standalone_maskArith_of_eq`: a standalone slot's `SlotMaskArith` from the legacy per-slot facts, given that J's slot
  polynomial is a legacy `slotPolyK`.

Non-vacuity: the `(1 − e)` product of the empty list is `1`; failure fixture: at `e = 1` it is `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.LoopArithJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.ClaimW
import ZK60Formal.BlockDefineClaim

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.PlaneTermJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (eqP eqW_eqP)
open ZK60.Lib.SegmentRun.JTowerSound.DySplit (eqP_split)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimW (sum_eqP)
open ZK60.B6b (bitW)
open ZK60.B6b.TowerExec (eqW)
open Finset

/-! ## 1. The terminal value in `K` -/

section Term

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- `Π (1 − e)` in `K`. -/
noncomputable def omK (l : List Fp2) : K := (l.map fun e => 1 - e.toK U).prod

theorem omK_cons (e : Fp2) (l : List Fp2) : omK U (e :: l) = (1 - e.toK U) * omK U l := by
  simp only [omK, List.map_cons, List.prod_cons]

theorem omK_append (l₁ l₂ : List Fp2) : omK U (l₁ ++ l₂) = omK U l₁ * omK U l₂ := by
  simp only [omK, List.map_append, List.prod_append]

include hU in
theorem terminalExtend_toK (v m e : Fp2) (hv : v.Canon) (hm : m.Canon) :
    (terminalExtend v m e).toK U = v.toK U * (1 - e.toK U) + e.toK U * m.toK U := by
  unfold terminalExtend
  rw [Fp2.toK_add U _ _ hv (Fp2.canon_mul _ _), Fp2.toK_mul U hU, Fp2.toK_sub U _ _ hm hv]
  ring

include hU in
theorem foldl_ext0_toK : ∀ (l : List Fp2) (v : Fp2), v.Canon →
    (l.foldl (fun v e => terminalExtend v Fp2.zero e) v).toK U = v.toK U * omK U l ∧
      (l.foldl (fun v e => terminalExtend v Fp2.zero e) v).Canon
  | [], v, hv => by simp [omK, hv]
  | e :: l, v, hv => by
    have h1 := terminalExtend_toK U hU v Fp2.zero e hv Fp2.canon_zero
    have hc : (terminalExtend v Fp2.zero e).Canon := Fp2.canon_add _ _
    obtain ⟨ih1, ih2⟩ := foldl_ext0_toK l _ hc
    refine ⟨?_, ih2⟩
    rw [List.foldl_cons, ih1, h1, Fp2.toK_zero, omK_cons]
    ring

include hU in
theorem foldl_om_toK : ∀ (l : List Fp2) (a : Fp2), (∀ e ∈ l, e.Canon) →
    (l.foldl (fun a e => a.mul (Fp2.one.sub e)) a).toK U = a.toK U * omK U l
  | [], a, _ => by simp [omK]
  | e :: l, a, hl => by
    rw [List.foldl_cons, foldl_om_toK l _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)), Fp2.toK_mul U hU,
      Fp2.toK_sub U _ _ Fp2.canon_one (hl e List.mem_cons_self), Fp2.toK_one, omK_cons]
    ring

include hU in
theorem oneMinusProd_toK (es : List Fp2) (h : ∀ e ∈ es, e.Canon) :
    (Block.oneMinusProd es).toK U = omK U es := by
  unfold Block.oneMinusProd
  rw [foldl_om_toK U hU es _ h, Fp2.toK_one, one_mul]

include hU in
theorem maskCoef_toK (es : List Fp2) (r : ℕ) (h : ∀ e ∈ es, e.Canon) :
    (Block.maskCoef es r).toK U = (es.getD r Fp2.zero).toK U * omK U (es.drop (r + 1)) := by
  unfold Block.maskCoef
  exact foldl_om_toK U hU _ _ (fun x hx => h x (List.mem_of_mem_drop hx))

include hU in
/-- **The terminal value in `K`.** -/
theorem value_toK (T : SelectedTerminal) (pair : Fp2) (hev : T.eval.Canon) (hp : pair.Canon) :
    (T.value pair).toK U = T.eval.toK U * omK U T.before * ((1 - T.own.toK U) * omK U T.after) +
      pair.toK U * (T.own.toK U * omK U T.after) ∧ (T.value pair).Canon := by
  unfold SelectedTerminal.value
  obtain ⟨hb1, hb2⟩ := foldl_ext0_toK U hU T.before T.eval hev
  have hc : (terminalExtend (T.before.foldl (fun v e => terminalExtend v Fp2.zero e) T.eval) pair T.own).Canon :=
    Fp2.canon_add _ _
  obtain ⟨ha1, ha2⟩ := foldl_ext0_toK U hU T.after _ hc
  refine ⟨?_, ha2⟩
  dsimp only
  rw [ha1, terminalExtend_toK U hU _ _ _ hb2 hp, hb1]
  ring

/-- A successful `terminalFor` splits the extension challenges at the table's own round. -/
theorem terminalFor_some (plane : List Fp) (p : Priv) (rho es : List Fp2) (T : SelectedTerminal)
    (h : OwnedSlot.terminalFor plane p rho es = some T) :
    ∃ e, es[p.extRound]? = some e ∧ T.before = es.take p.extRound ∧ T.own = e ∧
      T.after = es.drop (p.extRound + 1) ∧ OwnedSlot.evalPlaneTable plane p (claimPoint p rho) = some T.eval := by
  unfold OwnedSlot.terminalFor at h
  cases he : es[p.extRound]? with
  | none => simp [he] at h
  | some e =>
    cases hv : OwnedSlot.evalPlaneTable plane p (claimPoint p rho) with
    | none => simp [he, hv] at h
    | some ev =>
      simp only [he, hv, Option.bind_eq_bind] at h
      dsimp only [Option.bind] at h
      obtain rfl := Option.some.inj h
      exact ⟨e, rfl, rfl, rfl, rfl, rfl⟩

include hU in
/-- **The terminal value is `eval·Π(1 − e) + pair·maskCoef`** at canonical challenges and pair. -/
theorem terminal_value_toK (plane : List Fp) (p : Priv) (rho es : List Fp2) (T : SelectedTerminal) (pair : Fp2)
    (h : OwnedSlot.terminalFor plane p rho es = some T) (hes : ∀ e ∈ es, e.Canon) (hev : T.eval.Canon)
    (hp : pair.Canon) :
    (T.value pair).toK U = T.eval.toK U * (Block.oneMinusProd es).toK U +
      pair.toK U * (Block.maskCoef es p.extRound).toK U ∧ (T.value pair).Canon := by
  obtain ⟨e, he, hb, ho, ha, -⟩ := terminalFor_some plane p rho es T h
  obtain ⟨h1, h2⟩ := value_toK U hU T pair hev hp
  refine ⟨?_, h2⟩
  have hsplit : es = es.take p.extRound ++ e :: es.drop (p.extRound + 1) := by
    have hlt : p.extRound < es.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at he
      cases he
    have hge : es[p.extRound] = e := by
      rw [List.getElem?_eq_getElem hlt] at he
      exact Option.some.inj he
    conv_lhs => rw [← List.take_append_drop p.extRound es]
    rw [List.drop_eq_getElem_cons hlt, hge]
  have hgd : es.getD p.extRound Fp2.zero = e := by
    rw [List.getD_eq_getElem?_getD, he, Option.getD_some]
  have homK : omK U es = omK U (es.take p.extRound) * ((1 - e.toK U) * omK U (es.drop (p.extRound + 1))) := by
    conv_lhs => rw [hsplit]
    rw [omK_append, omK_cons]
  rw [h1, oneMinusProd_toK U hU es hes, maskCoef_toK U hU es _ hes, hgd, hb, ho, ha, homK]
  ring

end Term

/-! ## 2. The plane evaluation in `K` -/

section Eval

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
/-- **The plane fold is `Σ eq(point, i)·word_i`.** -/
theorem evalFold_toK (point : List Fp2) (hp : ∀ a ∈ point, a.Canon) :
    ∀ (L : List Fp) (k : ℕ) (acc : Fp2), acc.Canon →
      ((L.zipIdx k).foldl (fun acc (word, i) => acc.add ((eqW point i).mul (Fp2.fromBase word))) acc).toK U =
        acc.toK U + ∑ j ∈ range L.length, eqP (fun j => (point.getD j Fp2.zero).toK U) point.length (k + j) *
          algebraMap GF K (L.getD j Fp.zero).toGF ∧
      ((L.zipIdx k).foldl (fun acc (word, i) => acc.add ((eqW point i).mul (Fp2.fromBase word))) acc).Canon
  | [], _, acc, hacc => by simp [hacc]
  | w :: L, k, acc, hacc => by
    rw [List.zipIdx_cons, List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := evalFold_toK point hp L (k + 1) _ (Fp2.canon_add _ _)
    refine ⟨?_, ih2⟩
    rw [ih1, Fp2.toK_add U _ _ hacc (Fp2.canon_mul _ _), Fp2.toK_mul U hU, Fp2.toK_fromBase, eqW_eqP U hU point hp,
      List.length_cons, sum_range_succ', List.getD_cons_zero, Nat.add_zero]
    have e : ∀ j ∈ range L.length,
        eqP (fun j => (point.getD j Fp2.zero).toK U) point.length (k + 1 + j) *
          algebraMap GF K (L.getD j Fp.zero).toGF =
        eqP (fun j => (point.getD j Fp2.zero).toK U) point.length (k + (j + 1)) *
          algebraMap GF K ((w :: L).getD (j + 1) Fp.zero).toGF := by
      intro j _
      rw [List.getD_cons_succ, show k + 1 + j = k + (j + 1) by omega]
    rw [sum_congr rfl e]
    ring

include hU in
/-- **A one-slice table (offset `0`, coefficient `1`) on a long enough plane** evaluates to `Σ_{i<2^log} eq·plane_i`. -/
theorem evalPlaneTable_single (plane : List Fp) (p : Priv) (point : List Fp2) (hsl : p.slices = [(0, Fp2.one)])
    (hpl : point.length = p.log) (hfit : 2 ^ p.log ≤ plane.length) (hp : ∀ a ∈ point, a.Canon) :
    ∃ ev, OwnedSlot.evalPlaneTable plane p point = some ev ∧ ev.Canon ∧
      ev.toK U = ∑ i ∈ range (2 ^ p.log), eqP (fun j => (point.getD j Fp2.zero).toK U) p.log i *
        algebraMap GF K (plane.getD i Fp.zero).toGF := by
  have hc : (point.length ≠ p.log || !(p.slices.all (fun s => decide (s.1 + 2 ^ p.log ≤ plane.length)))) = false := by
    rw [hsl]
    simp [hpl, hfit]
  refine ⟨Fp2.zero.add (Fp2.one.mul ((((plane.drop 0).take (2 ^ p.log)).zipIdx).foldl
    (fun acc (word, i) => acc.add ((eqW point i).mul (Fp2.fromBase word))) Fp2.zero)), ?_, Fp2.canon_add _ _, ?_⟩
  · unfold OwnedSlot.evalPlaneTable
    rw [if_neg (by rw [hc]; exact Bool.false_ne_true), hsl]
    rfl
  · obtain ⟨h1, h2⟩ := evalFold_toK U hU point hp ((plane.drop 0).take (2 ^ p.log)) 0 Fp2.zero Fp2.canon_zero
    rw [Fp2.toK_add U _ _ Fp2.canon_zero (Fp2.canon_mul _ _), Fp2.toK_zero, zero_add, Fp2.toK_mul U hU, Fp2.toK_one,
      one_mul, h1, Fp2.toK_zero, zero_add, List.drop_zero, List.length_take, Nat.min_eq_left hfit, hpl]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (mem_range.mp hi)]

end Eval

/-! ## 3. Sums -/

section Sums

variable {K : Type} [Field K]

theorem sum_range_mul (f : ℕ → K) (m : ℕ) : ∀ n, ∑ i ∈ range (n * m), f i = ∑ r ∈ range n, ∑ t ∈ range m, f (r * m + t)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, sum_range_add, sum_range_mul f m n, sum_range_succ]

theorem sum_ind_lt (f : ℕ → K) (n R : ℕ) (h : n ≤ R) :
    ∑ i ∈ range R, (if i < n then f i else 0) = ∑ i ∈ range n, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have e2 : ∑ x ∈ range d, (if n + x < n then f (n + x) else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg (by omega)
  rw [e2, add_zero]
  exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)

theorem sum_ind_eq (f : ℕ → K) (m R : ℕ) (h : m < R) :
    ∑ i ∈ range R, (if i = m then f i else 0) = f m := by
  rw [sum_ite_eq' (range R) m f, if_pos (mem_range.mpr h)]

theorem finsum_lt (f g : ℕ → K) (k : K) (n R : ℕ) (h : n ≤ R) :
    ∑ i : Fin R, k * (if (i : ℕ) < n then f i else 0) * g i = k * ∑ i ∈ range n, f i * g i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => k * (if i < n then f i else 0) * g i) R, mul_sum,
    ← sum_ind_lt (fun i => k * (f i * g i)) n R h]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem finsum_eq (g : ℕ → K) (k : K) (m R : ℕ) (h : m < R) :
    ∑ i : Fin R, k * (if (i : ℕ) = m then 1 else 0) * g i = k * g m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => k * (if i = m then 1 else 0) * g i) R,
    ← sum_ind_eq (fun i => k * g i) m R h]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- `eqPoly` at the MSB-first bits of `r` is `eqP`. -/
theorem eqPoly_bitsK_eqP (ρ : ℕ → K) (k r : ℕ) :
    ZK60.Sound.eqPoly (fun j : Fin k => ρ j) (bitsK k r) = eqP ρ k r := by
  unfold ZK60.Sound.eqPoly bitsK eqP
  rw [← Fin.prod_univ_eq_prod_range (fun j => bitW (ρ j) (decide (r / 2 ^ (k - j - 1) % 2 = 1))) k]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold msbBits bitW ZK60.Sound.bit
  rw [show k - 1 - (j : ℕ) = k - j - 1 by omega]
  by_cases hb : r / 2 ^ (k - j - 1) % 2 = 1
  · simp [hb]
  · simp [hb]

end Sums

/-! ## 4. The legacy claim of a one-slice table with two mask rows -/

section Claim

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

theorem partRowK_data (a c : ℕ) (pt : ℕ → K) (i : ℕ) :
    partRowK c 0 (a + c) pt i = if i < 2 ^ a then eqP pt a i else 0 := by
  unfold partRowK
  rw [if_pos (Nat.le_add_left c a), Nat.zero_div, Nat.zero_add, Nat.sub_zero, eqPoly_bitsK_eqP,
    Nat.add_sub_cancel]
  by_cases h : i < 2 ^ a
  · rw [if_pos ⟨Nat.zero_le i, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]

theorem partRowK_mask (c m : ℕ) (pt : ℕ → K) (i : ℕ) :
    partRowK c (m * 2 ^ c + 0) c pt i = if i = m then 1 else 0 := by
  unfold partRowK
  rw [if_pos le_rfl, Nat.add_zero, Nat.mul_div_cancel _ (Nat.two_pow_pos c), Nat.sub_self, pow_zero,
    eqPoly_bitsK_eqP]
  by_cases h : i = m
  · rw [if_pos ⟨h.ge, by omega⟩, if_pos h]
    simp [eqP]
  · rw [if_neg (fun h' => h (by omega)), if_neg h]

theorem keyColK_data (a c : ℕ) (pt : ℕ → K) (t : ℕ) :
    keyColK c 0 (a + c) pt t = eqP (fun j => pt (a + j)) c t := by
  unfold keyColK
  rw [if_pos (Nat.le_add_left c a), Nat.add_sub_cancel]
  exact eqPoly_bitsK_eqP (fun j => pt (a + j)) c t

theorem fp2U_toK_PT : Block.fp2U.toK U = U := by
  simp [Fp2.toK, Block.fp2U, ZK60.Hiding.fp2, Fp.zero, Fp.one, Fp.toGF]

include hU in
/-- **The legacy claim value of a one-slice table** with its two mask rows, on a matrix `Y`. -/
theorem claimSem_single (R a c m : ℕ) (Y : ℕ → ℕ → K) (Pb : BlockParams) (p : Priv)
    (hsl : p.slices = [(0, Fp2.one)]) (hlog : p.log = a + c) (hrow : rowLog Pb p.cm = c) (hm : p.maskRow = m)
    (hc : 0 < c) (ha : 2 ^ a ≤ m) (hR : m + 1 < R)
    (point : List Fp2) (hpl : point.length = a + c) (hpc : ∀ x ∈ point, x.Canon) (cd cm : Fp2) :
    ZK60.Exec.Link.claimSem U R c 0 (fun i t => Y i t) (buildClaim Pb p point cd cm Fp2.zero) =
      cd.toK U * ∑ r ∈ range (2 ^ a), eqP (fun j => (point.getD j Fp2.zero).toK U) a r *
          ∑ t ∈ range (2 ^ c), Y r t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t +
        cm.toK U * (∑ t ∈ range (2 ^ c), Y m t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t +
          U * ∑ t ∈ range (2 ^ c), Y (m + 1) t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t) := by
  let b0 : Block.ZPart := ⟨0, a + c, Fp2.one.mul cd, point⟩
  let b1 : Block.ZPart := ⟨m * 2 ^ c + 0, c, cm.mul Fp2.one, point.drop a⟩
  let b2 : Block.ZPart := ⟨(m + 1) * 2 ^ c + 0, c, cm.mul Block.fp2U, point.drop a⟩
  have hz : (buildClaim Pb p point cd cm Fp2.zero).parts = [b0, b1, b2] := by
    unfold buildClaim
    simp only [hsl, hlog, hrow, hm, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have h1 : min (a + c) c = c := Nat.min_eq_right (Nat.le_add_left c a)
    have h2 : ¬ (a + c < c) := by omega
    rw [h1, if_neg h2, Nat.add_sub_cancel]
  have hdl : (point.drop a).length = c := by simp [hpl]
  have hdc : ∀ x ∈ point.drop a, x.Canon := fun x hx => hpc x (List.mem_of_mem_drop hx)
  have hok : ∀ b ∈ (buildClaim Pb p point cd cm Fp2.zero).parts, PartOK b := by
    rw [hz]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨show 0 < a + c by omega, hpl, hpc, Fp2.canon_mul _ _⟩
    · exact ⟨hc, hdl, hdc, Fp2.canon_mul _ _⟩
    · exact ⟨hc, hdl, hdc, Fp2.canon_mul _ _⟩
  have hcol : ∀ i : ℕ, ∑ t : Fin (2 ^ c + 0), Y i t * (if (t : ℕ) < 2 ^ c then
      keyColK c 0 (a + c) (fun j => (point.getD j Fp2.zero).toK U) t else 0) =
      ∑ t ∈ range (2 ^ c), Y i t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t := by
    intro i
    rw [Fin.sum_univ_eq_sum_range (fun t => Y i t * (if t < 2 ^ c then
      keyColK c 0 (a + c) (fun j => (point.getD j Fp2.zero).toK U) t else 0)) (2 ^ c + 0), Nat.add_zero]
    refine sum_congr rfl fun t ht => ?_
    rw [if_pos (mem_range.mp ht), keyColK_data]
  have hle : 2 ^ a ≤ R := by omega
  rw [claimSem_parts U hU R c 0 (fun i t => Y i t) hc _ b0 [b1, b2] hz hok, hz]
  unfold claimK
  simp only [b0, b1, b2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partK, partRowK_data, partRowK_mask, hcol,
    Fp2.toK_mul U hU, Fp2.toK_one, fp2U_toK_PT, one_mul, mul_one]
  simp only [add_mul, sum_add_distrib, add_zero]
  rw [finsum_lt (fun i => eqP (fun j => (point.getD j Fp2.zero).toK U) a i)
      (fun i => ∑ t ∈ range (2 ^ c), Y i t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t) _ (2 ^ a) R hle,
    finsum_eq (fun i => ∑ t ∈ range (2 ^ c), Y i t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t) _ m R
      (by omega),
    finsum_eq (fun i => ∑ t ∈ range (2 ^ c), Y i t * eqP (fun j => (point.getD (a + j) Fp2.zero).toK U) c t) _ (m + 1)
      R hR]
  ring

include hU in
/-- **J's selected terminal IS the legacy claim value** on a matrix whose data rows hold the plane (row `r`, column
`t` is word `r·2^c + t`) and whose two mask rows hold the pair's limbs. -/
theorem terminal_claimSem (R a c m : ℕ) (Y : ℕ → ℕ → K) (Pb : BlockParams) (p : Priv)
    (hsl : p.slices = [(0, Fp2.one)]) (hlog : p.log = a + c) (hrow : rowLog Pb p.cm = c) (hm : p.maskRow = m)
    (hc : 0 < c) (ha : 2 ^ a ≤ m) (hR : m + 1 < R)
    (plane : List Fp) (hfit : 2 ^ (a + c) ≤ plane.length) (pair : Fp2) (hpair : pair.Canon)
    (rho es : List Fp2) (hes : ∀ e ∈ es, e.Canon) (hext : p.extRound < es.length)
    (hpl : (claimPoint p rho).length = a + c) (hpc : ∀ x ∈ claimPoint p rho, x.Canon)
    (hY : ∀ r < 2 ^ a, ∀ t < 2 ^ c, Y r t = algebraMap GF K (plane.getD (r * 2 ^ c + t) Fp.zero).toGF)
    (hY0 : ∀ t < 2 ^ c, Y m t = algebraMap GF K pair.c0.toGF)
    (hY1 : ∀ t < 2 ^ c, Y (m + 1) t = algebraMap GF K pair.c1.toGF) :
    ∃ T, OwnedSlot.terminalFor plane p rho es = some T ∧ (T.value pair).Canon ∧
      ZK60.Exec.Link.claimSem U R c 0 (fun i t => Y i t) (buildClaim Pb p (claimPoint p rho) (Block.oneMinusProd es)
        (Block.maskCoef es p.extRound) Fp2.zero) = (T.value pair).toK U := by
  obtain ⟨ev, hev, hevc, hevK⟩ := evalPlaneTable_single U hU plane p (claimPoint p rho) hsl (by rw [hpl, hlog])
    (by rw [hlog]; exact hfit) hpc
  have he : es[p.extRound]? = some es[p.extRound] := List.getElem?_eq_getElem hext
  let T : SelectedTerminal := ⟨p.slices.map (fun s => (s.1, Blk.w2 s.2)), p.log, (claimPoint p rho).map Blk.w2,
    es.take p.extRound, es[p.extRound], es.drop (p.extRound + 1), ev⟩
  have hT : OwnedSlot.terminalFor plane p rho es = some T := by
    unfold OwnedSlot.terminalFor
    simp only [he, hev, Option.bind_eq_bind]
    rfl
  obtain ⟨hv, hvc⟩ := terminal_value_toK U hU plane p rho es T pair hT hes hevc hpair
  refine ⟨T, hT, hvc, ?_⟩
  have hS : ∑ i ∈ range (2 ^ (a + c)), eqP (fun j => ((claimPoint p rho).getD j Fp2.zero).toK U) (a + c) i *
      algebraMap GF K (plane.getD i Fp.zero).toGF =
      ∑ r ∈ range (2 ^ a), eqP (fun j => ((claimPoint p rho).getD j Fp2.zero).toK U) a r *
        ∑ t ∈ range (2 ^ c), Y r t * eqP (fun j => ((claimPoint p rho).getD (a + j) Fp2.zero).toK U) c t := by
    rw [pow_add, sum_range_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [eqP_split _ a c r t (mem_range.mp ht), hY r (mem_range.mp hr) t (mem_range.mp ht)]
    ring
  have hM : ∀ (row : ℕ) (w : GF), (∀ t < 2 ^ c, Y row t = algebraMap GF K w) →
      ∑ t ∈ range (2 ^ c), Y row t * eqP (fun j => ((claimPoint p rho).getD (a + j) Fp2.zero).toK U) c t =
        algebraMap GF K w := by
    intro row w hw
    rw [sum_congr rfl (fun t ht => by rw [hw t (mem_range.mp ht)]), ← mul_sum, sum_eqP, mul_one]
  have hpK : pair.toK U = algebraMap GF K pair.c0.toGF + U * algebraMap GF K pair.c1.toGF := rfl
  rw [hv, claimSem_single U hU R a c m Y Pb p hsl hlog hrow hm hc ha hR _ hpl hpc, hevK, hlog, hS, hM m _ hY0,
    hM (m + 1) _ hY1, hpK]
  ring

end Claim

/-! ## 5. J's patched private words are a legacy reader's -/

section Patch

open ZK60.HonestClassify (ofK)
open ZK60.ProtocolClassify (stgPrivVals shdP_K shdP_U shdP_hbij)

/-- The private tables on a lane. -/
def lanePriv (lane : Lane) : Tab → Bool
  | .priv q => decide (Blk.ioLane q.cm = some lane)
  | _ => false

theorem selectedPrivate_ge (lane : Lane) : ∀ (tabs : List Tab) (i idx : ℕ) (p : Priv),
    OwnedSlot.selectedPrivate lane i tabs = some (idx, p) → i ≤ idx
  | [], _, _, _, h => by simp [OwnedSlot.selectedPrivate] at h
  | .priv q :: rest, i, idx, p, h => by
    simp only [OwnedSlot.selectedPrivate] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1.le
    · exact (Nat.le_succ i).trans (selectedPrivate_ge lane rest (i + 1) idx p h)
  | .eq _ _ :: rest, i, idx, p, h => selectedPrivate_ge lane rest i idx p h
  | .pub _ :: rest, i, idx, p, h => selectedPrivate_ge lane rest i idx p h

theorem set_stgPrivVals (P : BlockParams) (lane : Lane) (cs₁ cs₂ : Block.Cm → Block.ZClaim → shdP_K)
    (rho es : List Fp2) (p : Priv) (w : Fp2)
    (hval : ofK shdP_U shdP_hbij (cs₂ p.cm (buildClaim P p (claimPoint p rho) (Block.oneMinusProd es)
      (Block.maskCoef es p.extRound) Fp2.zero)) = w) :
    ∀ (tabs : List Tab) (i idx : ℕ), OwnedSlot.selectedPrivate lane i tabs = some (idx, p) →
      tabs.filter (lanePriv lane) = [.priv p] →
      (∀ q, Tab.priv q ∈ tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, cs₁ q.cm z = cs₂ q.cm z) →
      (stgPrivVals shdP_U shdP_hbij P cs₁ rho es tabs).set (idx - i) w =
        stgPrivVals shdP_U shdP_hbij P cs₂ rho es tabs
  | [], _, _, h, _, _ => by simp [OwnedSlot.selectedPrivate] at h
  | .priv q :: rest, i, idx, hs, hf, hag => by
    simp only [OwnedSlot.selectedPrivate] at hs
    by_cases hq : Blk.ioLane q.cm = some lane
    · rw [if_pos hq] at hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hf' : rest.filter (lanePriv lane) = [] := by
        simpa [List.filter_cons, lanePriv, hq] using hf
      rw [List.filter_eq_nil_iff] at hf'
      simp only [stgPrivVals, Nat.sub_self, List.set_cons_zero, hval]
      congr 1
      refine LoopArithJ.stgPrivVals_congr P cs₁ cs₂ rho es rest (fun q' hq' z => hag q'
        (List.mem_cons_of_mem _ hq') ?_ z)
      have := hf' _ hq'
      simpa [lanePriv] using this
    · rw [if_neg hq] at hs
      have hge := selectedPrivate_ge lane rest (i + 1) idx p hs
      have hf' : rest.filter (lanePriv lane) = [.priv p] := by
        simpa [List.filter_cons, lanePriv, hq] using hf
      have ih := set_stgPrivVals P lane cs₁ cs₂ rho es p w hval rest (i + 1) idx hs hf'
        (fun q' hq' => hag q' (List.mem_cons_of_mem _ hq'))
      simp only [stgPrivVals]
      rw [show idx - i = idx - (i + 1) + 1 by omega, List.set_cons_succ, ih,
        hag q List.mem_cons_self hq]
  | .eq a b :: rest, i, idx, hs, hf, hag => by
    simp only [stgPrivVals]
    exact set_stgPrivVals P lane cs₁ cs₂ rho es p w hval rest i idx hs (by simpa [List.filter_cons, lanePriv] using hf)
      (fun q' hq' => hag q' (List.mem_cons_of_mem _ hq'))
  | .pub v :: rest, i, idx, hs, hf, hag => by
    simp only [stgPrivVals]
    exact set_stgPrivVals P lane cs₁ cs₂ rho es p w hval rest i idx hs (by simpa [List.filter_cons, lanePriv] using hf)
      (fun q' hq' => hag q' (List.mem_cons_of_mem _ hq'))

/-- **J's patched private words ARE the legacy words** of a reader `cs₂` that agrees with J's reader `cs₁` off the
selected lane and reads the selected table as J's terminal. -/
theorem patchSelected_eq (P : BlockParams) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab)
    (rho es : List Fp2) (cs₁ cs₂ : Block.Cm → Block.ZClaim → shdP_K) (idx : ℕ) (p : Priv) (T : SelectedTerminal)
    (hs : OwnedSlot.selectedPrivate lane 0 tabs = some (idx, p))
    (hT : OwnedSlot.terminalFor (plane lane) p rho es = some T)
    (hf : tabs.filter (lanePriv lane) = [.priv p])
    (hag : ∀ q, Tab.priv q ∈ tabs → Blk.ioLane q.cm ≠ some lane → ∀ z, cs₁ q.cm z = cs₂ q.cm z)
    (hval : ofK shdP_U shdP_hbij (cs₂ p.cm (buildClaim P p (claimPoint p rho) (Block.oneMinusProd es)
      (Block.maskCoef es p.extRound) Fp2.zero)) = T.value pair) :
    ConcreteSlots.patchSelected (some lane) plane pair tabs rho es (stgPrivVals shdP_U shdP_hbij P cs₁ rho es tabs) =
      stgPrivVals shdP_U shdP_hbij P cs₂ rho es tabs := by
  have h := set_stgPrivVals P lane cs₁ cs₂ rho es p _ hval tabs 0 idx hs hf hag
  rw [Nat.sub_zero] at h
  unfold ConcreteSlots.patchSelected
  simp only [hs, hT]
  exact h

end Patch

/-! ## 6. A standalone slot's `SlotMaskArith` from a legacy polynomial -/

section Standalone

open ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

variable (Pb : BlockParams) (elog : ℕ → ℕ) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **A standalone slot's `SlotMaskArith`** when J's slot polynomial IS a legacy `slotPolyK` with the legacy facts. -/
theorem standalone_maskArith_of_eq (cs : Block.Cm → Block.ZClaim → shdP_K) (s : ℕ) (hist : Hist) (acc : Acc)
    (df : SlotDef) (c : Fp2) (hk : (atLog Pb (elog s)).kind s = .standalone) (hd1 : 1 ≤ slotD Pb s)
    (hpe : ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) (assign hist) (select s) plane pair s
      df = slotPolyK Pb elog cs s df)
    (hleg : IndDegLE (slotD Pb s) (slotPolyK Pb elog cs s df) ∧ cubeSum (slotPolyK Pb elog cs s df) = 0 ∧
      df.hosted = [] ∧ ∀ vals, (df.poly vals).Canon) :
    SlotMaskArith (atLog Pb (elog s)) assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  obtain ⟨hdeg, hz, hh, hcan⟩ := hleg
  have hjF : jF shdP_U shdP_hbij (atLog Pb (elog s)) assign select plane (mkMTable S a bRe bIm uRe uIm salts) pair s
      hist df c = fun x => slotPolyK Pb elog cs s df x +
        c.toK shdP_U * jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s x := by
    unfold jF
    rw [hpe]
    rfl
  refine ⟨?_, ?_, hcan, ?_⟩
  · rw [hjF]
    exact IndDegLE.add_smul hdeg (ZK60.Exec.Link.maskPoly_indDeg _ s _ _ hd1) _
  · intro claimed hcl
    rw [hh] at hcl
    simp only [hostedSum, Except.ok.injEq] at hcl
    subst hcl
    refine ⟨?_, ?_⟩
    · exact ofK_canon shdP_U shdP_hbij _
    · show (ofK shdP_U shdP_hbij (match (atLog Pb (elog s)).kind s with
        | .standalone => c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s))
            (mkMTable S a bRe bIm uRe uIm salts) s)
        | .priv => cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog Pb (elog s)) (assign hist)
            (select s) plane pair s df) + c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s))
            (mkMTable S a bRe bIm uRe uIm salts) s)
        | .host => c.toK shdP_U * cubeSum (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s) -
            (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U *
              cubeSum (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) hk.1)).sum)).toK shdP_U =
        _
      rw [hk]
      dsimp only
      rw [toK_ofK, hjF]
      have e := cubeSum_add_smul (slotPolyK Pb elog cs s df)
        (jMask shdP_U (atLog Pb (elog s)) (mkMTable S a bRe bIm uRe uIm salts) s) (c.toK shdP_U)
      rw [hz, zero_add] at e
      exact e.symm
  · intro hk' hm
    rw [hh] at hm
    cases hm

end Standalone

/-! ## Non-vacuity -/

open ZK60.ProtocolClassify (shdP_K shdP_U) in
/-- Witness: the `(1 − e)` product of the empty list is `1`; failure fixture: at `e = 1` it is `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises l := l = []
  honestAccepts l := omK shdP_U l = 1 ∧ omK shdP_U [Fp2.one] = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨[], rfl, ?_, ?_⟩
  · simp [omK]
  · simp [omK, Fp2.toK_one]

end ZK60.Lib.SegmentRun.JHonest.PlaneTermJ
