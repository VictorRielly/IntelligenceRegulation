/-
Honest completeness of the B6b tower, part 6: BASE (`ProverTower.proveBaseLine`).

On a TRUE incoming batch over an honestly committed W4 source (one row), with BASE mask coins of the right shapes
(`BaseCoinsOk`, sampler facts), the honest BASE prover returns, and `verifyBase` accepts its proof with the terminal
transcript it returns. No probability term: with `allowZero = true` the `λ` draw never refuses.

Pieces: `physicalRows_w4` (one row's two lanes), `generatorAt_encCo` / `generatorAt_some` (`generator_at` is the
coefficient-form encoder, and returns on BASE's shapes), `dot_response` (the claim check is linear in the response),
`base_col` (one honest column pair passes BASE's column checks), **`proveBaseLine_complete`**.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLater

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerBase

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLaterK
open ZK60.Lib.SegmentRun.JHonest.TowerLater
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Rows of BASE and its mask -/

/-- The physical rows of BASE or its mask: two lanes per row, no U. -/
theorem physicalRows_w4 (s : Shp) (hrole : s.role = .w4 ∨ s.role = .baseMask) (uWords : ℕ) (src : SourceRows) :
    physicalRows s uWords src =
      (List.range s.rows).flatMap (fun r => lanePair (rowOf src.data s.width r) (rowOf src.pads s.pads r)) := by
  have hm : wantMask s = false := by rcases hrole with h | h <;> simp [wantMask, h]
  have he : extRows s = true := by rcases hrole with h | h <;> simp [extRows, h]
  unfold physicalRows
  rw [if_neg (by simp [hm])]
  simp only [he]
  rfl

theorem rowOf_zero (v : List Fp2) (w : ℕ) (hl : v.length = w) : rowOf v w 0 = v := by
  unfold rowOf
  rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by omega)]

/-- The facts of an honest one-row source without U (BASE, its mask) that the column readings use. -/
structure BaseFacts (s : Shp) (src : SourceRows) : Prop where
  dl : src.data.length = s.width
  pl : src.pads.length = s.pads
  can : ∀ x ∈ src.data ++ src.pads, x.Canon
  padsW : s.pads ≤ s.width
  dom : s.width + s.pads + 2 ≤ s.domain
  cl : s.codeLog ≤ 32
  ck : s.checks > 0
  ckP : s.checks ≤ s.pads
  pow : isPow2 s.width = true
  w2 : s.width ≥ 2

theorem baseFacts_of (s : Shp) (hrole : s.role = .w4 ∨ s.role = .baseMask) (hrows : s.rows = 1) (uWords : ℕ)
    (src : SourceRows) (h : sourceRowsOkWith s uWords src = true) : BaseFacts s src := by
  have hm : wantMask s = false := by rcases hrole with h | h <;> simp [wantMask, h]
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hm] at h
  obtain ⟨⟨⟨⟨h1, -, h3, h4, h5, h6, h7, h8, h9, -⟩, hp⟩, hc⟩, -⟩ := h
  rw [hrows, Nat.one_mul] at h8 h9
  exact ⟨h8, h9, fun x hx => (canon_iff x).mp (hc x (by simp only [List.mem_append] at hx ⊢; tauto)), h5, h7, h6,
    h3, h4, hp, h1⟩

/-! ## 2. `generator_at` -/

section K

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- **`generator_at` is the coefficient-form encoder** at the position's point, read in `K`. -/
theorem generatorAt_encCo (msg pads : List Fp2) (codeLog q : ℕ) (r : Fp2) (h : generatorAt msg pads codeLog q = some r) :
    r.toK U = encCo (pointK codeLog q) (pointK codeLog q ^ msg.length - 1) msg.length pads.length
      (fun i => (msg.getD i Fp2.zero).toK U) (fun j => (pads.getD j Fp2.zero).toK U) ∧ r.Canon := by
  unfold generatorAt at h
  dsimp only at h
  split_ifs at h with hg hc
  simp only [Option.some.injEq] at h
  subst h
  have hall : ∀ c ∈ msg ++ pads, c.Canon := fun c hc' => (canon_iff c).mp (List.all_eq_true.mp hc c hc')
  have hm := toK_horner U (evalPt codeLog q) msg fun c h' => hall c (List.mem_append_left _ h')
  have hp := toK_horner U (evalPt codeLog q) pads fun c h' => hall c (List.mem_append_right _ h')
  refine ⟨?_, canon_add _ _⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨-, -⟩, hk⟩, -⟩, h32⟩ := hg
  have hn64 : msg.length < 2 ^ 64 := by
    have : 2 ^ codeLog ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h32
    omega
  rw [Fp2.toK_add U _ _ hm.2 (canon_mulBase _ _), Fp2.toK_mulBase, hm.1, hp.1,
    Fp.toGF_sub _ _ (Fp.pow_canon _ _) (by decide), Fp.toGF_pow, Fp.one_toGF, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hn64]
  unfold encCo pointK
  simp only [map_sub, map_pow, map_one, ptK]
  rw [sum_mul]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

end K

/-- **`generator_at` returns** on a power-of-two message, nonempty pads fitting the domain, a position on the domain,
and canonical words. -/
theorem generatorAt_some (msg pads : List Fp2) (codeLog q : ℕ) (h1 : isPow2 msg.length = true) (h2 : pads ≠ [])
    (h3 : msg.length + pads.length + 2 ≤ 2 ^ codeLog) (h4 : q < 2 ^ codeLog) (h5 : codeLog ≤ 32)
    (hc : (msg ++ pads).all canon = true) : ∃ r, generatorAt msg pads codeLog q = some r := by
  unfold generatorAt
  dsimp only
  rw [if_pos (by simp [h1, h2, h3, h4, h5]), if_pos hc]
  exact ⟨_, rfl⟩

/-! ## 3. The claim check -/

private theorem getD_zipWith (f : Fp2 → Fp2 → Fp2) (x m : List Fp2) (i : ℕ) (hx : i < x.length) (hm : i < m.length) :
    (List.zipWith f x m).getD i Fp2.zero = f (x.getD i Fp2.zero) (m.getD i Fp2.zero) := by
  have hz : i < (List.zipWith f x m).length := by rw [List.length_zipWith]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  simp only [Option.getD_some, List.getElem_zipWith]

/-- The response `m + λ·x`, word by word. -/
def resp (lam : Fp2) (x m : List Fp2) : List Fp2 := List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) x m

theorem resp_length (lam : Fp2) (x m : List Fp2) (n : ℕ) (hx : x.length = n) (hm : m.length = n) :
    (resp lam x m).length = n := by
  unfold resp
  rw [List.length_zipWith, hx, hm, Nat.min_self]

theorem resp_canon (lam : Fp2) (x m : List Fp2) : ∀ y ∈ resp lam x m, y.Canon := by
  intro y hy
  unfold resp at hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  rw [List.getElem_zipWith]
  exact Fp2.canon_add _ _

section K2

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

include hU in
theorem resp_getD (lam : Fp2) (x m : List Fp2) (n : ℕ) (hx : x.length = n) (hm : m.length = n)
    (_hxc : ∀ a ∈ x, a.Canon) (hmc : ∀ a ∈ m, a.Canon) (i : ℕ) (hi : i < n) :
    ((resp lam x m).getD i Fp2.zero).toK U = (m.getD i Fp2.zero).toK U + (x.getD i Fp2.zero).toK U * lam.toK U := by
  unfold resp
  rw [getD_zipWith _ _ _ _ (by omega) (by omega),
    Fp2.toK_add U _ _ (Fp2.canon_getD hmc i) (Fp2.canon_mul _ _), Fp2.toK_mul U hU]

include hU in
/-- **The claim check is linear in the response**: `⟨w, m + λ·x⟩ = ⟨w, m⟩ + λ·⟨w, x⟩`. -/
theorem dot_response (lam : Fp2) (w x m : List Fp2) (n : ℕ) (hw : w.length = n) (hx : x.length = n)
    (hm : m.length = n) (hxc : ∀ a ∈ x, a.Canon) (hmc : ∀ a ∈ m, a.Canon) :
    (dot w (resp lam x m)).toK U = (dot w m).toK U + lam.toK U * (dot w x).toK U := by
  rw [(ZK60.B6b.TowerExec.toK_dot U hU w _ (by rw [resp_length lam x m n hx hm, hw])).1, (ZK60.B6b.TowerExec.toK_dot U hU w m (by rw [hw, hm])).1,
    (ZK60.B6b.TowerExec.toK_dot U hU w x (by rw [hw, hx])).1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [resp_getD U hU lam x m n hx hm hxc hmc i (by rw [← hw]; exact mem_range.mp hi)]
  ring

end K2

/-! ## 4. BASE is complete -/

/-- **BASE mask coins of the right shapes** (sampler facts): a message of BASE's width, pads of its pad count, all
canonical. -/
structure BaseCoinsOk (s : Shp) (coins : BaseCoins) : Prop where
  msg : coins.message.length = s.width
  pads : coins.pads.length = s.pads
  canon : ∀ x ∈ coins.message ++ coins.pads, x.Canon

theorem mask_rowsOk (s : Shp) (src : SourceRows) (F : BaseFacts s src) (hrows : s.rows = 1) (uw : ℕ)
    (coins : BaseCoins) (C : BaseCoinsOk s coins) :
    sourceRowsOkWith (s.withRole .baseMask) uw ⟨coins.message, coins.pads, []⟩ = true := by
  have hm : wantMask (s.withRole .baseMask) = false := by simp [wantMask, Shp.withRole]
  have he : extRows (s.withRole .baseMask) = true := by simp [extRows, Shp.withRole]
  have hr : (s.withRole .baseMask).rows = 1 := hrows
  unfold sourceRowsOkWith
  simp only [Bool.and_eq_true, decide_eq_true_eq, he, hm, Bool.true_or, and_true, List.all_eq_true, hr,
    Nat.one_mul, List.append_nil]
  refine ⟨⟨⟨F.w2, Nat.one_pos, F.ck, F.ckP, F.padsW, F.cl, F.dom, C.msg, C.pads, ?_⟩, F.pow⟩, fun x hx => ?_⟩
  · rfl
  · exact (canon_iff x).mpr (C.canon x hx)

/-! ## 5. BASE's honest columns -/

section K3

variable {K : Type} [Field K]

theorem encCo_lin (z dz : K) (n P : ℕ) (a b c d : ℕ → K) (l : K) :
    encCo z dz n P (fun i => a i + b i * l) (fun j => c j + d j * l) =
      encCo z dz n P b d * l + encCo z dz n P a c := by
  unfold encCo
  have e1 : ∑ i ∈ range n, z ^ i * (a i + b i * l) = ∑ i ∈ range n, z ^ i * a i + (∑ i ∈ range n, z ^ i * b i) * l := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ j ∈ range P, z ^ j * (c j + d j * l) = ∑ j ∈ range P, z ^ j * c j + (∑ j ∈ range P, z ^ j * d j) * l := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  ring

end K3

private theorem kAdjB : ∃ (K : Type) (_ : Field K) (_ : Algebra GF K) (U : K), U ^ 2 = algebraMap GF K 7 := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb =>
      seven_not_square b (by rw [← hb]; ring))⟩
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF), inferInstance, inferInstance,
    AdjoinRoot.root _, ?_⟩
  have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
  exact sub_eq_zero.mp hr

/-- The two lanes of a one-row honest column, read as one `Fp2` word: the row's codeword. -/
theorem w4_word (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w4 ∨ s.role = .baseMask)
    (hrows : s.rows = 1) (src : SourceRows) (salts : ℕ → Dig) (o : OracleData)
    (hc : commitRowsWith H tags s s.maskWords src salts = some o) (F : BaseFacts s src) (q : ℕ) (hq : q < s.domain) :
    ∃ col, opening o q = some col ∧ authenticate H tags s o.root q col = true ∧
      ∀ (K : Type) [Field K] [Algebra GF K] (U : K), U ^ 2 = algebraMap GF K 7 →
        (⟨col.words.getD 0 Fp.zero, col.words.getD 1 Fp.zero⟩ : Fp2).toK U = codeK U s q src.data src.pads := by
  obtain ⟨col, ho, ha, hw⟩ := honest_opening H tags s s.maskWords src salts o q hc hq
  refine ⟨col, ho, ha, fun K _ _ U hU => ?_⟩
  have hdc : ∀ x ∈ src.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hpc : ∀ x ∈ src.pads, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  rw [physicalRows_w4 s hrole, hrows, List.range_one, List.flatMap_singleton, rowOf_zero _ _ F.dl,
    rowOf_zero _ _ F.pl] at hw
  rw [hw]
  exact lanePair_toK U s src.data src.pads hdc hpc F.dl F.pl F.padsW (by have := F.dom; omega) F.cl q hq

/-- An authenticated column's words are canonical. -/
theorem auth_canon (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (root : Dig) (q : ℕ) (c : Col)
    (h : authenticate H tags s root q c = true) (i : ℕ) : (c.words.getD i Fp.zero).Canon := by
  simp only [authenticate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hw := h.1.2
  by_cases hi : i < c.words.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hw _ (List.getElem_mem hi)
    unfold Fp.Canon
    rw [P64_toNat] at this
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- One position's opening of BASE's data and mask columns (`proveBaseLine`'s columns). -/
abbrev baseOpen (dO mO : OracleData) (q : ℕ) : Option BaseCol :=
  (opening dO q).bind fun d => (opening mO q).bind fun m => some ⟨q, d, m⟩

/-- **One honest BASE column pair** opens, and passes BASE's column checks for any proof with the honest mask root
and responses. -/
theorem base_col (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w4) (hrows : s.rows = 1)
    (src : SourceRows) (salts : ℕ → Dig) (dO : OracleData) (hc : commitRowsWith H tags s s.maskWords src salts = some dO)
    (F : BaseFacts s src) (coins : BaseCoins) (C : BaseCoinsOk s coins) (mO : OracleData)
    (hmo : commitRowsWith H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨coins.message, coins.pads, []⟩ coins.salts = some mO)
    (FM : BaseFacts (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩) (lam : Fp2) (q : ℕ) (hq : q < s.domain) :
    ∃ c, baseOpen dO mO q = some c ∧ ∀ p : BaseP, p.maskRoot = mO.root → p.msg = resp lam src.data coins.message →
      p.pads = resp lam src.pads coins.pads → baseColOk H tags s dO.root p lam q c := by
  obtain ⟨dc, hdo, hda, hdK⟩ := w4_word H tags s (Or.inl hrole) hrows src salts dO hc F q hq
  obtain ⟨mc, hmo', hma, hmK⟩ := w4_word H tags (s.withRole .baseMask) (Or.inr rfl) hrows _ coins.salts mO hmo FM q hq
  refine ⟨⟨q, dc, mc⟩, by simp only [baseOpen, hdo, hmo', Option.bind_some], fun p hpr hpm hpp => ?_⟩
  have hDc : ∀ x ∈ src.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hPc : ∀ x ∈ src.pads, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  have hMc : ∀ x ∈ coins.message, x.Canon := fun x hx => C.canon x (List.mem_append_left _ hx)
  have hMPc : ∀ x ∈ coins.pads, x.Canon := fun x hx => C.canon x (List.mem_append_right _ hx)
  have hml : p.msg.length = s.width := by rw [hpm]; exact resp_length _ _ _ _ F.dl C.msg
  have hpl : p.pads.length = s.pads := by rw [hpp]; exact resp_length _ _ _ _ F.pl C.pads
  have hcan : (p.msg ++ p.pads).all canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    rcases List.mem_append.mp hx with h | h
    · rw [hpm] at h
      exact resp_canon _ _ _ x h
    · rw [hpp] at h
      exact resp_canon _ _ _ x h
  obtain ⟨r, hr⟩ := generatorAt_some p.msg p.pads s.codeLog q (by rw [hml]; exact F.pow)
    (by intro h; rw [h] at hpl; have := F.ck; have := F.ckP; simp at hpl; omega)
    (by rw [hml, hpl]; exact F.dom) hq F.cl hcan
  refine ⟨⟨rfl, hda, by rw [hpr]; exact hma⟩, r, hr, ?_⟩
  obtain ⟨K, _, _, U, hU⟩ := kAdjB
  obtain ⟨hrK, hrC⟩ := generatorAt_encCo U p.msg p.pads s.codeLog q r hr
  have hmC : (BaseCol.m ⟨q, dc, mc⟩).Canon :=
    ⟨auth_canon H tags _ _ q mc hma 0, auth_canon H tags _ _ q mc hma 1⟩
  apply Fp2.toK_injective U hU (Fp2.canon_add _ _) hrC
  have hdK' : (BaseCol.d ⟨q, dc, mc⟩).toK U = codeK U s q src.data src.pads := hdK K U hU
  have hmK' : (BaseCol.m ⟨q, dc, mc⟩).toK U = codeK U (s.withRole .baseMask) q coins.message coins.pads :=
    hmK K U hU
  rw [hrK, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmC, Fp2.toK_mul U hU, hdK', hmK', hml, hpl,
    encCo_congrL _ _ _ _ _
      (fun i => (coins.message.getD i Fp2.zero).toK U + (src.data.getD i Fp2.zero).toK U * lam.toK U) _
      (fun j => (coins.pads.getD j Fp2.zero).toK U + (src.pads.getD j Fp2.zero).toK U * lam.toK U)
      (fun i hi => by rw [hpm]; exact resp_getD U hU lam _ _ _ F.dl C.msg hDc hMc i hi)
      (fun j hj => by rw [hpp]; exact resp_getD U hU lam _ _ _ F.pl C.pads hPc hMPc j hj), encCo_lin]
  unfold codeK
  dsimp only [Shp.withRole]

theorem base_cols (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w4) (hrows : s.rows = 1)
    (src : SourceRows) (salts : ℕ → Dig) (dO : OracleData) (hc : commitRowsWith H tags s s.maskWords src salts = some dO)
    (F : BaseFacts s src) (coins : BaseCoins) (C : BaseCoinsOk s coins) (mO : OracleData)
    (hmo : commitRowsWith H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
      ⟨coins.message, coins.pads, []⟩ coins.salts = some mO)
    (FM : BaseFacts (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩) (lam : Fp2) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < s.domain) →
      ∃ cols, pos.mapM (baseOpen dO mO) = some cols ∧ cols.length = pos.length ∧
        ∀ p : BaseP, p.maskRoot = mO.root → p.msg = resp lam src.data coins.message →
          p.pads = resp lam src.pads coins.pads → ∀ x ∈ List.zip pos cols, baseColOk H tags s dO.root p lam x.1 x.2
  | [], _ => ⟨[], rfl, rfl, fun _ _ _ _ _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨c, hc1, hc2⟩ := base_col H tags s hrole hrows src salts dO hc F coins C mO hmo FM lam q
      (hq q List.mem_cons_self)
    obtain ⟨cols, h1, h2, h3⟩ := base_cols H tags s hrole hrows src salts dO hc F coins C mO hmo FM lam pos
      (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨c :: cols, mapM_cons_some _ _ _ _ _ hc1 h1, by simp [h2], fun p hpr hpm hpp x hx => ?_⟩
    rw [List.zip_cons_cons] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hc2 p hpr hpm hpp
    · exact h3 p hpr hpm hpp x hx'

/-! ## 6. BASE is complete -/

/-- **BASE is complete.** On a true incoming batch over an honestly committed W4 source (one row), with well-shaped
BASE mask coins, `proveBaseLine` returns, and `verifyBase` accepts its proof with the returned terminal transcript. -/
theorem proveBaseLine_complete (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (data : Committed) (salts : ℕ → Dig)
    (batch : Batch) (coins : BaseCoins) (hrole : s.role = .w4) (hrows : s.rows = 1) (C : BaseCoinsOk s coins)
    (hc : commitRows H tags s data.source salts = some data.oracle) (B : TrueBatch s data.source.data batch) :
    ∃ proof endTr, proveBaseLine H tags s data batch coins = some (proof, endTr) ∧
      verifyBase H tags s data.oracle.root batch proof = some endTr := by
  obtain ⟨K, _, _, U, hU⟩ := kAdjB
  have hsh : data.oracle.shape = s := (commitRowsWith_rows H tags s _ _ _ _ hc).2
  have F := baseFacts_of s (Or.inl hrole) hrows _ data.source (commitRowsWith_ok H tags _ _ _ _ _ hc)
  have hDc : ∀ x ∈ data.source.data, x.Canon := fun x hx => F.can x (List.mem_append_left _ hx)
  have hMc : ∀ x ∈ coins.message, x.Canon := fun x hx => C.canon x (List.mem_append_left _ hx)
  have hwl : batch.weights.length = s.width := by rw [B.len, hrows, Nat.one_mul]
  have hmrow := mask_rowsOk s data.source F hrows (s.withRole .baseMask).maskWords coins C
  obtain ⟨mo, hmo, -, -⟩ := commitRowsWith_total H tags (s.withRole .baseMask) (s.withRole .baseMask).maskWords
    ⟨coins.message, coins.pads, []⟩ coins.salts hmrow (fun h => by simp [Shp.withRole] at h)
  have FM := baseFacts_of (s.withRole .baseMask) (Or.inr rfl) hrows _ _ hmrow
  rcases hch : ((((batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H (ascii "b6b-base-data-root")
      data.oracle.root.toList).absorb H (ascii "b6b-base-independent-mask-root") mo.root.toList).absorbFp2 H
      (ascii "b6b-base-targets") [batch.target, dot batch.weights coins.message]).challengeFp2 H with ⟨lam, t1⟩
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    ((t1.absorbFp2 H (ascii "b6b-base-masked-message") (resp lam data.source.data coins.message)).absorbFp2 H
      (ascii "b6b-base-masked-pads") (resp lam data.source.pads coins.pads)) s.checks s.codeLog
  obtain ⟨cols, hcols, hcl, hcok⟩ := base_cols H tags s hrole hrows data.source salts data.oracle hc F coins C mo hmo
    FM lam pos hposlt
  set proof : BaseP := ⟨mo.root, dot batch.weights coins.message, resp lam data.source.data coins.message,
    resp lam data.source.pads coins.pads, cols⟩ with hproof
  have hver : verifyBase H tags s data.oracle.root batch proof = some t3 := by
    refine (verifyBase_eq_some_iff H tags s data.oracle.root batch proof t3).mpr
      ⟨⟨hrole, hrows, B.rows.trans hrows, B.width, hwl⟩,
        (canon_iff _).mpr (ZK60.B6b.TowerExec.toK_dot U hU batch.weights coins.message (by rw [hwl, C.msg])).2,
        lam, t1, pos, ?_, ⟨resp_length _ _ _ _ F.dl C.msg, resp_length _ _ _ _ F.pl C.pads⟩, ?_, hidx, hcl.symm, ?_,
        hcok proof rfl rfl rfl⟩
    · rw [B.zero, (TowerTotal.drawField_true_total H _).1]
      exact congrArg some hch
    · rw [List.all_eq_true]
      intro x hx
      rw [canon_iff]
      rcases List.mem_append.mp hx with h | h
      · exact resp_canon _ _ _ x h
      · exact resp_canon _ _ _ x h
    · apply Fp2.toK_injective U hU (Fp2.canon_add _ _)
        (ZK60.B6b.TowerExec.toK_dot U hU batch.weights _ (by rw [hwl, resp_length _ _ _ _ F.dl C.msg])).2
      show ((dot batch.weights coins.message).add (batch.target.mul lam)).toK U =
        (dot batch.weights (resp lam data.source.data coins.message)).toK U
      rw [Fp2.toK_add U _ _ (ZK60.B6b.TowerExec.toK_dot U hU batch.weights coins.message (by rw [hwl, C.msg])).2
          (Fp2.canon_mul _ _), Fp2.toK_mul U hU,
        dot_response U hU lam batch.weights data.source.data coins.message s.width hwl F.dl C.msg hDc hMc, ← B.holds]
      ring
  refine ⟨proof, t3, ?_, hver⟩
  have hG1 : data.oracle.shape = s ∧ s.role = .w4 ∧ s.rows = 1 ∧ batch.rows = 1 ∧ batch.width = s.width ∧
      batch.weights.length = s.width ∧ data.source.data.length = s.width ∧ data.source.pads.length = s.pads :=
    ⟨hsh, hrole, hrows, B.rows.trans hrows, B.width, hwl, F.dl, F.pl⟩
  have hmaskC : commitSource H tags (s.withRole .baseMask) ⟨coins.message, coins.pads, []⟩ coins.salts =
      some ⟨⟨coins.message, coins.pads, []⟩, mo⟩ := by
    simp only [commitSource, commitRows]
    rw [hmo]
    rfl
  have hd : drawField H ((((batch.tr.absorb H (ascii "b6b-base-geometry") s.bytes).absorb H
      (ascii "b6b-base-data-root") data.oracle.root.toList).absorb H (ascii "b6b-base-independent-mask-root")
      mo.root.toList).absorbFp2 H (ascii "b6b-base-targets") [batch.target, dot batch.weights coins.message])
      batch.allowZero = some (lam, t1) := by
    rw [B.zero, (TowerTotal.drawField_true_total H _).1]
    exact congrArg some hch
  have hidx' : ((t1.absorbFp2 H (ascii "b6b-base-masked-message")
      (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message)).absorbFp2
      H (ascii "b6b-base-masked-pads") (List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads)
      ).challengeIndices H s.checks s.domain = some (pos, t3) := hidx
  have hver' : verifyBase H tags s data.oracle.root batch ⟨mo.root, dot batch.weights coins.message,
      List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.data coins.message,
      List.zipWith (fun a b : Fp2 => b.add (a.mul lam)) data.source.pads coins.pads, cols⟩ = some t3 := hver
  unfold proveBaseLine
  simp only [guard, if_pos hG1, if_pos B.holds, Option.bind_eq_bind, Option.bind_some, pure]
  rw [hmaskC]
  simp only [Option.bind_some]
  rw [hd]
  simp only [Option.bind_some]
  rw [hidx']
  simp only [Option.bind_some]
  rw [hcols]
  simp only [Option.bind_some]
  rw [hver']
  rfl

/-! ## 7. Non-vacuity: a concrete BASE on which every premise holds, and the honest prover returns -/

private def tbH : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩
private def tbTags : Role → MTag := fun _ => .legacy
private def tbFp (i : ℕ) : Fp2 := Fp2.fromBase (Fp.new (UInt64.ofNat i))
private def tbS : Shp := ⟨.w4, 1, 16, 1, 1, 5⟩
private def tbSrc : SourceRows := ⟨(List.range 16).map (fun i => tbFp (i + 2)), [tbFp 3], []⟩
private def tbSalts : ℕ → Dig := fun _ => ⟨List.replicate 32 1, by simp⟩
private def tbCoins : BaseCoins := ⟨(List.range 16).map (fun i => tbFp (i + 71)), [tbFp 97], tbSalts⟩
private def tbBatch : Batch :=
  ⟨1, 16, List.replicate 16 Fp2.zero, dot (List.replicate 16 Fp2.zero) tbSrc.data, Tr.new tbH [], true⟩

private theorem tbCoinsOk : BaseCoinsOk tbS tbCoins := ⟨by decide, by decide, by decide⟩

private theorem tbBatchOk : TrueBatch tbS tbSrc.data tbBatch :=
  ⟨rfl, rfl, rfl, fun x hx => by
    have hx' : x ∈ List.replicate 16 Fp2.zero := hx
    rw [List.mem_replicate] at hx'
    rw [hx'.2]
    decide, rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Committed
  premises c := c.source = tbSrc ∧ commitRows tbH tbTags tbS c.source tbSalts = some c.oracle ∧ tbS.role = .w4 ∧
    tbS.rows = 1 ∧ BaseCoinsOk tbS tbCoins ∧ TrueBatch tbS c.source.data tbBatch
  honestAccepts c := (proveBaseLine tbH tbTags tbS c tbBatch tbCoins).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨o, ho, -, -⟩ := commitRowsWith_total tbH tbTags tbS tbS.maskWords tbSrc tbSalts (by decide)
    (fun _ => by decide)
  have hp : nonVacuitySpec.premises ⟨tbSrc, o⟩ := ⟨rfl, ho, rfl, rfl, tbCoinsOk, tbBatchOk⟩
  refine ⟨⟨tbSrc, o⟩, hp, ?_⟩
  obtain ⟨proof, endTr, hpl, -⟩ := proveBaseLine_complete tbH tbTags tbS ⟨tbSrc, o⟩ tbSalts tbBatch tbCoins rfl rfl
    tbCoinsOk ho tbBatchOk
  show (proveBaseLine tbH tbTags tbS ⟨tbSrc, o⟩ tbBatch tbCoins).isSome = true
  rw [hpl]
  rfl

end ZK60.Lib.SegmentRun.JHonest.TowerBase
