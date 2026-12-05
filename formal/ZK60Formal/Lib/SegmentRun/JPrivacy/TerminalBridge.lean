/-
D102 Step 7 — J9 Privacy Lane: Executable J8 `SelectedTerminal`, `PreparedPairSource.filled`,
and Shared-Switch-Fill `TowerView` Bridge.

Connects Sol's executable J8 terminal/source objects (`JHonest.CensusFold.SelectedTerminal`,
`PreparedPairSource.filled`, `takePreparedTerminal`, `pairFillerCount = 524180`) directly to
J9's `TowerView` compact-terminal hiding (`compactTerminals_stageShift`, `B6bTowerChain`)
and to the exact shared first-switch extension-field filler (`z.1.2`) committed inside W2.

Key results (incorporating Astra's independently checked lemmas from `J8TerminalIdealPairFinal`,
`J9PreparedSourceLayout`, `J9SwitchFill`, and `J9SharedSwitchLaw`):
1. Executable-to-algebraic correspondence:
   - `selectedTerminal_toK_closed` / `selectedTerminal_toK_coeffs` /
     `selectedTerminal_maskCoef_ne_zero` / `selectedTerminal_toK_eq_compactTerminal`.
2. Concrete `PreparedPairSource.filled` layout & sequential take correspondence:
   - `preparedSourceOf`, `filled_reads_pair`, `filled_reads_filler`, and
     `takePreparedTerminal_uses_indexed_pair` (proving every successful `takePreparedTerminal`
     at site `i` feeds the exact `pairToFp2 (m i)` packed in `source.filled` to `stepIn`).
3. Shared first-switch extension-field filler law (`stage_with_fill`, `tower_with_first_fill`,
   `next_matrix_fill`, `installed_switch_fill_counts`):
   - Proves `r.fl = 15823` (J W2) and `r.fl = 32203` (block W2), matching native
     `Coins::extension()` switch fills carried into `OracleWitness.data`.
   - Proves `LawHides` for `(z.1.2, (ChainAt.cons r rest).view D z)` on the SINGLE shared
     tower coin sample `z` (replacing independent dummy W2 filler arrays).
4. Vector `CoinShift`/`StageShift` and joint hiding:
   - `jExec54_and_boundaryTower_joint_law_eq` (54 executable J8 boundary terminals +
     shared W2 switch fill `z.1.2` + 4-rung `ZK60.J.tower` view + 524,180 mask-row base fill).
   - `jBlockTowerV2_with_w2fill_joint_law_eq` (155 block compact terminals +
     shared block W2 switch fill `z.1.2` + 4-rung `blockTowerV2` view).
5. Discriminating negative control (`selectedTerminal_zero_own_leaks`,
   `selectedTerminal_zero_own_separates`) and concrete Goldilocks `nonVacuity`.

Sampler boundary note: ideal uniform `GF × GF` pairs match native `Coins::base` rejection
sampling (`u64 < p`) on an ideal independent tape; retained IN-C/OUT-C `ZkRng::fp` (`u128 % p`)
non-uniformity is proved from first principles in `Level1View.lean`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.CensusFold
import ZK60Formal.Lib.SegmentRun.JPrivacy.TowerView
import ZK60Formal.Lib.SegmentRun.JPrivacy.Schedule
import ZK60Formal.JMask
import ZK60Formal.HonestShieldAuditDet
import ZK60Formal.HonestShieldZKView

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge

open scoped BigOperators
open ZK60.Circuit (GF)
open ZK60.Exec
open ZK60.B6b
open ZK60.J
open ZK60.Lib
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)

/-! ## 1. Executable `SelectedTerminal` to algebraic `compactTerminal` correspondence -/

private theorem extend_toK {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (v mask e : Fp2) (hv : v.Canon) (hm : mask.Canon) :
    (terminalExtend v mask e).toK U =
      ZK60.J.maskedTerminal (v.toK U) (mask.toK U) (e.toK U) :=
  ZK60.Exec.toK_maskedTerminal U hU v mask e hv hm

private theorem zeroRounds_toK {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (es : List Fp2) (v : Fp2) (hv : v.Canon) :
    (es.foldl (fun a e => terminalExtend a Fp2.zero e) v).Canon ∧
    (es.foldl (fun a e => terminalExtend a Fp2.zero e) v).toK U =
      ZK60.J.zeroRounds (es.map (fun e => e.toK U)) (v.toK U) := by
  induction es generalizing v with
  | nil => exact ⟨hv, rfl⟩
  | cons e es ih =>
    have step := ih (terminalExtend v Fp2.zero e) (Fp2.canon_add _ _)
    refine ⟨step.1, ?_⟩
    change (es.foldl _ (terminalExtend v Fp2.zero e)).toK U = _
    rw [step.2, extend_toK U hU v Fp2.zero e hv Fp2.canon_zero, Fp2.toK_zero]
    rfl

/-- Executable `SelectedTerminal.value` agrees with J4's closed form `prod1m * eval + cmFold * pair`
at every owned-round position. -/
theorem selectedTerminal_toK_closed {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (t : SelectedTerminal) (pair : Fp2)
    (ht : t.eval.Canon) (hp : pair.Canon) :
    (t.value pair).toK U =
      ZK60.J.prod1m (t.challenges.map (fun e => e.toK U)) * t.eval.toK U +
      ZK60.J.cmFold (t.own.toK U) (t.after.map (fun e => e.toK U)) * pair.toK U := by
  let v := t.before.foldl (fun a e => terminalExtend a Fp2.zero e) t.eval
  have hfirst := zeroRounds_toK U hU t.before t.eval ht
  have hmid := extend_toK U hU v pair t.own hfirst.1 hp
  have hlast := zeroRounds_toK U hU t.after (terminalExtend v pair t.own) (Fp2.canon_add _ _)
  change (t.after.foldl _ (terminalExtend v pair t.own)).toK U = _
  rw [hlast.2, hmid]
  rw [show v.toK U = _ from hfirst.2]
  simpa only [SelectedTerminal.challenges, List.map_append, List.map_cons] using
    ZK60.J.terminal_closed (t.before.map (fun e => e.toK U)) (t.after.map (fun e => e.toK U))
      (t.own.toK U) (t.eval.toK U) (pair.toK U)

private theorem prodFold_toK {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (es : List Fp2) (a : Fp2) (hc : ∀ e ∈ es, e.Canon) :
    (es.foldl (fun z e => z.mul (Fp2.one.sub e)) a).toK U =
      (es.map (fun e => e.toK U)).foldl (fun z e => z * (1 - e)) (a.toK U) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih _ (fun x hx => hc x (List.mem_cons_of_mem _ hx)), Fp2.toK_mul U hU,
      Fp2.toK_sub U _ _ Fp2.canon_one (hc _ List.mem_cons_self), Fp2.toK_one]

private theorem list_getD_mid (pre : List Fp2) (e : Fp2) (post : List Fp2) :
    (pre ++ e :: post).getD pre.length Fp2.zero = e := by
  rw [getD_append_ge _ _ _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem list_drop_mid (pre : List Fp2) (e : Fp2) (post : List Fp2) :
    (pre ++ e :: post).drop (pre.length + 1) = post := by
  induction pre with
  | nil => rfl
  | cons _ pre ih => exact ih

/-- Executable `SelectedTerminal.value` agrees with the two executable census coefficient words
`Block.oneMinusProd` and `Block.maskCoef`. -/
theorem selectedTerminal_toK_coeffs {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (t : SelectedTerminal) (pair : Fp2)
    (ht : t.eval.Canon) (hp : pair.Canon) (hc : ∀ e ∈ t.challenges, e.Canon) :
    (t.value pair).toK U =
      (Block.oneMinusProd t.challenges).toK U * t.eval.toK U +
      (Block.maskCoef t.challenges t.before.length).toK U * pair.toK U := by
  have hcd := prodFold_toK U hU t.challenges Fp2.one hc
  rw [Fp2.toK_one] at hcd
  have hpost : ∀ e ∈ t.after, e.Canon := fun e he =>
    hc _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))
  have hcm : (Block.maskCoef t.challenges t.before.length).toK U =
      ZK60.J.cmFold (t.own.toK U) (t.after.map (fun e => e.toK U)) := by
    unfold Block.maskCoef SelectedTerminal.challenges
    rw [list_drop_mid, list_getD_mid]
    exact prodFold_toK U hU t.after t.own hpost
  rw [show (Block.oneMinusProd t.challenges).toK U = _ from hcd, hcm]
  exact selectedTerminal_toK_closed U hU t pair ht hp

/-- Installed challenge refusal predicate on a `SelectedTerminal`: canonical words, none equal
to `0` or `1` (matching `takePreparedTerminal` in `JHonest/CensusFold.lean`). -/
def ChallengesOk (t : SelectedTerminal) : Prop :=
  (∀ e ∈ t.challenges, e.Canon) ∧
  t.challenges.any (fun e => e.isZero || decide (e = Fp2.one)) = false

/-- Under `ChallengesOk`, the executable `Block.maskCoef` is canonical and nonzero both as an
`Fp2` word and in the extension field `K`. -/
theorem selectedTerminal_maskCoef_ne_zero {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (t : SelectedTerminal) (hok : ChallengesOk t) :
    (Block.maskCoef t.challenges t.before.length).Canon ∧
    Block.maskCoef t.challenges t.before.length ≠ Fp2.zero ∧
    (Block.maskCoef t.challenges t.before.length).toK U ≠ 0 := by
  have hi : t.before.length < t.challenges.length := by
    simp only [SelectedTerminal.challenges, List.length_append, List.length_cons]
    omega
  have ⟨hcan, hword⟩ := ZK60.HonestShield.maskCoef_ne_zero_of_noDeg t.challenges t.before.length hi
    hok.1 (ZK60.HonestShield.noDeg_of_any_false _ hok.2)
  refine ⟨hcan, hword, fun hz => ?_⟩
  exact hword (Fp2.toK_injective U hU hcan Fp2.canon_zero (hz.trans (Fp2.toK_zero U).symm))

/-- Convert an ideal base-field pair `(a, b) : GF × GF` into its canonical `Fp2` mask word. -/
def pairToFp2 (m : GF × GF) : Fp2 := ⟨Fp.ofGF m.1, Fp.ofGF m.2⟩

theorem pairToFp2_canon (m : GF × GF) : (pairToFp2 m).Canon :=
  ⟨Fp.ofGF_canon m.1, Fp.ofGF_canon m.2⟩

theorem pairToFp2_toK {K : Type} [Field K] [Algebra GF K] (U : K) (m : GF × GF) :
    (pairToFp2 m).toK U = ZK60.Hiding.fp2 U m := by
  simp only [pairToFp2, Fp2.toK, Fp.toGF_ofGF, ZK60.Hiding.fp2]

/-- Pointwise identity connecting executable `SelectedTerminal.value` (fed an ideal `GF × GF` pair)
to algebraic `ZK60.J.compactTerminal`. -/
theorem selectedTerminal_toK_eq_compactTerminal {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (t : SelectedTerminal) (ht : t.eval.Canon)
    (hc : ∀ e ∈ t.challenges, e.Canon) (m : GF × GF) :
    (t.value (pairToFp2 m)).toK U =
      ZK60.J.compactTerminal U
        ((Block.oneMinusProd t.challenges).toK U)
        ((Block.maskCoef t.challenges t.before.length).toK U)
        (t.eval.toK U) m := by
  rw [selectedTerminal_toK_coeffs U hU t (pairToFp2 m) ht (pairToFp2_canon m) hc,
      pairToFp2_toK U m]
  rfl

/-! ## 2. Concrete `PreparedPairSource.filled` layout & sequential `takePreparedTerminal` -/

/-- Pack 54 ideal `GF × GF` pairs behind a message prefix into J8's `PreparedPairSource`. -/
def preparedSourceOf (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) : PreparedPairSource :=
  ⟨msg, List.ofFn (fun i => (Fp.ofGF (m i).1, Fp.ofGF (m i).2)), hm, List.length_ofFn⟩

private theorem append_getElem?_left {α : Type} {xs ys : List α} {i : ℕ} {x : α}
    (hx : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  have hi : i < xs.length := by
    by_contra! h
    rw [List.getElem?_eq_none_iff.mpr h] at hx
    cases hx
  rwa [List.getElem?_append_left hi]

/-- At every site `i : Fin 54`, `source.filled` reads the exact two canonical `Fp.ofGF` limbs
of `m i` at absolute mask-row positions `(maskPair i).1` and `(maskPair i).2`. -/
theorem filled_reads_pair (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF) (i : Fin sites) :
    let s := preparedSourceOf msg hm m
    (s.filled (Fp.ofGF ∘ f))[(maskPair i).1]? = some (Fp.ofGF (m i).1) ∧
    (s.filled (Fp.ofGF ∘ f))[(maskPair i).2]? = some (Fp.ofGF (m i).2) := by
  let s := preparedSourceOf msg hm m
  have hi : i.val < s.pairs.length := by rw [s.pairCount]; exact i.isLt
  have hpair := packOwned_pair s.message s.pairs s.messageLength i.val hi
  have he : s.pairs[i.val] = (Fp.ofGF (m i).1, Fp.ofGF (m i).2) := by
    simp only [s, preparedSourceOf, List.getElem_ofFn]
  rw [he] at hpair
  exact ⟨append_getElem?_left hpair.1, append_getElem?_left hpair.2⟩

/-- At every unused mask-row offset `j : Fin 524180`, `source.filled` reads `Fp.ofGF (f j)`
at absolute source index `planes * width + 2 * sites + j`. -/
theorem filled_reads_filler (s : PreparedPairSource) (f : Fin pairFillerCount → GF)
    (j : Fin pairFillerCount) :
    (s.filled (Fp.ofGF ∘ f))[planes * width + 2 * sites + j.val]? = some (Fp.ofGF (f j)) := by
  have hn := s.filled_length (Fp.ofGF ∘ f)
  rw [PreparedPairSource.filled, List.length_append, List.length_ofFn] at hn
  have hsz : pairFillerCount + 2 * sites = width := by decide
  have hp : s.packed.length = planes * width + 2 * sites := by omega
  rw [PreparedPairSource.filled, List.getElem?_append_right (by omega), hp, Nat.add_sub_cancel_left]
  simp [j.isLt]

/-- Every successful sequential `takePreparedTerminal` at cursor `i.val = p.next` feeds the
exact `pairToFp2 (m i)` stored in `preparedSourceOf msg hm m` to `stepIn terminalMul`. -/
theorem takePreparedTerminal_uses_indexed_pair (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF)
    (p p' : LivePairs) (i : Fin sites) (hi : i.val = p.next)
    (c c' : Census) (stage : Stage) (lane : Lane) (t : SelectedTerminal)
    (ha : p.agrees (preparedSourceOf msg hm m))
    (h : takePreparedTerminal p c stage lane t = some (p', c')) :
    stepIn terminalMul c (t.input stage lane (pairToFp2 (m i))) = some c' := by
  obtain ⟨x, _, _, _, h0, h1, hout⟩ :=
    takePreparedTerminal_from_filled_source _ (Fp.ofGF ∘ f) _ _ _ _ _ _ _ ha h
  obtain ⟨k0, k1⟩ := filled_reads_pair msg hm m f i
  rw [← hi] at h0 h1
  have e0 := Option.some.inj (h0.symm.trans k0)
  have e1 := Option.some.inj (h1.symm.trans k1)
  cases x
  simp_all [pairToFp2]

/-! ## 3. Shared first-switch extension-field filler law (`z.1.2` committed inside W2) -/

/-- The carried-data layout bijection `r.e` determines the exact unused next-rung cell count `r.fl`. -/
theorem switch_fill_card {F I : Type} [Fintype I] (s : FoldShape) (r : RungAt F s I) :
    Fintype.card I = s.n + s.Q + (2 * s.k + 1) + s.Q + r.fl := by
  have e := Fintype.card_congr r.e
  simpa only [Cells, Fintype.card_sum, Fintype.card_fin, Nat.add_assoc] using e

/-- Matrix-to-matrix switch fill count (`r.fl = dst.rows * dst.width - carried`). -/
theorem next_matrix_fill {F : Type} (src dst : Rung)
    (r : RungAt F src.foldShape (Fin dst.rows × Fin dst.width)) :
    r.fl = dst.rows * dst.width - (src.width + src.pads + (2 * src.foldRounds + 1) + src.pads) := by
  have e := switch_fill_card _ r
  simp only [Fintype.card_prod, Fintype.card_fin, Rung.foldShape] at e
  omega

/-- Installed extension-element switch fill counts for all three switch transitions of
`ZK60.J.tower` (`15823, 771, 773`) and `blockTowerV2` (`32203, 735, 771`). -/
def switchFillTriple (a b c d : Rung) : ℕ × ℕ × ℕ :=
  let cap (x y : Rung) := y.rows * y.width - (x.width + x.pads + (2 * x.foldRounds + 1) + x.pads)
  (cap a b, cap b c, cap c d)

theorem installed_switch_fill_counts :
    switchFillTriple ZK60.J.sourceRung ZK60.J.w2 ZK60.J.w3 ZK60.J.tower.base = (15823, 771, 773) ∧
    switchFillTriple firstRungV2 w2V2 w3V2 baseV2 = (32203, 735, 771) := by decide

/-- First-stage shift preserving the exact shared switch filler `a.2 : Fin fl → F` passed into
`carryCells` (via `laterView_shift` with shift `(Δ, 0)`). -/
theorem stage_with_fill {F : Type} [Field F] {r n q N Q k fl : ℕ}
    (P : LaterPub F r n q N) (G : (Fin r → Fin n → F) → ℕ → F × F × F)
    (hq : q ≤ Q) (hX : Function.Injective P.X) (hz : ∀ j, P.X j ^ n - 1 ≠ 0)
    (hmn : 2 * k + 1 ≤ n) (h2 : (2 : F) ≠ 0) (hk : 1 ≤ k)
    (hG : ∀ D, FoldChain k P.rho (G D) (rowClaim P.w D) (∑ j, P.cf j * rowFold P.L D j)) :
    StageShift (fun D (a : LaterCoins F r Q k × (Fin fl → F)) => (a.2, laterView P G D a.1))
      (rowClaim P.w) (fun D a => carryCells P D a.1 a.2) (fun x => ∑ y, batWeight P y * x y) where
  shift D D' hD := by
    obtain ⟨Δ, hΔ⟩ := laterView_shift (fl := fl) P G hq hX hz hmn h2 hk hG D D' hD
    refine ⟨(Δ, 0), fun a => ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.snd_add, add_zero]
      exact congrArg (fun v => (a.2, v)) (hΔ a.1).1
    · simp only [Prod.fst_add, Prod.snd_add, add_zero]
      exact (hΔ a.1).2 a.2

/-- **Shared-sample first-switch filler + full tower view hiding**: on ONE tower coin sample `z`,
the joint output `(z.1.2, (ChainAt.cons r rest).view D z)` — exposing the exact extension-field
switch filler committed in W2 alongside the full tower view — depends on `D` only through
`(ChainAt.cons r rest).claim D`. -/
theorem tower_with_first_fill {F : Type} [Field F] [Fintype F]
    {a : FoldShape} {l : List FoldShape} {c : BaseShape}
    (r : RungAt F a (NextIdx l c)) (rest : ChainAt F l c) (h2 : (2 : F) ≠ 0)
    (hok : (ChainAt.cons r rest).Ok) :
    LawHides (fun D (z : (ChainAt.cons r rest).Coins) => (z.1.2, (ChainAt.cons r rest).view D z))
      (ChainAt.cons r rest).claim := by
  obtain ⟨hq, hX, hz, hmn, hk, hG, hn, ht⟩ := hok
  have tail := (rest.lawHides h2 ht).comap
    (fun x : Cells a.n a.Q a.k r.fl → F => toHead l c (fun i => x (r.e i)))
  have joint := (stage_with_fill (fl := r.fl) r.P r.G hq hX hz hmn h2 hk hG).cons
    (tail.congr (fun x => claim_toHead_layout rest r.P r.e hn x))
  exact joint.comp_view (fun v => (v.1.1, (v.1.2, v.2)))

/-- `jointTower_chainOk` yields `(ChainAt.cons rJ restJ).Ok` from coset and honest premises. -/
theorem jointTower_ok_of_coset {F : Type} [Field F] {h : F} (h0 : h ≠ 0)
    (rJ : RungAt F ZK60.J.sourceRung.foldShape
      (NextIdx ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape))
    (restJ : ChainAt F ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (hcos : (ChainAt.cons rJ restJ).Coset h) (hhon : (ChainAt.cons rJ restJ).Honest) :
    (ChainAt.cons rJ restJ).Ok := by
  have hok := jointTower_chainOk
  simp only [TowerGeom.chainOk, Bool.and_eq_true] at hok
  exact (ChainAt.cons rJ restJ).ok_of_coset h0
    (shapesOk_of_rungs ZK60.J.tower.base hok.2 ZK60.J.tower.folded hok.1) hcos hhon

/-- `blockTowerV2_chainOk` yields `(ChainAt.cons rB restB).Ok` from coset and honest premises. -/
theorem blockTowerV2_ok_of_coset {F : Type} [Field F] {h : F} (h0 : h ≠ 0)
    (rB : RungAt F firstRungV2.foldShape
      (NextIdx ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape))
    (restB : ChainAt F ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape)
    (hcos : (ChainAt.cons rB restB).Coset h) (hhon : (ChainAt.cons rB restB).Honest) :
    (ChainAt.cons rB restB).Ok := by
  have hok := blockTowerV2_chainOk
  simp only [TowerGeom.chainOk, Bool.and_eq_true] at hok
  exact (ChainAt.cons rB restB).ok_of_coset h0
    (shapesOk_of_rungs blockTowerV2.base hok.2 blockTowerV2.folded hok.1) hcos hhon

/-! ## 4. Vector `CoinShift`, `StageShift`, and joint hiding with shared W2 switch fill -/

/-- Executable vector evaluation of `n` `SelectedTerminal`s on ideal fresh `GF × GF` mask pairs,
viewed in `K`. -/
def execTerminals {K : Type} [Field K] [Algebra GF K] {n : ℕ} (U : K)
    (ts : Fin n → SelectedTerminal) (m : Fin n → GF × GF) : Fin n → K :=
  fun i => ((ts i).value (pairToFp2 (m i))).toK U

/-- Public challenge schedule shared by two witnesses `d, d'`. -/
def SameChallenges {n : ℕ} (ts ts' : Fin n → SelectedTerminal) : Prop :=
  ∀ i, (ts i).before = (ts' i).before ∧ (ts i).own = (ts' i).own ∧ (ts i).after = (ts' i).after

theorem SameChallenges.challenges_eq {n : ℕ} {ts ts' : Fin n → SelectedTerminal}
    (h : SameChallenges ts ts') (i : Fin n) : (ts i).challenges = (ts' i).challenges := by
  rcases h i with ⟨hb, ho, ha⟩
  simp [SelectedTerminal.challenges, hb, ho, ha]

/-- **Vector `CoinShift` for executable `SelectedTerminal`s.** -/
theorem execTerminals_coinShift {K : Type} [Field K] [Algebra GF K] {Dt : Type} {n : ℕ}
    (hK : Module.finrank GF K = 2) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (ts : Dt → Fin n → SelectedTerminal)
    (heval : ∀ d i, (ts d i).eval.Canon)
    (hok : ∀ d i, ChallengesOk (ts d i))
    (hpub : ∀ d d', SameChallenges (ts d) (ts d')) :
    CoinShift (fun d (m : Fin n → GF × GF) => execTerminals U (ts d) m) (fun _ : Dt => ()) where
  shift d d' _ := by
    let cd : Fin n → K := fun i => (Block.oneMinusProd (ts d i).challenges).toK U
    let cm : Fin n → K := fun i => (Block.maskCoef (ts d i).challenges (ts d i).before.length).toK U
    have hcm : ∀ i, cm i ≠ 0 := fun i => (selectedTerminal_maskCoef_ne_zero U hU (ts d i) (hok d i)).2.2
    obtain ⟨Δ, hΔ⟩ := (compactTerminals_coinShift hK hU seven_not_square cd hcm).shift
      (fun i => (ts d i).eval.toK U) (fun i => (ts d' i).eval.toK U) rfl
    refine ⟨Δ, fun m => ?_⟩
    funext i
    have hrew1 : execTerminals U (ts d) m i =
        compactTerminals U cd cm (fun j => (ts d j).eval.toK U) m i :=
      selectedTerminal_toK_eq_compactTerminal U hU (ts d i) (heval d i) (hok d i).1 (m i)
    have hrew2 : execTerminals U (ts d') (m + Δ) i =
        compactTerminals U cd cm (fun j => (ts d' j).eval.toK U) (m + Δ) i := by
      have hsc := hpub d d' i
      have hch : (ts d' i).challenges = (ts d i).challenges := (SameChallenges.challenges_eq (hpub d d') i).symm
      have hbl : (ts d' i).before.length = (ts d i).before.length := by rw [hsc.1]
      rw [execTerminals, selectedTerminal_toK_eq_compactTerminal U hU (ts d' i) (heval d' i) (hok d' i).1 ((m + Δ) i)]
      simp only [compactTerminals, cd, cm, hch, hbl]
    rw [hrew1, hrew2]
    exact congrFun (hΔ m) i

/-- **Executable `StageShift` lifting `execTerminals` into any downstream tower.** -/
theorem execTerminals_stageShift {K : Type} [Field K] [Algebra GF K] {Dt Next NPub : Type} {n : ℕ}
    (hK : Module.finrank GF K = 2) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (ts : Dt → Fin n → SelectedTerminal)
    (heval : ∀ d i, (ts d i).eval.Canon)
    (hok : ∀ d i, ChallengesOk (ts d i))
    (hpub : ∀ d d', SameChallenges (ts d) (ts d'))
    (buildMat : Dt → (Fin n → GF × GF) → Next)
    (claim : Next → NPub)
    (claimOf : (Fin n → K) → NPub)
    (hclaim : ∀ d m, claim (buildMat d m) = claimOf (execTerminals U (ts d) m)) :
    StageShift (fun d (m : Fin n → GF × GF) => execTerminals U (ts d) m)
      (fun _ : Dt => ()) buildMat claim where
  shift d d' _ := by
    obtain ⟨Δ, hΔ⟩ := (execTerminals_coinShift hK U hU ts heval hok hpub).shift d d' rfl
    refine ⟨Δ, fun m => ⟨hΔ m, ?_⟩⟩
    rw [hclaim d m, hclaim d' (m + Δ), hΔ m]

/-- The J8 unused-word filler count matches J9's schedule constant `jJointMaskFiller = 524,180`. -/
theorem pairFillerCount_eq_jJointMaskFiller : pairFillerCount = jJointMaskFiller := rfl

private theorem opaque_prod_law_eq {A B V₁ V₂ : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f f' : A → V₁) (g g' : B → V₂)
    (hf : (PMF.uniformOfFintype A).map f = (PMF.uniformOfFintype A).map f')
    (hg : (PMF.uniformOfFintype B).map g = (PMF.uniformOfFintype B).map g') :
    (PMF.uniformOfFintype (A × B)).map (fun z => (f z.1, g z.2))
      = (PMF.uniformOfFintype (A × B)).map (fun z => (f' z.1, g' z.2)) :=
  Privacy.twoLevel_joint_law_eq f f' (fun _ => g) (fun _ => g') hf (fun _ => hg)

/-- **54-site executable J8 `SelectedTerminal` + shared W2 switch fill (`z.1.2`, `15,823` ext words)
+ 4-rung `ZK60.J.tower` view + 524,180 unused mask-row base-word filler joint law equality.** -/
theorem jExec54_and_boundaryTower_with_w2fill_joint_law_eq {K : Type} [Field K] [Fintype K] [Algebra GF K] {Dt : Type}
    (hK : Module.finrank GF K = 2) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (h2 : (2 : K) ≠ 0) (h : K) (hh : h ≠ 0)
    (rJ : RungAt K ZK60.J.sourceRung.foldShape
      (NextIdx ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape))
    (restJ : ChainAt K ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (hcosJ : (ChainAt.cons rJ restJ).Coset h) (hhonJ : (ChainAt.cons rJ restJ).Honest)
    (ts : Dt → Fin sites → SelectedTerminal)
    (heval : ∀ d i, (ts d i).eval.Canon)
    (hok : ∀ d i, ChallengesOk (ts d i))
    (hpub : ∀ d d', SameChallenges (ts d) (ts d'))
    (buildJ : Dt → (Fin sites → GF × GF) →
      HeadData K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)
    (batWJ : Fin sites → K)
    (hclaimJ : ∀ d m,
      (ChainAt.cons rJ restJ).claim (buildJ d m) = ∑ i : Fin sites, batWJ i * execTerminals U (ts d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype (((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins) ×
        (Fin pairFillerCount → GF))).map
        (fun z => ((execTerminals U (ts d) z.1.1,
          (z.1.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d z.1.1) z.1.2)), z.2))
      = (PMF.uniformOfFintype (((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins) ×
        (Fin pairFillerCount → GF))).map
        (fun z => ((execTerminals U (ts d') z.1.1,
          (z.1.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d' z.1.1) z.1.2)), z.2)) := by
  have hStage := execTerminals_stageShift hK U hU ts heval hok hpub buildJ
    (ChainAt.cons rJ restJ).claim (fun y => ∑ i : Fin sites, batWJ i * y i) hclaimJ
  have hDown := tower_with_first_fill rJ restJ h2 (jointTower_ok_of_coset hh rJ restJ hcosJ hhonJ)
  have hTower := (hStage.cons hDown) d d' rfl
  exact opaque_prod_law_eq
    (A := (Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins)
    (B := Fin pairFillerCount → GF)
    (fun z => (execTerminals U (ts d) z.1, (z.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d z.1) z.2)))
    (fun z => (execTerminals U (ts d') z.1, (z.2.1.2, (ChainAt.cons rJ restJ).view (buildJ d' z.1) z.2)))
    id id hTower rfl

/-- **155-site `/2` block tower + shared block W2 switch fill (`z.1.2`, `32,203` ext words)
+ 4-rung `blockTowerV2` view joint law equality.** -/
theorem jBlockTowerV2_with_w2fill_joint_law_eq {K : Type} [Field K] [Fintype K] [Algebra GF K] {Dt : Type}
    (hK : Module.finrank GF K = 2) {U : K} (hU : U ^ 2 = algebraMap GF K 7)
    (h2 : (2 : K) ≠ 0) (h : K) (hh : h ≠ 0)
    (rB : RungAt K firstRungV2.foldShape
      (NextIdx ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape))
    (restB : ChainAt K ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape)
    (hcosB : (ChainAt.cons rB restB).Coset h) (hhonB : (ChainAt.cons rB restB).Honest)
    (cd : Fin blkTowerSites → K) {cm : Fin blkTowerSites → K} (hcm : ∀ i, cm i ≠ 0)
    (evalOf : Dt → Fin blkTowerSites → K)
    (buildMat : Dt → (Fin blkTowerSites → GF × GF) →
      HeadData K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)
    (batW : Fin blkTowerSites → K)
    (hclaim : ∀ d m,
      (ChainAt.cons rB restB).claim (buildMat d m) =
        ∑ i : Fin blkTowerSites, batW i * compactTerminals U cd cm (evalOf d) m i)
    (d d' : Dt) :
    (PMF.uniformOfFintype ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d) z.1,
          (z.2.1.2, (ChainAt.cons rB restB).view (buildMat d z.1) z.2)))
      = (PMF.uniformOfFintype ((Fin blkTowerSites → GF × GF) × (ChainAt.cons rB restB).Coins)).map
        (fun z => (compactTerminals U cd cm (evalOf d') z.1,
          (z.2.1.2, (ChainAt.cons rB restB).view (buildMat d' z.1) z.2))) := by
  have hStage := compactTerminals_stageShift hK hU seven_not_square cd hcm evalOf buildMat
    (ChainAt.cons rB restB).claim (fun y => ∑ i : Fin blkTowerSites, batW i * y i) hclaim
  have hDown := tower_with_first_fill rB restB h2 (blockTowerV2_ok_of_coset hh rB restB hcosB hhonB)
  exact (hStage.cons hDown) d d' rfl

/-! ## 5. Discriminating negative control (`t.own = Fp2.zero` leaks `t.eval` deterministically) -/

/-- When `t.own = Fp2.zero` (violating `ChallengesOk`), the executable `SelectedTerminal.value`
completely ignores the mask pair `m` and deterministically equals `prod1m * t.eval`. -/
theorem selectedTerminal_zero_own_leaks {K : Type} [Field K] [Algebra GF K] (U : K)
    (hU : U ^ 2 = algebraMap GF K 7) (t : SelectedTerminal) (ht : t.eval.Canon)
    (hown : t.own = Fp2.zero) (m m' : GF × GF) :
    (t.value (pairToFp2 m)).toK U = (t.value (pairToFp2 m')).toK U := by
  rw [selectedTerminal_toK_closed U hU t (pairToFp2 m) ht (pairToFp2_canon m),
      selectedTerminal_toK_closed U hU t (pairToFp2 m') ht (pairToFp2_canon m')]
  have hcm0 : ZK60.J.cmFold (t.own.toK U) (t.after.map (fun e => e.toK U)) = 0 := by
    rw [hown, Fp2.toK_zero]
    unfold ZK60.J.cmFold
    have hfold : ∀ (ls : List K), ls.foldl (fun z e => z * (1 - e)) (0 : K) = 0 := by
      intro ls; induction ls with
      | nil => rfl
      | cons x xs ih => simp [List.foldl_cons, ih]
    exact hfold _
  simp [hcm0]

/-- Concrete separation: on `t.before = []`, `t.after = []`, `t.own = Fp2.zero`, two distinct
witness evaluations (`0` vs `1`) produce distinct terminal values for EVERY mask pair `m`. -/
theorem selectedTerminal_zero_own_separates (m : GF × GF) :
    let t0 : SelectedTerminal := ⟨[], 0, [], [], Fp2.zero, [], Fp2.zero⟩
    let t1 : SelectedTerminal := ⟨[], 0, [], [], Fp2.zero, [], Fp2.one⟩
    (t0.value (pairToFp2 m)).toK shdP_U ≠ (t1.value (pairToFp2 m)).toK shdP_U := by
  intro t0 t1
  have h0 : (t0.value (pairToFp2 m)).toK shdP_U = 0 := by
    rw [selectedTerminal_toK_closed shdP_U shdP_hU t0 (pairToFp2 m) Fp2.canon_zero (pairToFp2_canon m)]
    simp [t0, SelectedTerminal.challenges, ZK60.J.prod1m, ZK60.J.cmFold, Fp2.toK_zero]
  have h1 : (t1.value (pairToFp2 m)).toK shdP_U = 1 := by
    rw [selectedTerminal_toK_closed shdP_U shdP_hU t1 (pairToFp2 m) Fp2.canon_one (pairToFp2_canon m)]
    simp [t1, SelectedTerminal.challenges, ZK60.J.prod1m, ZK60.J.cmFold, Fp2.toK_zero, Fp2.toK_one]
  rw [h0, h1]
  exact zero_ne_one

/-! ## 6. Non-vacuity witness -/

private def sampleGoodTerm (ev : Fp2) : SelectedTerminal :=
  ⟨[], 0, [], [], ⟨Fp.ofGF (2 : GF), Fp.zero⟩, [], ev⟩

private theorem sampleGoodTerm_ok (ev : Fp2) : ChallengesOk (sampleGoodTerm ev) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [sampleGoodTerm, SelectedTerminal.challenges, List.nil_append, List.mem_singleton] at he
    subst he
    exact ⟨Fp.ofGF_canon _, Fp2.canon_zero.1⟩
  · simp only [sampleGoodTerm, SelectedTerminal.challenges, List.nil_append]
    decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := SelectedTerminal × SelectedTerminal
  premises p := ChallengesOk p.1 ∧ ChallengesOk p.2 ∧ p.1.eval.Canon ∧ p.2.eval.Canon
  honestAccepts p :=
    (PMF.uniformOfFintype (Fin 1 → GF × GF)).map (execTerminals shdP_U (fun _ => p.1))
      = (PMF.uniformOfFintype (Fin 1 → GF × GF)).map (execTerminals shdP_U (fun _ => p.2))

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(sampleGoodTerm Fp2.zero, sampleGoodTerm Fp2.one),
    ⟨sampleGoodTerm_ok _, sampleGoodTerm_ok _, Fp2.canon_zero, Fp2.canon_one⟩, ?_⟩
  let ts : Bool → Fin 1 → SelectedTerminal :=
    fun b _ => if b then sampleGoodTerm Fp2.one else sampleGoodTerm Fp2.zero
  have hcs := execTerminals_coinShift
    (K := shdP_K) ZK60.HonestShield.shdP_finrank shdP_U shdP_hU ts
    (fun b _ => by cases b <;> [exact Fp2.canon_zero; exact Fp2.canon_one])
    (fun b _ => by cases b <;> exact sampleGoodTerm_ok _)
    (fun b b' _ => by cases b <;> cases b' <;> exact ⟨rfl, rfl, rfl⟩)
  exact hcs.law_eq (d := false) (d' := true) rfl

end ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
