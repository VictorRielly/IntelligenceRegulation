/-
Honest completeness of the B6b tower, part 5: a later rung (`ProverTower.proveLater`).

On a TRUE incoming batch (`TrueBatch`: shape, canonical weights, the /2 zero-draw policy, `dot weights data =
target`) over an honestly committed W2 or W3 source, with the public geometry of the transition (`LaterGeoOk`, closed
numbers at J's shapes) and fresh switch coins of the right shapes (`SwitchCoinsOk`, sampler facts), the honest later
prover returns, and:
* the next rung's source is honestly committed;
* the verifier's `replay` accepts the rung with the batch the prover hands on;
* that batch is TRUE for the next rung's committed data.
No probability term: with `allowZero = true` no draw refuses.

Pieces: `commitRowsWith_ok` (an honest commitment passed the row checks), `draws_true` (the batching draws never
refuse), `later_col` / `later_cols` (the honest opened columns pass `laterCols` with `extColumn_genTarget`'s
readings), `switch_rowsOk` (the switch's rows pass `sourceRowsOk`), **`proveLater_complete`**.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerLaterK
import ZK60Formal.Lib.SegmentRun.JHonest.TowerFoldEnd
import ZK60Formal.Lib.SegmentRun.JHonest.ProverTower

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JHonest.TowerLater

open Finset
open ZK60 ZK60.Exec ZK60.B6b.TowerExec
open ZK60.B6b (uPre)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JHonest.ProverFold (maskCubeSum RoundState)
open ZK60.Lib.SegmentRun.JHonest.ProverTower
open ZK60.Lib.SegmentRun.JHonest.TowerColumn
open ZK60.Lib.SegmentRun.JHonest.TowerLaterK
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext (uPre_congr)
open private openAt afterSwitch from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wantMask extRows from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit

/-! ## 1. Facts of an honest commitment, and the batching draws -/

/-- An honest commitment passed the row checks. -/
theorem commitRowsWith_ok (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (uWords : ℕ) (src : SourceRows)
    (salts : ℕ → Dig) (o : OracleData) (h : commitRowsWith H tags s uWords src salts = some o) :
    sourceRowsOkWith s uWords src = true := by
  by_contra hne
  unfold commitRowsWith at h
  simp [hne] at h

/-- **The batching draws never refuse under `allowZero = true`**; the scalar, every pair's draws and the batched target
are canonical. -/
theorem foldl_drawStep_true (H : HIn → Dig) : ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg0 : Fp2) (ps0 : List (ℕ × Fp2 × Fp2))
    (t0 : Tr), tg0.Canon → (∀ p ∈ ps0, p.2.1.Canon ∧ p.2.2.Canon) →
    ∃ tg ps t, gs.foldl (drawStep H true) (some (tg0, ps0, t0)) = some (tg, ps, t) ∧ tg.Canon ∧
      ∀ p ∈ ps, p.2.1.Canon ∧ p.2.2.Canon
  | [], tg0, ps0, t0, h0, hp => ⟨tg0, ps0, t0, rfl, h0, hp⟩
  | g :: gs, tg0, ps0, t0, h0, hp => by
    rcases ha : t0.challengeFp2 H with ⟨a, t1⟩
    rcases hu : t1.challengeFp2 H with ⟨u, t2⟩
    have hac : a.Canon := by
      have := TowerTotal.challengeFp2_canon H t0
      rw [ha] at this
      exact (canon_iff _).mp this
    have huc : u.Canon := by
      have := TowerTotal.challengeFp2_canon H t1
      rw [hu] at this
      exact (canon_iff _).mp this
    have e : drawStep H true (some (tg0, ps0, t0)) g
        = some ((tg0.add (a.mul g.2.1)).add (u.mul g.2.2), ps0 ++ [(g.1, a, u)], t2) := by
      simp [drawStep, drawField, ha, hu]
    rw [List.foldl_cons, e]
    refine foldl_drawStep_true H gs _ _ _ (Fp2.canon_add _ _) (fun p hp' => ?_)
    rcases List.mem_append.mp hp' with h | h
    · exact hp p h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hac, huc⟩

theorem draws_true (H : HIn → Dig) (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∃ sc tg pairs t', draws H t label target gens true = some (sc, tg, pairs, t') ∧ sc.Canon ∧ tg.Canon ∧
      ∀ p ∈ pairs, p.2.1.Canon ∧ p.2.2.Canon := by
  rcases hs : (t.absorb H label (ascii "scalar,ordered-source-and-u")).challengeFp2 H with ⟨sc, t1⟩
  have hsc : sc.Canon := by
    have := TowerTotal.challengeFp2_canon H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
    rw [hs] at this
    exact (canon_iff _).mp this
  obtain ⟨tg, ps, t2, hf, htg, hps⟩ :=
    foldl_drawStep_true H gens (target.mul sc) [] t1 (Fp2.canon_mul _ _) (fun _ h => by cases h)
  refine ⟨sc, tg, ps, t2, ?_, hsc, htg, hps⟩
  unfold draws
  simp [drawField, hs, hf]

/-! ## 2. The honest opened columns -/

/-- `mapM` over `Option` on a cons. -/
theorem mapM_cons_some {α β : Type} (f : α → Option β) (x : α) (l : List α) (y : β) (ys : List β)
    (hx : f x = some y) (hl : l.mapM f = some ys) : (x :: l).mapM f = some (y :: ys) := by
  simp [List.mapM_cons, hx, hl]

section Cols

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)

/-- The facts of an honest W2/W3 source that the column readings use. -/
structure SrcFacts (s : Shp) (src : SourceRows) : Prop where
  dl : src.data.length = s.rows * s.width
  pl : src.pads.length = s.rows * s.pads
  ul : src.u.length = s.maskWords + s.pads
  can : ∀ x ∈ src.data ++ src.pads ++ src.u, x.Canon
  padsW : s.pads ≤ s.width
  dom : s.width + s.pads + 2 ≤ s.domain
  cl : s.codeLog ≤ 32
  w2 : s.width ≥ 2
  ck : s.checks > 0
  ckP : s.checks ≤ s.pads

theorem srcFacts_of (s : Shp) (hrole : s.role = .w2 ∨ s.role = .w3) (src : SourceRows)
    (h : sourceRowsOkWith s s.maskWords src = true) : SrcFacts s src := by
  have hm : wantMask s = true := by rcases hrole with h | h <;> simp [wantMask, h]
  simp only [sourceRowsOkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hm, if_true] at h
  obtain ⟨⟨⟨⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10⟩, -⟩, hc⟩, -⟩ := h
  exact ⟨h8, h9, h10, fun x hx => (canon_iff x).mp (hc x hx), h5, h7, h6, h1, h3, h4⟩

include hU in
/-- **One honest column of a later rung**: it opens, authenticates, and `genTarget` reads the row-weighted codewords
and U's codeword at the position. -/
theorem later_col (H : HIn → Dig) (tags : Role → MTag) (s : Shp) (hrole : s.role = .w2 ∨ s.role = .w3)
    (src : SourceRows) (salts : ℕ → Dig) (o : OracleData) (hc : commitRowsWith H tags s s.maskWords src salts = some o)
    (F : SrcFacts s src) (hmw : s.maskWords ≤ s.width) (point : List Fp2) (hp : ∀ x ∈ point, x.Canon) (q : ℕ)
    (hq : q < s.domain) :
    ∃ col fs uv, opening o q = some col ∧ authenticate H tags s o.root q col = true ∧
      genTarget ((List.range s.rows).map (eqW point)) s.rows col = some (fs, uv) ∧
      fs.toK U = ∑ r ∈ range s.rows, eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
        codeK U s q (rowOf src.data s.width r) (rowOf src.pads s.pads r) ∧
      uv.toK U = codeK U s q (uMsg s s.maskWords src.u) (src.u.drop s.maskWords) := by
  obtain ⟨col, ho, ha, hw⟩ := honest_opening H tags s s.maskWords src salts o q hc hq
  obtain ⟨fs, uv, hg, hfs, huv⟩ := extColumn_genTarget U hU s hrole s.maskWords src F.dl F.pl F.ul F.can hmw F.padsW
    (by have := F.dom; omega) F.cl q hq col hw (eqW point)
  refine ⟨col, fs, uv, ho, ha, hg, ?_, huv⟩
  rw [hfs]
  exact sum_congr rfl fun r _ => by rw [eqW_eqP U hU point hp r]

include hU in
/-- **The honest columns at the drawn positions**: `openAt` returns them, and `laterCols` passes them with the
readings of `later_col`. -/
theorem later_cols (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (hrole : T.src.role = .w2 ∨ T.src.role = .w3)
    (data : Committed) (salts : ℕ → Dig)
    (hc : commitRowsWith H tags T.src T.src.maskWords data.source salts = some data.oracle)
    (F : SrcFacts T.src data.source) (hmw : T.src.maskWords ≤ T.src.width) (point : List Fp2)
    (hp : ∀ x ∈ point, x.Canon) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < T.src.domain) →
      ∃ cols gens, openAt data pos = some cols ∧ cols.length = pos.length ∧
        laterCols H tags T data.oracle.root point pos cols = some gens ∧ gens.map Prod.fst = pos ∧
        ∀ g ∈ gens, g.2.1.toK U = ∑ r ∈ range T.src.rows,
            eqP (fun j => (point.getD j Fp2.zero).toK U) point.length r *
              codeK U T.src g.1 (rowOf data.source.data T.src.width r) (rowOf data.source.pads T.src.pads r) ∧
          g.2.2.toK U = codeK U T.src g.1 (uMsg T.src T.src.maskWords data.source.u)
            (data.source.u.drop T.src.maskWords)
  | [], _ => ⟨[], [], rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | q :: pos, hq => by
    obtain ⟨col, fs, uv, ho, ha, hgt, hfs, huv⟩ :=
      later_col U hU H tags T.src hrole data.source salts data.oracle hc F hmw point hp q (hq q List.mem_cons_self)
    obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
      later_cols H tags T hrole data salts hc F hmw point hp pos (fun q' h => hq q' (List.mem_cons_of_mem _ h))
    refine ⟨⟨q, col⟩ :: cols, (q, fs, uv) :: gens, ?_, by simp [hcl], ?_, by simp [hfst], ?_⟩
    · unfold openAt at hoa ⊢
      simp [List.mapM_cons, ho, hoa]
    · unfold laterCols at hlc ⊢
      rw [List.zip_cons_cons]
      exact mapM_cons_some _ _ _ _ _ (by simp [ha, hgt]) hlc
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨hfs, huv⟩
      · exact hrd g hg'

end Cols

/-! ## 3. The switch -/

/-- **The public geometry of a later transition** (`proveLater`, `switchPack`, `replay`): closed numbers at J's
shapes. -/
structure LaterGeoOk (nttLog : ℕ) (T : Trans) : Prop where
  srcRole : T.src.role = .w2 ∨ T.src.role = .w3
  nxtRole : T.nxt.role = .w3 ∨ T.nxt.role = .w4
  rows : T.src.rows > 1
  powGe : T.src.rows ≤ 2 ^ T.src.rowVars
  powLt : 2 ^ T.src.rowVars < 2 ^ 64
  maskW : T.src.maskWords ≤ T.src.width
  widthLt : T.src.width < 2 ^ 64
  ntt : T.src.codeLog ≤ nttLog
  carryLe : T.src.width + T.src.pads + (T.src.maskWords + T.src.pads) ≤ T.nxt.rows * T.nxt.width
  carryGt : (T.nxt.rows - 1) * T.nxt.width < T.src.width + T.src.pads + (T.src.maskWords + T.src.pads)
  nxtShape : T.nxt.width ≥ 2 ∧ T.nxt.rows > 0 ∧ T.nxt.checks > 0 ∧ T.nxt.checks ≤ T.nxt.pads ∧
    T.nxt.pads ≤ T.nxt.width ∧ T.nxt.codeLog ≤ 32 ∧ T.nxt.width + T.nxt.pads + 2 ≤ T.nxt.domain
  nxtPow : isPow2 T.nxt.width = true
  nxtMask : T.nxt.maskWords ≤ T.nxt.width

/-- **Fresh switch coins of the right shapes** (sampler facts): the unused data words fill the next rung's cells after
the carry, fresh pads per row, a fresh U (none at BASE), all canonical. -/
structure SwitchCoinsOk (T : Trans) (coins : SwitchCoins) : Prop where
  unused : T.src.width + T.src.pads + (T.src.maskWords + T.src.pads) + coins.unusedWords.length =
    T.nxt.rows * T.nxt.width
  pads : coins.freshPads.length = T.nxt.rows * T.nxt.pads
  freshU : coins.freshU.length = if T.nxt.role = .w4 then 0 else T.nxt.maskWords + T.nxt.pads
  canon : ∀ x ∈ coins.unusedWords ++ coins.freshPads ++ coins.freshU, x.Canon

/-- The switch's rows pass `sourceRowsOk` on any canonical carry of the right length. -/
theorem switch_rowsOk (nttLog : ℕ) (T : Trans) (G : LaterGeoOk nttLog T) (coins : SwitchCoins) (C : SwitchCoinsOk T coins)
    (carry : List Fp2) (hcl : carry.length = T.src.width + T.src.pads + (T.src.maskWords + T.src.pads))
    (hcc : ∀ x ∈ carry, x.Canon) :
    sourceRowsOk T.nxt ⟨carry ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ = true := by
  have hu : coins.freshU.length = if wantMask T.nxt then T.nxt.maskWords + T.nxt.pads else 0 := by
    rw [C.freshU]
    rcases G.nxtRole with h | h <;> simp [wantMask, h]
  have he : extRows T.nxt = true := by rcases G.nxtRole with h | h <;> simp [extRows, h]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := G.nxtShape
  unfold sourceRowsOk sourceRowsOkWith
  simp only [Bool.and_eq_true, decide_eq_true_eq, he, Bool.true_or, and_true, List.all_eq_true]
  refine ⟨⟨⟨g1, g2, g3, g4, g5, g6, g7, ?_, C.pads, hu⟩, G.nxtPow⟩, fun x hx => (canon_iff x).mpr ?_⟩
  · rw [List.length_append, hcl]
    exact C.unused
  · have h2 : x ∈ carry ∨ x ∈ coins.unusedWords ++ coins.freshPads ++ coins.freshU := by
      simp only [List.mem_append] at hx ⊢
      tauto
    rcases h2 with h | h
    · exact hcc x h
    · exact C.canon x h

/-! ## 4. A later rung -/

/-- **A true batch** for a rung's committed data: the rung's shape, canonical weights on its cells, the /2 zero-draw
policy, and the claim `dot weights data = target` holds. -/
structure TrueBatch (s : Shp) (data : List Fp2) (b : Batch) : Prop where
  rows : b.rows = s.rows
  width : b.width = s.width
  len : b.weights.length = s.rows * s.width
  can : ∀ x ∈ b.weights, x.Canon
  zero : b.allowZero = true
  holds : dot b.weights data = b.target

private theorem kAdj : ∃ (K : Type) (_ : Field K) (_ : Algebra GF K) (U : K), U ^ 2 = algebraMap GF K 7 := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)) :=
    ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun b hb =>
      seven_not_square b (by rw [← hb]; ring))⟩
  refine ⟨AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF), inferInstance, inferInstance,
    AdjoinRoot.root _, ?_⟩
  have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C 7 : Polynomial GF)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hr
  exact sub_eq_zero.mp hr

/-- The later prover's `start` (the prefix bind before `ε`), as `proveLater` writes it. -/
private abbrev laterStart (H : HIn → Dig) (T : Trans) (root : Dig) (batch : Batch) :
    Fp2 → Option (Fp2 × Fp2 × Tr) := fun sum =>
  (drawField H (laterT0 H T root batch ⟨root, ⟨sum, []⟩, []⟩) batch.allowZero).bind fun x =>
    some (x.1, sum.add (x.1.mul batch.target), x.2)

private theorem take_getD (u : List Fp2) (m j : ℕ) (hj : j < m) : (u.take m).getD j Fp2.zero = u.getD j Fp2.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]

/-- **A later rung is complete.** On a true incoming batch over an honestly committed W2/W3 source, with the
transition's public geometry and well-shaped switch coins, `proveLater` returns; the next source is honestly
committed; `replay` accepts the rung with the handed-on batch; that batch is true for the next committed data. -/
theorem proveLater_complete (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (data : Committed)
    (salts : ℕ → Dig) (batch : Batch) (coins : SwitchCoins) (G : LaterGeoOk nttLog T) (C : SwitchCoinsOk T coins)
    (hc : commitRows H tags T.src data.source salts = some data.oracle)
    (B : TrueBatch T.src data.source.data batch) :
    ∃ proof next b, proveLater H tags nttLog T data batch coins = some (proof, next, b) ∧
      commitRows H tags T.nxt next.source coins.salts = some next.oracle ∧
      replay H tags nttLog T data.oracle.root batch proof = some b ∧
      proof.nextRoot = next.oracle.root ∧ TrueBatch T.nxt next.source.data b := by
  obtain ⟨K, _, _, U, hU⟩ := kAdj
  have hsh : data.oracle.shape = T.src := (commitRowsWith_rows H tags T.src _ _ _ _ hc).2
  have F := srcFacts_of T.src G.srcRole data.source (commitRowsWith_ok H tags _ _ _ _ _ hc)
  have hDc : ∀ x ∈ data.source.data, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hPc : ∀ x ∈ data.source.pads, x.Canon := fun x hx =>
    F.can x (List.mem_append_left _ (List.mem_append_right _ hx))
  have huc : ∀ x ∈ data.source.u, x.Canon := fun x hx => F.can x (List.mem_append_right _ hx)
  have hul' : (data.source.u.take T.src.maskWords).length = T.src.maskWords := by
    rw [List.length_take, F.ul]
    omega
  have hmwv : T.src.maskWords = 1 + 2 * T.src.rowVars := rfl
  -- the fold
  rcases hch : (laterT0 H T data.oracle.root batch ⟨data.oracle.root,
      ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), []⟩, []⟩).challengeFp2 H with ⟨eps, tr⟩
  have hStart : laterStart H T data.oracle.root batch (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords))
      = some (eps, (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add (eps.mul batch.target), tr) := by
    dsimp only [laterStart]
    rw [B.zero, (TowerTotal.drawField_true_total H _).1, hch]
    rfl
  have hTarget : (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add (eps.mul batch.target) =
      (eps.mul (dot batch.weights data.source.data)).add
        (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)) := by
    apply Fp2.toK_injective U hU (Fp2.canon_add _ _) (Fp2.canon_add _ _)
    rw [Fp2.toK_add U _ _ (FoldTotal.maskCubeSum_canon _ _) (Fp2.canon_mul _ _),
      Fp2.toK_add U _ _ (Fp2.canon_mul _ _) (FoldTotal.maskCubeSum_canon _ _), B.holds]
    ring
  have hCan : (batch.weights ++ data.source.data ++ data.source.pads ++ data.source.u.take T.src.maskWords).all
      canon = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [canon_iff]
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact B.can x hx
    · exact hDc x hx
    · exact hPc x hx
    · exact huc x (List.mem_of_mem_take hx)
  obtain ⟨words, fold, hpf, hwl, hfr, hptl, hcoef, hdat, hpads, hdl, hpl, hfc, -, -, hsumK⟩ :=
    TowerFoldEnd.proveMaskedFold_end H T.src batch.weights data.source.data data.source.pads
      (data.source.u.take T.src.maskWords) (laterStart H T data.oracle.root batch) G.rows
      (by have := F.w2; omega) (by have := F.ck; have := F.ckP; omega) G.powGe G.powLt B.len F.dl F.pl hul' hCan
      eps _ tr hStart hTarget
  have hptc : ∀ x ∈ fold.point, x.Canon := by
    obtain ⟨xs, hxs, -, hxc, -⟩ := foldRounds_coeff H words [] _ tr _ _ _ _ _ hfr
    rw [hxs, List.nil_append]
    exact hxc
  -- the switch and the next commitment
  have hfdc : ∀ x ∈ fold.data ++ fold.pads, x.Canon := fun x hx => (canon_iff x).mp (List.all_eq_true.mp hfc x hx)
  have hcarryL : (fold.data ++ fold.pads ++ data.source.u).length =
      T.src.width + T.src.pads + (T.src.maskWords + T.src.pads) := by
    rw [List.length_append, List.length_append, hdl, hpl, F.ul]
  have hcarryC : ∀ x ∈ fold.data ++ fold.pads ++ data.source.u, x.Canon := fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hfdc x h
    · exact huc x h
  have hrow := switch_rowsOk nttLog T G coins C _ hcarryL hcarryC
  have hpack := TowerTotal.switchPack_total T.src T.nxt fold data.source.u coins hdl hpl F.ul
    (by rw [hcarryL]; exact G.carryLe) (by rw [hcarryL]; exact G.carryGt) hrow
  obtain ⟨o, hco, -, -⟩ := commitRowsWith_total H tags T.nxt T.nxt.maskWords
    ⟨fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩ coins.salts hrow
    (fun _ => G.nxtMask)
  set next : Committed :=
    ⟨⟨fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords, coins.freshPads, coins.freshU⟩, o⟩ with hnext
  have hAS : afterSwitch H tags data T.nxt fold coins = some next := by
    unfold afterSwitch
    rw [hsh, hpack]
    simp only [Option.bind_eq_bind, Option.bind_some, commitSource, commitRows]
    rw [hco]
    rfl
  -- the positions and the opened columns
  obtain ⟨pos, t3, hidx, -, hposlt, -⟩ := TowerTotal.challengeIndices_pow2_total H
    (fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") o.root.toList) T.src.checks T.src.codeLog
  obtain ⟨cols, gens, hoa, hcl, hlc, hfst, hrd⟩ :=
    later_cols U hU H tags T G.srcRole data salts hc F G.maskW fold.point hptc pos hposlt
  -- the batching draws and the generator weights
  obtain ⟨sc, dtarget, pairs, t4, hdr, hscC, htgC, hpc⟩ :=
    draws_true H (laterT3 H t3 fold.sum gens) (ascii "b6b-later-bat-weights") fold.sum gens
  obtain ⟨hpfst, htgK⟩ := draws_target_toK H U hU _ _ _ gens true sc dtarget pairs t4 hdr
  have hposDom : ∀ p ∈ pairs, p.1 < T.src.domain := by
    intro p hp
    have hm : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
    rw [hpfst, hfst] at hm
    exact hposlt _ hm
  obtain ⟨w, hw⟩ := ZK60.Lib.SegmentRun.JTowerSound.LaterHw.gw_some nttLog T.src T.src.maskWords T.nxt pairs G.ntt
    (by have := G.carryLe; omega) hposDom
  -- the verifier's replay
  set proof : LaterP := ⟨o.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), words⟩, cols⟩
    with hproof
  set b : Batch :=
    ⟨T.nxt.rows, T.nxt.width, laterWeights T.src w fold.coeff fold.point sc eps, dtarget, t4, batch.allowZero⟩
    with hb
  have hrep : replay H tags nttLog T data.oracle.root batch proof = some b := by
    refine (replay_eq_some_iff H tags nttLog T data.oracle.root batch proof b).mpr
      ⟨hwl, ⟨B.width, B.rows⟩, (canon_iff _).mpr (FoldTotal.maskCubeSum_canon _ _), eps, tr, ?_, B.len,
        fold.point, fold.sum, fold.tr, fold.coeff, hfr, pos, t3, hidx, hcl.symm, gens, hlc, sc, dtarget, pairs, t4,
        ?_, w, hw, rfl⟩
    · rw [B.zero, (TowerTotal.drawField_true_total H _).1]
      exact congrArg some hch
    · rw [B.zero]
      exact hdr
  -- the handed-on batch is true
  obtain ⟨hwlen, hwc, -⟩ := dotK_generatorWeights U nttLog T.src T.src.maskWords T.nxt pairs w hw hpc
  have hcfl : fold.coeff.length = T.src.width := by
    rw [hcoef]
    exact (coeff_padded_toK U hU T.src batch.weights fold.point hptl B.len G.powGe B.can).1
  have hLWl : (laterWeights T.src w fold.coeff fold.point sc eps).length = T.nxt.rows * T.nxt.width := by
    rw [ZK60.Lib.SegmentRun.JTowerSound.LaterHw.laterWeights_length _ _ _ _ _ _ (by rw [hcfl, hwlen]; have := G.carryLe; omega)
      (by rw [hwlen, hptl]; have := G.carryLe; omega), hwlen]
  have hYl : (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords).length = T.nxt.rows * T.nxt.width := by
    rw [List.length_append, hcarryL]
    exact C.unused
  have hholds : dot (laterWeights T.src w fold.coeff fold.point sc eps)
      (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords) = dtarget := by
    obtain ⟨hdK, hdC⟩ := ZK60.B6b.TowerExec.toK_dot U hU (laterWeights T.src w fold.coeff fold.point sc eps)
      (fold.data ++ fold.pads ++ data.source.u ++ coins.unusedWords) (by rw [hLWl, hYl])
    apply Fp2.toK_injective U hU hdC htgC
    rw [hdK]
    have hS : fold.sum.toK U = eps.toK U * (dot fold.coeff fold.data).toK U +
        uPre (fun j => (data.source.u.getD j Fp2.zero).toK U) (fun j => (fold.point.getD j Fp2.zero).toK U)
          fold.point.length := by
      rw [hsumK K U hU]
      congr 1
      refine uPre_congr _ _ _ _ _ (fun j hj => ?_) (fun _ _ => rfl)
      have hj' : j < T.src.maskWords := by rw [hmwv, ← hptl]; exact hj
      rw [take_getD _ _ _ hj']
    have key := later_next_K U hU T.src T.nxt nttLog data.source.data data.source.pads data.source.u batch.weights
      fold.point coins.unusedWords w pairs gens sc eps fold.sum dtarget F.dl F.pl F.ul B.len hDc hPc B.can hptl
      G.powGe G.maskW G.widthLt (by rw [← hcoef, ← hdat]; exact hS) hw hpc hscC hpfst (fun g hg => hrd g hg) htgK
    rw [← hcoef, ← hdat, ← hpads] at key
    exact key
  refine ⟨proof, next, b, ?_, hco, hrep, rfl, ⟨rfl, rfl, hLWl, laterWeights_canon _ _ _ _ _ _ hwc, B.zero, hholds⟩⟩
  unfold proveLater
  simp only [guard, if_pos (show data.oracle.shape = T.src ∧ batch.rows = T.src.rows ∧ batch.width = T.src.width from
    ⟨hsh, B.rows, B.width⟩), Option.bind_eq_bind, Option.bind_some, pure]
  rw [hpf]
  simp only [Option.bind_some]
  rw [hAS]
  simp only [Option.bind_some]
  have hidx' : (fold.tr.absorb H (ascii "b6b-later-bind-next-before-old-positions") next.oracle.root.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3) := hidx
  rw [hidx']
  simp only [Option.bind_some]
  rw [hoa]
  simp only [Option.bind_some]
  have hrep' : replay H tags nttLog T data.oracle.root batch
      ⟨next.oracle.root, ⟨maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords), words⟩, cols⟩ = some b := hrep
  rw [hrep']
  rfl

/-! ## 5. Non-vacuity: a concrete W2 → W3 rung on which every premise holds, and the honest prover returns -/

private def tlH : HIn → Dig := fun _ => ⟨List.replicate 32 0, by simp⟩
private def tlTags : Role → MTag := fun _ => .legacy
private def tlFp (i : ℕ) : Fp2 := Fp2.fromBase (Fp.new (UInt64.ofNat i))
private def tlT : Trans := ⟨⟨.w2, 2, 8, 1, 1, 4⟩, ⟨.w3, 2, 8, 1, 1, 4⟩⟩
private def tlSrc : SourceRows :=
  ⟨(List.range 16).map (fun i => tlFp (i + 1)), [tlFp 3, tlFp 5], [tlFp 7, tlFp 11, tlFp 13, tlFp 17]⟩
private def tlSalts : ℕ → Dig := fun _ => ⟨List.replicate 32 1, by simp⟩
private def tlCoins : SwitchCoins :=
  ⟨[tlFp 21, tlFp 23, tlFp 27], [tlFp 31, tlFp 33], [tlFp 37, tlFp 39, tlFp 41, tlFp 43], tlSalts⟩
private def tlBatch : Batch :=
  ⟨2, 8, List.replicate 16 Fp2.zero, dot (List.replicate 16 Fp2.zero) tlSrc.data, Tr.new tlH [], true⟩

private theorem tlGeo : LaterGeoOk 5 tlT :=
  ⟨Or.inl rfl, Or.inl rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem tlCoinsOk : SwitchCoinsOk tlT tlCoins := ⟨by decide, by decide, by decide, by decide⟩

private theorem tlBatchOk : TrueBatch tlT.src tlSrc.data tlBatch :=
  ⟨rfl, rfl, rfl, fun x hx => by
    have hx' : x ∈ List.replicate 16 Fp2.zero := hx
    rw [List.mem_replicate] at hx'
    rw [hx'.2]
    decide, rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Committed
  premises c := c.source = tlSrc ∧ commitRows tlH tlTags tlT.src c.source tlSalts = some c.oracle ∧
    LaterGeoOk 5 tlT ∧ SwitchCoinsOk tlT tlCoins ∧ TrueBatch tlT.src c.source.data tlBatch
  honestAccepts c := (proveLater tlH tlTags 5 tlT c tlBatch tlCoins).isSome = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  obtain ⟨o, ho, -, -⟩ := commitRowsWith_total tlH tlTags tlT.src tlT.src.maskWords tlSrc tlSalts (by decide)
    (fun _ => by decide)
  have hp : nonVacuitySpec.premises ⟨tlSrc, o⟩ := ⟨rfl, ho, tlGeo, tlCoinsOk, tlBatchOk⟩
  refine ⟨⟨tlSrc, o⟩, hp, ?_⟩
  obtain ⟨proof, next, b, hpl, -⟩ := proveLater_complete tlH tlTags 5 tlT ⟨tlSrc, o⟩ tlSalts tlBatch tlCoins tlGeo
    tlCoinsOk ho tlBatchOk
  show (proveLater tlH tlTags 5 tlT ⟨tlSrc, o⟩ tlBatch tlCoins).isSome = true
  rw [hpl]
  rfl

end ZK60.Lib.SegmentRun.JHonest.TowerLater
