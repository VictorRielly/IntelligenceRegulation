/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (d), session 11:
**segment 3's readers return the executable's values** on the chain through segment 2.

Segment 3 of `segsJ` (`SegJ.lean`) reads, off the chain through segment 2, `ε` (`epsJ`), the batched target (`tgtJ`),
the fold rounds' point and final target (`ptJ`), the positions (`posJ`) and the old columns' pairs (`gensJ`). On the
executable run (`SegExec.exec_seg2_chain`: the chain's segment-2 entries carry the run's trace) these are the values
`firstBlockReplay` computes:

* `trace_s2` (the digests of segment 2's run, in parts: the two absorbs, `ε`'s squeeze, the fold rounds, the W2 root,
  the positions);
* `foldTr_odd`, `foldDigs_length`, `range_filterMap` (the fold rounds' squeeze digests are every second entry);
* `mapM_mono`, **`oldCols_gens`** (an accepting `oldCols` gives the guard-free pairs `gensJ` computes);
* **`readers_dig`**: on a chain `τ₁ ++ ext` with `|τ₁| = n1J` and `ext`'s digests segment 2's trace, `epsJ`, `ptJ`,
  `posJ`, `gensJ` are the executable's `ε`, `(point, ptarget)`, positions and pairs (given `tgtJ` is the target);
* **`readers_seg2`**: the same on the nest chain of segments 1 and 2 at the executable's target, with `tgtJ` the
  executable's target (`tgtJ_seg1`).

No probability bound. Witness `nonVacuity`: `range_filterMap` at `[5, 6]` (the reader `j ↦ [5, 6][j]?` recovers the
list) and `mapM_mono` at a concrete pair of maps (`some` on `1` for both, the second also on `2`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegExec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (NIt NItB nestEncB firstT0 firstStartT foldRounds advance firstOpeningProfile oldCols srcCol
  eqW drawFields claimBatch)

section SegPt

/-- **A reader that returns a list's entries recovers the list** over `range`. -/
theorem range_filterMap {α : Type} : ∀ (l : List α) (g : ℕ → Option α), (∀ j, j < l.length → g j = l[j]?) →
    (List.range l.length).filterMap g = l
  | [], _, _ => rfl
  | a :: l, g, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, h 0 (by simp), List.getElem?_cons_zero]
    dsimp only
    rw [List.filterMap_map]
    congr 1
    exact range_filterMap l (g ∘ Nat.succ) (fun j hj => by
      rw [Function.comp_apply, h (j + 1) (by simp; omega), List.getElem?_cons_succ])

/-- `mapM` is monotone in its map: wherever `f` returns `some b`, so does `g`. -/
theorem mapM_mono {α β : Type} (f g : α → Option β) (hfg : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) (bs : List β), l.mapM f = some bs → l.mapM g = some bs
  | [], bs, h => h
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h ⊢
    rcases hf : f a with _ | b
    · rw [hf] at h
      cases h
    · rcases hl : l.mapM f with _ | bs'
      · rw [hf, hl] at h
        cases h
      · rw [hf, hl] at h
        rw [hfg a b hf, mapM_mono f g hfg l bs' hl]
        exact h

variable (H : HIn → Dig)

/-- **An accepting `oldCols` gives the guard-free pairs**: per position and column, `srcCol` of A's then H's words at
the point. -/
theorem oldCols_gens (tags : ZK60.B6b.TowerExec.Role → MTag) (G : ZK60.B6b.TowerExec.FirstGeo) (aRoot hRoot : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List ZK60.B6b.TowerExec.OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldCols H tags G aRoot hRoot point pos cols = some gens) :
    (List.zip pos cols).mapM (fun x =>
      (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
        (x.2.a.words ++ x.2.h.words)).map (fun fu => (x.1, fu.1, fu.2))) = some gens := by
  unfold oldCols at h
  refine mapM_mono _ _ (fun x b hx => ?_) _ _ h
  simp only [guard] at hx
  split_ifs at hx
  all_goals try cases hx
  rcases hs : srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
    (x.2.a.words ++ x.2.h.words) with _ | fu
  · rw [hs] at hx
    cases hx
  · rw [hs] at hx
    exact hx

/-- The fold rounds' digests: every second one (the squeezes) is `foldDigs`'. -/
theorem foldTr_odd : ∀ (ms : List (Fp2 × Fp2)) (t : Tr) (j : ℕ), j < ms.length →
    ((opTrace H t (Link.stpsOps (foldStps (ms.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2])))))).map
      Prod.snd)[2 * j + 1]? = (foldDigs H ms t)[j]?
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | m :: ms, t, j, hj => by
    rw [List.map_cons, foldStps_cons]
    simp only [opTrace, List.map_cons, foldDigs]
    rcases j with _ | j
    · rfl
    · rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ]
      exact foldTr_odd ms _ j (by simp only [List.length_cons] at hj; omega)

theorem foldDigs_length : ∀ (ms : List (Fp2 × Fp2)) (t : Tr), (foldDigs H ms t).length = ms.length
  | [], _ => rfl
  | m :: ms, t => by
    simp only [foldDigs, List.length_cons]
    rw [foldDigs_length ms]

variable {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)

/-- **Segment 2's run's digests, in parts**: the two absorbs, `ε`'s squeeze, the fold rounds, the W2 root, the
positions (at the executable's `ε` transcript `t2` and fold result `r`). -/
theorem trace_s2 (P : JSegP) (o : JHd) (T1 : Tr) (tgt eps : Fp2) (t2 : Tr)
    (heps : (runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])).challengeFp2 H = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r) :
    (opTrace H T1 (Link.stpsOps (s2 P o tgt))).map Prod.snd
      = (opTrace H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
          .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])).map Prod.snd
        ++ ([((runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
              .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])).squeeze H).1]
          ++ ((opTrace H t2 (Link.stpsOps (foldStps (foldAb o)))).map Prod.snd
            ++ ((r.2.2.1.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).state
              :: (opTrace H (r.2.2.1.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList)
                (List.replicate P.m2 Op.squeeze)).map Prod.snd))) := by
  have h2 : (runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]) |>.squeeze H).2 = t2 := by
    have := congrArg Prod.snd heps
    dsimp only at this
    rw [← this]
    rfl
  rw [ops_s2, ZK60.Exec.Block.opTrace_append, ZK60.Exec.Block.opTrace_append, ZK60.Exec.Block.opTrace_append]
  simp only [List.map_append]
  have hr : runOps H (runOps H (runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])) [Op.squeeze])
      (Link.stpsOps (foldStps (foldAb o))) = r.2.2.1 := by
    rw [foldRounds_tr H _ _ _ _ _ r hfr, ← h2]
    rfl
  have hq : runOps H (runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])) [Op.squeeze] = t2 := h2
  rw [hr, hq]
  rfl


/-- A window past a prefix: the window of the suffix. -/
theorem digsAt_shift {It D : Type} (X Y : List (It × D)) (k n : ℕ) :
    digsAt (X ++ Y) (X.length + k) n = digsAt Y k n := by
  unfold digsAt
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- An entry past a prefix, read through its digest. -/
theorem getElem?_shift {It D : Type} (X Y : List (It × D)) (k : ℕ) :
    ((X ++ Y)[X.length + k]?).map Prod.snd = (Y.map Prod.snd)[k]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map]

variable (R : List UInt8 → Bool) (L : ℕ)

/-- **Item 3 (d), on digests: segment 3's readers return the executable's values.** On a chain `τ₁ ++ ext` with
`|τ₁| = n1J` whose `ext` carries the digests of segment 2's run from `T1` at the target `tgt` (and `tgtJ` reads `tgt`):
`epsJ` is the executable's `ε` (the squeeze after the target and mask-sum absorbs), `ptJ` the accepting fold rounds'
point and final target, `posJ` the accepting `challengeIndices`' positions (`m2 = idxCnt checks checks`). -/
theorem readers_dig (P : JSegP) (o : JHd) (T1 : Tr) (tgt eps : Fp2) (t2 : Tr)
    (heps : (runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
      .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])).challengeFp2 H = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds H o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r)
    (pos : List ℕ) (t4 : Tr)
    (hpos : (r.2.2.1.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices H
      P.G.a.checks P.G.a.domain = some (pos, t4))
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks)
    (τ₁ ext : List (NItB R L × Dig)) (h1 : τ₁.length = n1J pr P o)
    (hext : ext.map Prod.snd = (opTrace H T1 (Link.stpsOps (s2 P o tgt))).map Prod.snd)
    (htgt : tgtJ R L pr P o (τ₁ ++ ext) = tgt) :
    epsJ R L pr P o (τ₁ ++ ext) = eps ∧ ptJ R L pr P o (τ₁ ++ ext) = (r.1, r.2.1)
      ∧ posJ R L pr P o (τ₁ ++ ext) = pos := by
  set T1' := runOps H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
    .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])]) with hT1'
  set A2 := (opTrace H T1 (Link.stpsOps [.ab (ascii "b6b-source-fold-target") (fpB [tgt]),
    .ab (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])])).map Prod.snd with hA2
  set Df := (opTrace H t2 (Link.stpsOps (foldStps (foldAb o)))).map Prod.snd with hDf
  set tw := r.2.2.1.absorb H (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList with htw
  set Dp := (opTrace H tw (List.replicate P.m2 Op.squeeze)).map Prod.snd with hDp
  have hD := trace_s2 H P o T1 tgt eps t2 heps r hfr
  rw [← hT1', ← hA2, ← hDf, ← htw, ← hDp] at hD
  have hA2l : A2.length = 2 := by
    rw [hA2, List.length_map, ZK60.Exec.Block.opTrace_length]
    rfl
  have hDfl : Df.length = 2 * o.rung.fold.rounds.length := by
    rw [hDf, List.length_map, ZK60.Exec.Block.opTrace_length, len_ops_folds, foldAb, List.length_map]
  have hidx : ∀ i, ((τ₁ ++ ext)[n1J pr P o + i]?).map Prod.snd
      = (A2 ++ ([(T1'.squeeze H).1] ++ (Df ++ (tw.state :: Dp))))[i]? := by
    intro i
    rw [← h1, getElem?_shift, hext, hD]
  -- ε
  have hE : epsJ R L pr P o (τ₁ ++ ext) = eps := by
    have he : eps = challengeFp2Of (T1'.squeeze H).1 := (congrArg Prod.fst heps).symm
    unfold epsJ iEps
    rw [show ((τ₁ ++ ext)[n1J pr P o + 2]?).map (fun e => challengeFp2Of e.2)
        = (((τ₁ ++ ext)[n1J pr P o + 2]?).map Prod.snd).map challengeFp2Of by rw [Option.map_map]; rfl,
      hidx 2, List.getElem?_append_right (by omega), hA2l]
    rw [he]
    rfl
  -- the fold digests
  have hF : foldDs R L pr P o (τ₁ ++ ext) = foldDigs H o.rung.fold.rounds t2 := by
    unfold foldDs
    rw [← foldDigs_length H o.rung.fold.rounds t2]
    refine range_filterMap _ _ (fun j hj => ?_)
    rw [foldDigs_length] at hj
    rw [show iEps pr P o + 2 + 2 * j = n1J pr P o + (2 + (1 + (2 * j + 1))) by unfold iEps; ring, hidx,
      List.getElem?_append_right (by omega), hA2l, show 2 + (1 + (2 * j + 1)) - 2 = 1 + (2 * j + 1) by omega,
      List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega), hDf]
    exact foldTr_odd H o.rung.fold.rounds t2 j hj
  -- the point and final target
  have hP : ptJ R L pr P o (τ₁ ++ ext) = (r.1, r.2.1) := by
    unfold ptJ
    rw [hF, hE, htgt, ← foldRounds_digs H o.rung.fold.rounds [] _ t2 [], hfr]
    rfl
  -- the positions
  have hPos : posJ R L pr P o (τ₁ ++ ext) = pos := by
    have hp : pos = (idxLoop H P.G.a.domain P.G.a.checks tw P.G.a.checks []).1 := by
      unfold Tr.challengeIndices at hpos
      split_ifs at hpos
      rw [Option.some.inj hpos]
    unfold posJ
    rw [hp, idxLoop_digs, ← hm2, show iEps pr P o + 2 + 2 * o.rung.fold.rounds.length
        = τ₁.length + ((A2 ++ [(T1'.squeeze H).1] ++ Df ++ [tw.state]).length) by
          simp only [List.length_append, List.length_singleton, hA2l, hDfl, h1]; unfold iEps; ring,
      digsAt_shift, digsAt_map, hext, hD]
    rw [show A2 ++ ([(T1'.squeeze H).1] ++ (Df ++ (tw.state :: Dp))) = (A2 ++ [(T1'.squeeze H).1] ++ Df ++ [tw.state])
        ++ Dp by simp only [List.append_assoc, List.cons_append, List.nil_append],
      List.drop_left, List.take_of_length_le (by rw [hDp, List.length_map, ZK60.Exec.Block.opTrace_length,
        List.length_replicate])]
  exact ⟨hE, hP, hPos⟩

/-- **Item 3 (d), the pairs**: when `ptJ`'s point and `posJ` are the executable's, an accepting `oldCols` (A's and H's
columns authenticated) gives `gensJ`. -/
theorem gensJ_eq (tags : ZK60.B6b.TowerExec.Role → MTag) (P : JSegP) (o : JHd) (τ : List (NItB R L × Dig))
    (point : List Fp2) (ptarget : Fp2) (pos : List ℕ) (gens : List (ℕ × Fp2 × Fp2))
    (hpt : ptJ R L pr P o τ = (point, ptarget)) (hpo : posJ R L pr P o τ = pos)
    (hold : oldCols H tags P.G o.aRoot o.hRoot point pos o.rung.cols = some gens) :
    gensJ R L pr P o τ = gens := by
  unfold gensJ
  rw [hpo, hpt]
  dsimp only
  rw [oldCols_gens H tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold]
  rfl

variable (domain : List UInt8) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)

/-- `tgtJ` reads within the bind's draw run, so extending the chain past it does not change it. -/
theorem tgtJ_append (P : JSegP) (o : JHd) (X Y : List (NItB R L × Dig)) (h : i0J pr o + P.wT ≤ X.length) :
    tgtJ R L pr P o (X ++ Y) = tgtJ R L pr P o X := by
  unfold tgtJ tgtRd
  rw [digsAt_append _ _ _ _ h]

/-- **Item 3 (d): segment 3's readers return the executable's values** on the nest chain of segments 1 and 2 at the
executable's batched target `tgt`: `ε`, the target, the fold rounds' point and final target, the positions and the
old columns' pairs, whenever the executable's draws, `claimBatch`, `ε`, the fold rounds, `challengeIndices` and
`oldCols` accept (the premises of `exec_seg2_chain` and `tgtJ_seg1`, and `oldCols` at the executable's point and
positions). -/
theorem readers_seg2 (tags : ZK60.B6b.TowerExec.Role → MTag) (P : JSegP) (o : JHd) (cA cC : Tr)
    (hkA : cA.key = some P.kOpen) (hkC : cC.key = some P.kOpen) (h0A : cA.counter = 0) (h0C : cC.counter = 0)
    (hpA : cA.state = o.prevA) (hpC : cC.state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hrA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hrC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hrF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb))
    (tgt : Fp2) (ts : List ZK60.B6b.TowerExec.WTerm)
    (hcb : claimBatch P.G.k P.G.a.width P.z [(0, o.src.a), (P.G.a.rows, o.src.h)] ws = some (tgt, ts))
    (eps : Fp2) (t2 : Tr)
    (h2ok : Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o tgt))
    (h2fit : ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o tgt)), NIt.Fits R L (.std (some P.kOpen) it))
    (heps : (firstStartT (liftH G) P.G (firstT0 (liftH G) P.kOpen P.G (ctxTr domain pr (liftH G) P o cA cC).state)
      o.aRoot o.hRoot tgt o.rung.fold.maskSum).challengeFp2 (liftH G) = (eps, t2))
    (r : List Fp2 × Fp2 × Tr × List Fp2)
    (hfr : foldRounds (liftH G) o.rung.fold.rounds [] (o.rung.fold.maskSum.add (eps.mul tgt)) t2 [] = some r)
    (pos : List ℕ) (t4 : Tr)
    (hpos : (r.2.2.1.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList).challengeIndices
      (liftH G) P.G.a.checks P.G.a.domain = some (pos, t4))
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (gens : List (ℕ × Fp2 × Fp2))
    (hold : oldCols (liftH G) tags P.G o.aRoot o.hRoot r.1 pos o.rung.cols = some gens) :
    epsJ R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)) = eps
    ∧ tgtJ R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)) = tgt
    ∧ ptJ R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)) = (r.1, r.2.1)
    ∧ posJ R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)) = pos
    ∧ gensJ R L pr P o ((nestEncB R P.key domain hs L hL).chainFrom G
        ((nestEncB R P.key domain hs L hL).chainFrom G [] ((seg1 R L pr P o).flatMap (stepsK R L off W hW hW64).items))
        ((seg2 R L P o tgt).flatMap (stepsK R L off W hW hW64).items)) = gens := by
  have hc := exec_seg2_chain domain pr R L off W hW hW64 hs hL G P o cA cC hkA hkC h0A h0C hpA hpC hpF h1ok h1fit
    hrA hrC hrF hcnt hctx hgeo tgt eps t2 h2ok h2fit heps r hfr pos t4 hpos hm2
  set C := nestEncB R P.key domain hs L hL with hC
  set S := stepsK R L off W hW hW64 with hS
  set τ₁ := C.chainFrom G [] ((seg1 R L pr P o).flatMap S.items) with hτ₁
  obtain ⟨ext, hext, -⟩ := C.chainFrom_eq_append G ((seg2 R L P o tgt).flatMap S.items) τ₁
  rw [hext, List.drop_left] at hc
  have hsnd := snd_of_trace (toTK R L off) (some P.kOpen) off ext _ hc.2
  have h1 : τ₁.length = n1J pr P o := by
    rw [hτ₁, ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add]
    exact len_seg1 R L pr off W hW hW64 P o h1ok h1fit hrA hrC hrF hcnt hctx hgeo
  have hk : i0J pr o + P.wT ≤ τ₁.length := by
    rw [h1]
    unfold n1J
    omega
  have htg1 := tgtJ_seg1 R L off W hW hW64 domain hs hL G pr P o h1ok h1fit τ₁.length hk ws tb hws tgt ts hcb
  rw [List.take_of_length_le (le_refl _)] at htg1
  have htgt : tgtJ R L pr P o (τ₁ ++ ext) = tgt := by
    rw [tgtJ_append pr R L P o τ₁ ext hk]
    exact htg1
  have heps' := heps
  rw [firstStart_seg (liftH G) domain pr P o cA cC tgt] at heps'
  obtain ⟨hE, hP, hPos⟩ := readers_dig (liftH G) pr R L P o _ tgt eps t2 heps' r hfr pos t4 hpos hm2 τ₁ ext h1 hsnd
    htgt
  rw [hext]
  exact ⟨hE, htgt, hP, hPos, gensJ_eq (liftH G) pr R L tags P o _ r.1 r.2.1 pos gens hP hPos hold⟩

end SegPt

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.SegPt

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `range_filterMap` at `[5, 6]` with the reader `j ↦ [5, 6][j]?`
(its premise holds; the list is recovered), and `mapM_mono` from `f` (`some` on `1` only) to `g` (`some` on `1` and
`2`): `[1].mapM f = some [1]` carries over to `g`; the converse fails on `[2]` (`[2].mapM f = none`,
`[2].mapM g = some [2]`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ j, j < [(5 : ℕ), 6].length → [(5 : ℕ), 6][j]? = [(5 : ℕ), 6][j]?
  honestAccepts _ := (List.range [(5 : ℕ), 6].length).filterMap (fun j => [(5 : ℕ), 6][j]?) = [5, 6]
    ∧ [(1 : ℕ)].mapM (fun n => if n = 2 then some n else if n = 1 then some n else none) = some [1]
    ∧ [(2 : ℕ)].mapM (fun n => if n = 1 then some n else none) = none
    ∧ [(2 : ℕ)].mapM (fun n => if n = 2 then some n else if n = 1 then some n else none) = some [2]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), fun _ _ => rfl, range_filterMap _ _ (fun _ _ => rfl), ?_, by decide, by decide⟩
  exact mapM_mono (fun n => if n = 1 then some n else none)
    (fun n => if n = 2 then some n else if n = 1 then some n else none)
    (fun a b h => by
      by_cases h1 : a = 1
      · subst h1
        simpa using h
      · simp [h1] at h) [1] [1] (by decide)

end ZK60.Lib.SegmentRun.JTowerSound.SegPt
