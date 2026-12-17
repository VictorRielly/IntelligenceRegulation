/-
Profile J (D108; D109), the reduction lane, census port at a leaf rule, layer 4 (part 1): **the later rungs'
executable-reading lemmas, generic in the leaf rule `lr`**.

Each declaration is its v1 original (named in its docstring) restated with the v1 verifier replaced by its
`LeafRuleExec` twin (`replayR lr`, `laterColsR lr`, `verifyBaseR lr`, `authenticateR lr`, `laterChainR lr`) and the
v1 unfoldings by `CenVerSJ`'s; the proofs are the originals', which never inspect the leaf. At `lrV1` each IS the
original (`LeafRuleV1Eq`); at `lrV2` they are the later rungs' reading facts at S.

* `laterColsR_fst`, `replay_outWR`; `gens_lenR`, `nextT_execR`; `authenticateR_canon`, `verifyBaseR_ok_J2`;
  `lbase_execR`; `tgt_repR`; `RepPartsR`, `rep_partsR`, **`lj_decR`** (the accepted later chain at rule `lr`
  decomposed); `base_posR`.

No premise beyond the originals'. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): an accepted rule-`lrV2` later chain's
decomposition is not vacuous: at the empty position list `laterColsR lrV2` accepts with no pairs (any oracle, tags,
root, point), and its pair list's positions are the positions (`laterColsR_fst`); failure control: one position with
no column is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenVerSJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterSide
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterDecJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgtJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (replayR_eq_some_iff laterColsR_isSome_iff verifyBaseR_eq_some_iff
  laterChainR_eq_some_iff baseColAuthR baseColOkR)

section S0

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (foldRounds_coeff)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec

variable (lr : LeafRule)


/-- **The opened columns' pairs carry the drawn positions** (one column per position). -/
theorem laterColsR_fst (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : laterColsR lr H tags T root point pos cols = some gens) : gens.map Prod.fst = pos := by
  unfold laterColsR at h
  rw [mapM_fst _ Prod.fst _ _ gens h, List.map_fst_zip (le_of_eq hl)]
  intro x y hxy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hxy
  obtain ⟨-, -, fu, -, rfl⟩ := hxy
  rfl

end S0

section S1

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (foldRounds_coeff)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec

variable (lr : LeafRule)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] (gY : M → ν → K)
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)
include hU

/-- **An accepted `replay` hands down `outW` at the reading of its digests**: on `replayR lr … = some b'` (the
transcripts `t2`, `t3`, the target `ptarget` and the pairs `gens` pinned to `replay`'s), `b'.weights` is `outW` of
the incoming weights at `exRd`, for every messages `m0`, `w`, `mb`. -/
theorem replay_outWR (L : LRungP K μ ν M Sx) (hp : L.p = gP)
    (heF : HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (b' : Batch) (hh : L.h = T.src.codeLog) (hk : L.k = T.src.rowVars) (ht : L.t = T.src.checks)
    (hm2 : L.m2 = idxCnt T.src.checks T.src.checks) (hn : 0 < T.src.checks)
    (h : replayR lr H tags nttLog T root b p = some b') :
    ∃ point ptarget t2 coeff pos t3 gens,
      foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
          b.target)) ((laterT0 H T root b p).squeeze H).2
          (padded T.src b.weights) = some (point, ptarget, t2, coeff)
        ∧ (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
            H T.src.checks T.src.domain = some (pos, t3)
        ∧ laterColsR lr H tags T root point pos p.cols = some gens
        ∧ b'.rows = T.nxt.rows ∧ b'.width = T.nxt.width
        ∧ ∀ m0 w mb, b'.weights
          = outW U hbij L gY nttLog T.src T.nxt b.weights (exRd H T root b p t2 t3 ptarget gens m0 w mb) := by
  obtain ⟨hr, -, -, eps, t1, hd, -, point, ptarget, t2, coeff, hf, pos, t3, hpos, hpl, gens, hg, sc, dtarget, pairs,
    t4, hdr, w, hw, rfl⟩ := (replayR_eq_some_iff lr H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  refine ⟨point, ptarget, t2, coeff, pos, t3, gens, hf, hpos, hg, rfl, rfl, fun m0 w' mb => ?_⟩
  -- the fold rounds' point and coefficients
  obtain ⟨xs, hxs, hxl, -, hco⟩ := foldRounds_coeff H _ _ _ _ _ _ _ _ _ hf
  have hfr : foldRd p.fold.rounds (foldDigs H p.fold.rounds ((laterT0 H T root b p).squeeze H).2) []
      (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul b.target))
      = some (point, ptarget) := by
    rw [← foldRounds_digs, hf]
    rfl
  have hpt := foldRd_point _ _ _ _ _ _ hfr
  rw [List.take_of_length_le (le_of_eq (foldDigs_length H _ _)), List.nil_append] at hpt
  rw [List.nil_append] at hxs
  rw [← hxs] at hco
  -- the positions and the pairs
  have hposE := challengeIndices_idxOf H _ T.src.checks T.src.domain pos t3 hn hpos
  have hgf : gens.map Prod.fst = pos := laterColsR_fst lr H tags T root _ pos p.cols gens hpl hg
  have hgl : gens.length = T.src.checks := by
    rw [← List.length_map (f := Prod.fst), hgf, hposE, Link.idxOf_length]
    have := (idxCnt_bounds T.src.checks T.src.checks hn (by omega)).1
    rw [Link.sqDs_length]
    omega
  obtain ⟨hsc, hpairs⟩ := draws_digs H _ _ _ gens b.allowZero sc dtarget pairs t4 hdr
  rw [hgl] at hsc hpairs
  -- the reader's words
  obtain ⟨hwE, hwP, hwS, hwQ⟩ := wDraws_exec U hU hbij gY L hp heF m0 w' mb ((laterT0 H T root b p).squeeze H).1
    p.fold.rounds (foldDigs H p.fold.rounds ((laterT0 H T root b p).squeeze H).2)
    (Link.sqDs H (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList)
      (idxCnt T.src.checks T.src.checks))
    (Link.sqDs H ((laterT3 H t3 ptarget gens).absorb H (ascii "b6b-later-bat-weights")
      (ascii "scalar,ordered-source-and-u")) (1 + 2 * T.src.checks))
    (by rw [hr, hk]) (by rw [foldDigs_length, hr, hk]) (by rw [Link.sqDs_length, hm2])
  have hQ : wPairs U hbij L gY (exRd H T root b p t2 t3 ptarget gens m0 w' mb) = pairs := by
    show wPairs U hbij L gY (hdRd _ _ _ _ _ _ ++ _) = pairs
    rw [hwQ, hpairs]
    have hdl : 2 * gens.length ≤ ((Link.sqDs H ((laterT3 H t3 ptarget gens).absorb H (ascii "b6b-later-bat-weights")
        (ascii "scalar,ordered-source-and-u")) (1 + 2 * T.src.checks)).drop 1).length := by
      rw [List.length_drop, Link.sqDs_length, hgl]
      omega
    apply List.ext_getElem
    · rw [List.length_ofFn, pairsOfDs_length _ _ hdl, hgl, ht]
    · intro q hq hq'
      have hqt : q < L.t := by simpa using hq
      have hqg : q < gens.length := by rw [hgl, ← ht]; exact hqt
      conv_rhs => rw [List.getElem_eq_getD (0, Fp2.zero, Fp2.zero), pairsOfDs_getD _ _ _ hdl hqg]
      conv_lhs => rw [List.getElem_ofFn]
      have hg1 : (gens.getD q (0, Fp2.zero, Fp2.zero)).1 = pos.getD q 0 := by
        rw [← hgf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_eq_getElem hqg]
        rfl
      have hix : ∀ X, Link.idxOf (2 ^ L.h) T.src.checks X = Link.idxOf (2 ^ L.h) L.t X := fun X => by rw [ht]
      rw [hg1, hposE, show T.src.domain = 2 ^ L.h by rw [hh]; rfl, hix]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have e1 : 1 + 2 * q + 1 = 1 + (2 * q + 1) := by ring
      rw [e1]
  show laterWeights T.src w coeff point sc (challengeFp2Of ((laterT0 H T root b p).squeeze H).1) = _
  rw [hco]
  unfold outW
  rw [hQ, hw]
  show _ = laterWeights T.src w ((wPts U hbij L gY (hdRd _ _ _ _ _ _ ++ _)).foldl shrink (padded T.src b.weights))
    (wPts U hbij L gY (hdRd _ _ _ _ _ _ ++ _)) (wSc U hbij L gY (hdRd _ _ _ _ _ _ ++ _))
    (wEps U hbij L gY (hdRd _ _ _ _ _ _ ++ _))
  rw [hwE, hwP, hwS, hsc, ← hpt]

end S1

section S2

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq laterCols_fst)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt

variable (lr : LeafRule)
variable (H : HIn → Dig) (tags : Role → MTag)

/-- **An accepting later rung opens one column per position**: `|gens| = checks`. -/
theorem gens_lenR (T : Trans) (root : Dig) (point : List Fp2) (t2 : Tr) (p : LaterP) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2)) (hn : 0 < T.src.checks)
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3)) (hpl : pos.length = p.cols.length)
    (hg : laterColsR lr H tags T root point pos p.cols = some gens) : gens.length = T.src.checks := by
  have hposE := challengeIndices_idxOf H _ T.src.checks T.src.domain pos t3 hn hpos
  have hgf : gens.map Prod.fst = pos := laterColsR_fst lr H tags T root _ pos p.cols gens hpl hg
  rw [← List.length_map (f := Prod.fst), hgf, hposE, Link.idxOf_length]
  have := (idxCnt_bounds T.src.checks T.src.checks hn (by omega)).1
  rw [Link.sqDs_length]
  omega

end S2

section S3

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq laterCols_fst)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt

variable (lr : LeafRule)
variable (H : HIn → Dig) (tags : Role → MTag)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Sx : Type} [Fintype μ]
include hU

/-- **The model's next target at a later rung's executable reading is the executable's batched target**, in `K`, when
the statement's incoming target is the batch's and the reading's folded source and U row at the drawn positions are
the opened columns' values. -/
theorem nextT_execR (L : LRungP K μ ν (List UInt8) Sx) (hp : L.p = gP)
    (heF : HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)) (hgM : L.gM = gMJ U)
    (hgR : L.gR = gRJ U) (hdec : L.dec = id) (gY : List UInt8 → ν → K)
    (Wt : Sx → (Fin L.k → Bool) → μ → K) (dat : Sx → RungData K (Fin (2 ^ L.h)) (Fin L.k → Bool)) (x : Sx)
    (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (hk : L.k = T.src.rowVars) (ht : L.t = T.src.checks)
    (hm2 : L.m2 = idxCnt T.src.checks T.src.checks) (hn : 0 < T.src.checks)
    (hmc : canon p.fold.maskSum = true) (hr : p.fold.rounds.length = T.src.rowVars) (eps : Fp2) (t1 : Tr)
    (hd : drawField H (laterT0 H T root b p) b.allowZero = some (eps, t1)) (c0 : List Fp2) (point : List Fp2)
    (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2)
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t1 c0
      = some (point, ptarget, t2, coeff)) (pos : List ℕ) (t3 : Tr)
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3)) (hpl : pos.length = p.cols.length) (gens : List (ℕ × Fp2 × Fp2))
    (hg : laterColsR lr H tags T root point pos p.cols = some gens) (sc tg : Fp2) (pairs : List (ℕ × Fp2 × Fp2))
    (t4 : Tr)
    (hdr : draws H (laterT3 H t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens b.allowZero
      = some (sc, tg, pairs, t4))
    (hT : (dat x).T = b.target.toK U) (w : List UInt8)
    (hF : ∀ q : Fin L.t, (L.lG Wt x).folded ((L.rd gY).rho (L.ldr (exRd H T root b p t2 t3 ptarget gens
        (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u")))) (dat x).V
        ((L.rd gY).pos (L.ldr (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w
          (ascii "scalar,ordered-source-and-u"))) q) = (gens.getD q gd0).2.1.toK U)
    (hUu : ∀ q : Fin L.t, (dat x).u ((L.rd gY).pos (L.ldr (exRd H T root b p t2 t3 ptarget gens
        (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u"))) q) = (gens.getD q gd0).2.2.toK U) :
    L.nextT gY Wt dat x (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w
      (ascii "scalar,ordered-source-and-u")) = tg.toK U := by
  have hgl : gens.length = T.src.checks := gens_lenR lr H tags T root point t2 p pos t3 gens hn hpos hpl hg
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  obtain ⟨p', eF, h', k', t', m2', hnQ, gM, gR, enc, e, uw, src, upart, B, W, a, a₃, hasMsg, lab, labB, dec, xOf⟩ := L
  dsimp only at hp heF hgM hgR hdec hk ht hm2 Wt dat hF hUu ⊢
  subst hp hgM hgR hdec
  obtain rfl := eq_of_heq heF
  have hrd : foldRd p.fold.rounds (foldDigs H p.fold.rounds ((laterT0 H T root b p).squeeze H).2) []
      (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul b.target))
      = some (point, ptarget) := by
    rw [← foldRounds_digs H p.fold.rounds [] _ _ c0, hf]
    rfl
  have hms : p.fold.rounds.length = k' := by rw [hr, hk]
  -- the running target
  have htgt : (rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).tgt quadRound
      (b.target.toK U) (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w
        (ascii "scalar,ordered-source-and-u"))) = ptarget.toK U := by
    unfold exRd
    rw [tgt_rd U hU h' k' t' m2' hnQ gY hbij p.fold.maskSum ((canon_iff _).mp hmc) _ p.fold.rounds _ _ _ _ _ hms
        (by rw [foldDigs_length, hms]) (foldRd_canon _ _ [] _ _ hrd) b.target,
      foldRd_toK U hU _ _ [] point _ ptarget (canon_add _ _) hrd]
  -- the draws
  have hbeta : (rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).beta
      (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u")))
      = fun o => (betaX t' sc pairs o).toK U := by
    funext o
    unfold exRd
    rw [show (1 + 2 * T.src.checks) = 1 + 2 * gens.length by rw [hgl]]
    exact beta_draws U hbij h' k' t' m2' hnQ (gMJ U) (gRJ U) gY id H _ _ p.fold.rounds _ w _ _ hms
      (by rw [foldDigs_length, hms]) _ _ ptarget gens b.allowZero sc tg pairs t4 hdr (by rw [hgl, ht]) o
  show (binLaterRung enc e k' (Wt x) uw src upart).nextTgt (dat x).V (dat x).u
      ((rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).rho
        (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u"))))
      ((rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).tgt quadRound (dat x).T
        (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u"))))
      ((rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).pos
        (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u"))))
      ((rungRdCode gP (Equiv.ofBijective _ hbij) h' k' t' m2' hnQ (gMJ U) (gRJ U) gY).beta
        (dRd id (exRd H T root b p t2 t3 ptarget gens (fpB [p.fold.maskSum]) w (ascii "scalar,ordered-source-and-u"))))
      = _
  rw [hT, htgt, hbeta]
  exact (tgt_next U hU (binLaterRung enc e k' (Wt x) uw src upart) H _ _ ptarget gens b.allowZero sc tg pairs t4 hdr
    t' (by rw [hgl, ht]) (dat x).V (dat x).u _ _ hF hUu).symm

end S3

section S4

open ZK60.Exec
open ZK60.Circuit (gP GF)
open Polynomial
open ZK60.B6b.TowerExec

variable (lr : LeafRule)
variable (H : HIn → Dig) (tags : Role → MTag) {K : Type} [Field K] [Algebra GF K] (U : K)

theorem authenticateR_canon (s : Shp) (root : Dig) (q : ℕ) (c : Col) (h : authenticateR lr H tags s root q c = true)
    (i : ℕ) : (c.words.getD i Fp.zero).Canon := by
  unfold authenticateR at h
  simp only [Bool.and_eq_true] at h
  exact getD_canon c.words i h.1.2

/-- **`verifyBase_ok_iff_J2`: BASE accepts exactly when** its geometry holds, its mask target is canonical, `λ` and
the positions are drawn, the responses have BASE's lengths and are canonical, every opened column is at its position
and authenticates (data against BASE's root, mask against the independent mask root), and **J2's BASE acceptance
event holds** for the `BaseRung` `baseRungOf` (the RS coefficient-form encoder at `evalPt`, the claim the incoming
weights' functional): `claim r = Mt + λ·T` and, at every drawn position `J q` with the generator defined there,
`λ·d₀(J q) + m(J q) = enc r (J q)` for the opened data and mask pairs: `BaseRung.col_round`'s event. Premise: the
reading `toK` of canonical pairs is injective (`toK_bijective` for `GF[u]/(u² − 7)`: `toK_injOn_adjoin`); BASE has
at least one message word. -/
theorem verifyBaseR_ok_J2 (hU : U ^ 2 = algebraMap GF K 7)
    (hinj : ∀ a b : Fp2, a.Canon → b.Canon → a.toK U = b.toK U → a = b)
    (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (t : Tr) (hn : 0 < p.msg.length) (e : ℕ) :
    verifyBaseR lr H tags s root b p = some t ↔
      baseGeom s b ∧ canon p.maskTarget = true ∧
      ∃ lam t1 pos, drawField H (baseT0 H s root b p) b.allowZero = some (lam, t1) ∧
        (p.msg.length = s.width ∧ p.pads.length = s.pads) ∧ (p.msg ++ p.pads).all canon = true ∧
        (baseT1 H t1 p).challengeIndices H s.checks s.domain = some (pos, t) ∧ pos.length = p.cols.length ∧
        (∀ x ∈ List.zip pos p.cols, baseColAuthR lr H tags s root p x.1 x.2) ∧
        (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
            (respVec U p.msg p.pads) = p.maskTarget.toK U + lam.toK U * b.target.toK U ∧
        ∀ x ∈ List.zip pos p.cols, genGeom p.msg p.pads s.codeLog x.1 ∧
          ∀ hq : x.1 < 2 ^ s.codeLog, lam.toK U * x.2.d.toK U + x.2.m.toK U
            = (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).enc
                (respVec U p.msg p.pads) ⟨x.1, hq⟩ := by
  rw [verifyBaseR_eq_some_iff]
  -- the claim check, read in `K`
  have hclaim : ∀ lam : Fp2, baseGeom s b → p.msg.length = s.width → canon p.maskTarget = true →
      (∀ c ∈ p.msg, c.Canon) →
      (p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg ↔
        (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
            (respVec U p.msg p.pads) = p.maskTarget.toK U + lam.toK U * b.target.toK U) := by
    intro lam hg hl hc hm
    have hlen : b.weights.length = p.msg.length := by rw [hg.2.2.2.2, hl]
    obtain ⟨hd, hdc⟩ := ZK60.B6b.TowerExec.toK_dot U hU b.weights p.msg hlen
    have hmt : p.maskTarget.Canon := (canon_iff _).mp hc
    have hl' : (p.maskTarget.add (b.target.mul lam)).toK U = p.maskTarget.toK U + lam.toK U * b.target.toK U := by
      rw [Fp2.toK_add U _ _ hmt (Fp2.canon_mul _ _), Fp2.toK_mul U hU]
      ring
    have hr : (baseRungOf p.msg.length p.pads.length s.codeLog e hn (wK U b.weights p.msg.length)).claim
        (respVec U p.msg p.pads) = (dot b.weights p.msg).toK U := by
      rw [hd]
      show ∑ i : Fin p.msg.length, wK U b.weights p.msg.length i * respVec U p.msg p.pads (Fin.castAdd _ i) = _
      simp only [wK, respVec, Fin.val_castAdd]
      rw [Fin.sum_univ_eq_sum_range (fun i => (b.weights.getD i Fp2.zero).toK U * ((p.msg ++ p.pads).getD i
          Fp2.zero).toK U), hlen]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [getD_append_left' _ _ _ hi]
    rw [hr]
    constructor
    · intro h
      rw [← h, hl']
    · intro h
      exact hinj _ _ (canon_add _ _) hdc (hl'.trans h.symm)
  constructor
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hcl, hcols⟩
    have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, fun x hx => (hcols x hx).1,
      (hclaim lam hg hl.1 hc fun c h' => hall c (List.mem_append_left _ h')).mp hcl, fun x hx => ?_⟩
    obtain ⟨hauth, r, hr, he⟩ := hcols x hx
    refine ⟨genGeom_of hr, fun hq => ?_⟩
    obtain ⟨hrK, -⟩ := generatorAt_toK U p.msg p.pads s.codeLog x.1 r hr hn hq
    have hmc : x.2.m.Canon := ⟨authenticateR_canon lr H tags _ _ _ _ hauth.2.2 0, authenticateR_canon lr H tags _ _ _ _ hauth.2.2 1⟩
    rw [← he, Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmc, Fp2.toK_mul U hU] at hrK
    show _ = encLin (ptsK s.codeLog) (coefForm hn) (respVec U p.msg p.pads) ⟨x.1, hq⟩
    rw [← hrK]
    ring
  · rintro ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen, hauth, hcl, hcols⟩
    have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
    refine ⟨hg, hc, lam, t1, pos, hd, hl, hcan, hpos, hlen,
      (hclaim lam hg hl.1 hc fun c h' => hall c (List.mem_append_left _ h')).mpr hcl, fun x hx => ?_⟩
    obtain ⟨hgeo, heq⟩ := hcols x hx
    obtain ⟨r, hr⟩ := generatorAt_isSome p.msg p.pads s.codeLog x.1 hgeo hcan
    refine ⟨hauth x hx, r, hr, ?_⟩
    obtain ⟨hrK, hrc⟩ := generatorAt_toK U p.msg p.pads s.codeLog x.1 r hr hn hgeo.2.2.2.1
    have hmc : x.2.m.Canon :=
      ⟨authenticateR_canon lr H tags _ _ _ _ (hauth x hx).2.2 0, authenticateR_canon lr H tags _ _ _ _ (hauth x hx).2.2 1⟩
    refine hinj _ _ (canon_add _ _) hrc ?_
    have h' : lam.toK U * x.2.d.toK U + x.2.m.toK U
        = encLin (ptsK s.codeLog) (coefForm hn) (respVec U p.msg p.pads) ⟨x.1, hgeo.2.2.2.1⟩ := heq hgeo.2.2.2.1
    rw [Fp2.toK_add U _ _ (Fp2.canon_mul _ _) hmc, Fp2.toK_mul U hU, hrK, ← h']
    ring

end S4

section S5

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX

variable (lr : LeafRule)
variable (H : HIn → Dig)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (tags : Role → MTag)

/-- **BASE's final state at the executable's reading.** On an accepting `verifyBase` (terminal transcript `t`),
BASE's state after its two rounds, read by the code's reader with J's decoders at the executable's reading `bRd`,
holds: the claim check `claim r = Mt + λ·T` and every column check `λ·d₀(J q) + m(J q) = enc r (J q)`. Premises:
BASE's rung is `baseRungOf` at BASE's width `n`, pads `Q` and incoming weights (`hH`); the statement's target is the
batch's (`hT`); the extracted data and mask rows at the drawn positions are the opened columns' values (`hD`, `hM`,
the column links). -/
theorem lbase_execR (hU : U ^ 2 = algebraMap GF K 7) {Sx : Type} (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (t : Tr) (hacc : verifyBaseR lr H tags s root b p = some t) (n Q e : ℕ) (hn : 0 < n) (hw : s.width = n)
    (hq : s.pads = Q) (hc : 0 < s.checks) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (HB : Sx → BaseRung K (Fin (2 ^ s.codeLog)) (Fin (n + Q))) (dat : Sx → LBaseData K (Fin (2 ^ s.codeLog)))
    (x : Sx) (hH : HB x = baseRungOf n Q s.codeLog e hn (wK U b.weights n)) (hT : (dat x).T = b.target.toK U)
    (hD : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat x).d₀ ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat x).m ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.m.toK U) :
    lbaseSt (bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q) HB dat x
      (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := (verifyBaseR_eq_some_iff lr H tags s root b p t).mp hacc
  have h1 : p.msg.length = n := hl.1.trans hw
  have h2 : p.pads.length = Q := hl.2.trans hq
  subst h1 h2
  obtain ⟨-, hmc, lam, t1, pos, hd, -, hcan, hpos, hlen, -, hcl, hcols⟩ :=
    (verifyBaseR_ok_J2 lr H tags U hU (fun a b ha hb h => Fp2.toK_injective U hU ha hb h) s root b p t hn e).mp hacc
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ lam t1 hd
  have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
  set d0 := ((baseT0 H s root b p).squeeze H).1 with hd0
  set ds := Link.sqDs H (baseT1 H ((baseT0 H s root b p).squeeze H).2 p) (idxCnt s.checks s.checks) with hds
  have hτ : dRd id (bRd H s root b p (idxCnt s.checks s.checks)) = [(fpB [b.target, p.maskTarget], [halves d0]),
      (fpB p.msg ++ fpB p.pads, ds.map halves)] := rfl
  rw [hτ] at hD hM ⊢
  have hresp : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).respB
      [(fpB [b.target, p.maskTarget], [halves d0]), (fpB p.msg ++ fpB p.pads, ds.map halves)]
      = respVec U p.msg p.pads := gRB_fpB U p.msg p.pads hall
  have hmt : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).mtB [(fpB [b.target, p.maskTarget], [halves d0])]
      = p.maskTarget.toK U := gMtB_fpB U b.target p.maskTarget ((canon_iff _).mp hmc)
  have hlam := lamB_bRd U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length (fpB [b.target, p.maskTarget]) d0
  have hposE : pos = Link.idxOf s.domain s.checks ds := challengeIndices_idxOf H _ s.checks s.domain pos t hc hpos
  have hpl : pos.length = s.checks := bpos_len H s _ p pos t hc hpos
  rw [lbaseSt_two]
  refine ⟨?_, fun q => ?_⟩
  · rw [hresp, hmt, hlam, hH, hT]
    exact hcl
  · have hq : (q : ℕ) < pos.length := by rw [hpl]; exact q.isLt
    have hqc : (q : ℕ) < p.cols.length := by rw [← hlen]; exact hq
    have hcq : p.cols[(q : ℕ)]? = some p.cols[(q : ℕ)] := List.getElem?_eq_getElem hqc
    have hmem : (pos[(q : ℕ)], p.cols[(q : ℕ)]) ∈ List.zip pos p.cols := by
      rw [List.mem_iff_getElem]
      exact ⟨q, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
    obtain ⟨hgeo, heq⟩ := hcols _ hmem
    have hpq : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).posB
        [(fpB [b.target, p.maskTarget], [halves d0]), (fpB p.msg ++ fpB p.pads, ds.map halves)] q
        = ⟨pos[(q : ℕ)], hgeo.2.2.2.1⟩ := by
      apply Fin.ext
      rw [posB_bRd U hbij s (idxCnt s.checks s.checks) hnQ _ _ _ _ ds (Link.sqDs_length H _ (idxCnt s.checks s.checks)) q]
      show _ = pos[(q : ℕ)]
      rw [← getD_eq_get pos q 0 hq, hposE]
      rfl
    rw [hD q _ hcq, hM q _ hcq, hlam, hresp, hH, hpq]
    exact heq hgeo.2.2.2.1

end S5

section S6

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgt (nextT_exec)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ

variable (lr : LeafRule)
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **An accepting `replay` at the named fold, positions and columns**: its `ε` draw, the rounds' count, the U sum's
canonicity, one column per position, the BAT draws, and the outgoing target is the draws' target. -/
theorem tgt_repR (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch)
    (h : replayR lr H tags nttLog T root b p = some b')
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2))
    (hf : foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff))
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3))
    (hg : laterColsR lr H tags T root point pos p.cols = some gens) :
    p.fold.rounds.length = T.src.rowVars ∧ canon p.fold.maskSum = true
      ∧ drawField H (laterT0 H T root b p) b.allowZero
        = some (challengeFp2Of ((laterT0 H T root b p).squeeze H).1, ((laterT0 H T root b p).squeeze H).2)
      ∧ pos.length = p.cols.length
      ∧ ∃ sc pairs t4, draws H (laterT3 H t3 ptarget gens) (ascii "b6b-later-bat-weights") ptarget gens b.allowZero
          = some (sc, b'.target, pairs, t4) := by
  obtain ⟨hr, -, hmc, eps, t1, hd, -, point', ptarget', t2', coeff', hf', pos', t3', hpos', hpl, gens', hg', sc, tg,
    pairs, t4, hdr, w, -, rfl⟩ := (replayR_eq_some_iff lr H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf'
  rw [hpos] at hpos'
  simp only [Option.some.injEq, Prod.mk.injEq] at hpos'
  obtain ⟨rfl, rfl⟩ := hpos'
  rw [hg, Option.some.injEq] at hg'
  subst hg'
  exact ⟨hr, hmc, hd, hpl, sc, pairs, t4, hdr⟩

end S6

section S7

open ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ

variable (lr : LeafRule)
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

/-- **An accepting `replay`'s parts**: its fold rounds at the drawn `ε`, its positions and its columns, in
`ljCoverJ`'s form. -/
def RepPartsR (T : Trans) (root : Dig) (b : Batch) (p : LaterP) : Prop :=
  ∃ (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (coeff : List Fp2) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2)),
    foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
      b.target)) ((laterT0 H T root b p).squeeze H).2 (padded T.src b.weights) = some (point, ptarget, t2, coeff)
    ∧ (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
        H T.src.checks T.src.domain = some (pos, t3)
    ∧ laterColsR lr H tags T root point pos p.cols = some gens

/-- **Every accepting `replay` has its parts.** -/
theorem rep_partsR (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (b' : Batch)
    (h : replayR lr H tags nttLog T root b p = some b') : RepPartsR lr H tags T root b p := by
  obtain ⟨-, -, -, eps, t1, hd, -, point, ptarget, t2, coeff, hf, pos, t3, hpos, -, gens, hg, -⟩ :=
    (replayR_eq_some_iff lr H tags nttLog T root b p b').mp h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ eps t1 hd
  exact ⟨point, ptarget, t2, coeff, pos, t3, gens, hf, hpos, hg⟩

/-- **THE ACCEPTED LATER CHAIN DECOMPOSED**: W2's and W3's accepting replays with their parts, and BASE's accepting
run, at the chain's own geometry and roots. -/
theorem lj_decR (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) (t : Tr)
    (h : laterChainR lr H tags nttLog G w2Root b2 p = some t) :
    ∃ b3 bB : Batch, replayR lr H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second = some b3
      ∧ replayR lr H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third = some bB
      ∧ verifyBaseR lr H tags G.w4 p.third.nextRoot bB p.base = some t
      ∧ RepPartsR lr H tags ⟨G.w2, G.w3⟩ w2Root b2 p.second
      ∧ RepPartsR lr H tags ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third := by
  obtain ⟨b3, bB, h2, h3, hB⟩ := (laterChainR_eq_some_iff lr H tags nttLog G w2Root b2 p t).mp h
  exact ⟨b3, bB, h2, h3, hB, rep_partsR lr H tags nttLog _ _ _ _ _ h2, rep_partsR lr H tags nttLog _ _ _ _ _ h3⟩

end S7

section S8

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.J.Run (jprH_or)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ (tgt_rep)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterXJ (lj_link exRd_msgY)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXRt (w2X_root w2Dat_cut nextDat_cut bHd_mask)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX (bRd bRdC posB_bRd bpos_len)
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide

variable (lr : LeafRule)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) {α β : Type} (A : OC (QB L) Dig α)
  (V : α → OC (QB L) Dig β) (G : QB L → Dig) (Rl : List (QB L × Dig))
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)

/-- **An accepted BASE column sits at the position BASE's reading draws** (`bRdC`'s `posB` at the executable's
reading `bRd`), and authenticates there against the data root and the mask root. -/
theorem base_posR (H : HIn → Dig) (sB : Shp) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (rootB : Dig)
    (bB : Batch) (pB : BaseP) (tB : Tr) (hvB : verifyBaseR lr H tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    (q : Fin sB.checks) (c : BaseCol) (hcq : pB.cols[(q : ℕ)]? = some c) :
    (((bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
        (dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q : Fin (2 ^ sB.codeLog)) : ℕ) = c.pos
      ∧ authenticateR lr H tags sB rootB c.pos c.data = true
      ∧ authenticateR lr H tags (sB.withRole .baseMask) pB.maskRoot c.pos c.mask = true := by
  obtain ⟨-, -, lam, t1, pos, hd, -, -, hpos, hlen, -, hcols⟩ :=
    (verifyBaseR_eq_some_iff lr H tags sB rootB bB pB tB).mp hvB
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ lam t1 hd
  set ds := Link.sqDs H (baseT1 H ((baseT0 H sB rootB bB pB).squeeze H).2 pB) (idxCnt sB.checks sB.checks) with hds
  have hτ : dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))
      = [(fpB [bB.target, pB.maskTarget], [halves ((baseT0 H sB rootB bB pB).squeeze H).1]),
        (fpB pB.msg ++ fpB pB.pads, ds.map halves)] := rfl
  have hposE : pos = Link.idxOf sB.domain sB.checks ds :=
    challengeIndices_idxOf H _ sB.checks sB.domain pos tB hcB hpos
  have hpl : pos.length = sB.checks := bpos_len H sB _ pB pos tB hcB hpos
  have hq : (q : ℕ) < pos.length := by rw [hpl]; exact q.isLt
  have hqc : (q : ℕ) < pB.cols.length := by rw [← hlen]; exact hq
  have hcq' : pB.cols[(q : ℕ)] = c := by
    rw [List.getElem?_eq_getElem hqc] at hcq
    exact Option.some.inj hcq
  have hmem : (pos[(q : ℕ)], pB.cols[(q : ℕ)]) ∈ List.zip pos pB.cols := by
    rw [List.mem_iff_getElem]
    exact ⟨q, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  obtain ⟨⟨hqp, ha, hm⟩, -⟩ := hcols _ hmem
  rw [hcq'] at hqp ha hm
  dsimp only at hqp ha hm
  have hpq : ((bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
      (dRd id (bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q : ℕ) = pos[(q : ℕ)] := by
    rw [hτ, posB_bRd U hbij sB (idxCnt sB.checks sB.checks) hqB _ _ _ _ ds
      (Link.sqDs_length H _ (idxCnt sB.checks sB.checks)) q]
    rw [← getD_eq_get pos q 0 hq, hposE]
    rfl
  rw [hpq, hqp]
  rw [hqp] at ha hm
  exact ⟨rfl, ha, hm⟩

end S8

/-! ## Non-vacuity -/

section NonVac

open ZK60 ZK60.Exec ZK60.B6b.TowerExec

/-- At the empty position list `laterColsR lrV2` accepts with no pairs. -/
theorem laterColsR_nil (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    laterColsR lrV2 H tags T root point [] [] = some [] := rfl

/-- One position with no column is refused (the zip is empty, so the pair list is empty, not one pair). -/
theorem laterColsR_one_none (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    laterColsR lrV2 H tags T root point [0] [] ≠ some [(0, Fp2.zero, Fp2.zero)] := by
  intro h
  cases h

/-- The component's non-vacuity: at the empty position list `laterColsR lrV2` accepts with no pairs; failure control:
one position with no column does not yield a pair. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ps := ps = []
  honestAccepts ps := (∀ (H : HIn → Dig) (tags : ZK60.B6b.TowerExec.Role → MTag) (T : ZK60.B6b.TowerExec.Trans)
      (root : Dig) (point : List Fp2), laterColsR lrV2 H tags T root point ps [] = some [])
    ∧ ∀ (H : HIn → Dig) (tags : ZK60.B6b.TowerExec.Role → MTag) (T : ZK60.B6b.TowerExec.Trans) (root : Dig)
      (point : List Fp2), laterColsR lrV2 H tags T root point [0] [] ≠ some [(0, Fp2.zero, Fp2.zero)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, laterColsR_nil, laterColsR_one_none⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ
