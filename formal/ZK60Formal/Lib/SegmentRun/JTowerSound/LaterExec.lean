/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L7 (record item 2, first part):
**the executable's outgoing batch IS `outB` at the reading of the executable's digests.**

`LaterHw.lean` builds the receiver's weights `outW` from the model reader's values taken as canonical words. Here, for
a later rung whose reader is the code's (`rungRdCode` at `p = gP` and the field reading `Equiv.ofBijective (fp2 U)`),
those words are identified with the executable's draws on an accepted `replay`, at the reading `hdRd m0 d ms ds w Dp
++ [(mb, dB)]` (`RdExec.lean`) whose digests are the executable's squeeze outputs: `ε`'s, the fold rounds'
(`foldDigs`), the positions' (`idxCnt` squeezes after the next root) and the BAT's (`1 + 2t` after the label). The
messages of the reading are arbitrary: the draws read only digests.

**What is proved.**
* `drawField_eq` (a draw is `challenge_fp2` of the next squeeze), `pairsOfDs` / **`foldl_drawStep_digs`** /
  `draws_digs` (the BAT's scalar and pairs are `challenge_fp2` of the BAT squeezes, two per position, after the
  scalar's), `pairsOfDs_length`, `pairsOfDs_getD`, `mapM_fst`, `laterCols_fst` (the columns' pairs carry the drawn
  positions);
* `ofK_toK` (a canonical word is the canonical word of its reading); **`wDraws_exec`**: at that reading, `wEps`,
  `wPts`, `wSc`, `wPairs` are `challenge_fp2` of the digests (positions `idxOf` of the position digests), by the
  tower lane's `eps_rd`, `rho_rd`, `beta_rd`, `pos_rd`;
* **`replay_outW`**: on `replay … = some b'`, `b'.weights` is `outW` of the incoming weights at the reading of the
  executable's digests (for any messages), with the transcripts pinned to `replay`'s; **`batchWt_replay`**: `b'`'s
  table is `outB`'s.
Premises: the reader is the code's (`hp`, `heF`), the rung's numbers are the source shape's (`hh`, `hk`, `ht`, `hm2`),
at least one check (`hn`); `hU`.

Witness (`nonVacuity`): `pairsOfDs` on one position and two digests is that position with their two draws, and with
one digest it is empty. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHw
import ZK60Formal.Lib.SegmentRun.JTowerSound.RdExec
import ZK60Formal.Lib.SegmentRun.JTowerSound.SegPt
import ZK60Formal.B6bTowerExecSpec
import ZK60Formal.RunStgShieldToK

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterExec

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (foldRounds_coeff)
open ZK60.HonestClassify (ofK ofK_canon toK_ofK)
open ZK60.Circuit (GF gP)

/-! ## 1. The executable's draws are `challenge_fp2` of its squeezes -/

section Draws

variable (H : HIn → Dig)

/-- **A draw is `challenge_fp2` of the next squeeze**, and the transcript is the squeeze's. -/
theorem drawField_eq (t : Tr) (z : Bool) (e : Fp2) (t' : Tr) (h : drawField H t z = some (e, t')) :
    e = challengeFp2Of (t.squeeze H).1 ∧ t' = (t.squeeze H).2 := by
  have hc : t.challengeFp2 H = (challengeFp2Of (t.squeeze H).1, (t.squeeze H).2) := rfl
  have h' : drawField H t z = some (t.challengeFp2 H) ∨ drawField H t z = none := by
    unfold drawField
    dsimp only
    split_ifs <;> simp
  rcases h' with h' | h'
  · rw [h', hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [h'] at h
    cases h

/-- The batching pairs read off digests: each position with the `challenge_fp2`s of the next two digests. -/
def pairsOfDs : List (ℕ × Fp2 × Fp2) → List Dig → List (ℕ × Fp2 × Fp2)
  | g :: gs, d0 :: d1 :: ds => (g.1, challengeFp2Of d0, challengeFp2Of d1) :: pairsOfDs gs ds
  | _, _ => []

/-- **The batching fold's pairs are `pairsOfDs` of its squeezes** (two per position). -/
theorem foldl_drawStep_digs (z : Bool) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg0 : Fp2) (ps0 : List (ℕ × Fp2 × Fp2)) (t0 : Tr) (tg : Fp2)
      (ps : List (ℕ × Fp2 × Fp2)) (t : Tr),
      gs.foldl (drawStep H z) (some (tg0, ps0, t0)) = some (tg, ps, t) →
      ps = ps0 ++ pairsOfDs gs (Link.sqDs H t0 (2 * gs.length))
  | [], tg0, ps0, t0, tg, ps, t, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp [pairsOfDs]
  | g :: gs, tg0, ps0, t0, tg, ps, t, h => by
    rw [List.foldl_cons] at h
    rcases ha : drawField H t0 z with _ | ⟨a, t1⟩
    · have e : drawStep H z (some (tg0, ps0, t0)) g = none := by simp [drawStep, ha]
      rw [e, foldl_drawStep_none] at h
      simp at h
    rcases hu : drawField H t1 z with _ | ⟨u, t2⟩
    · have e : drawStep H z (some (tg0, ps0, t0)) g = none := by simp [drawStep, ha, hu]
      rw [e, foldl_drawStep_none] at h
      simp at h
    have e : drawStep H z (some (tg0, ps0, t0)) g
        = some ((tg0.add (a.mul g.2.1)).add (u.mul g.2.2), ps0 ++ [(g.1, a, u)], t2) := by
      simp [drawStep, ha, hu]
    rw [e] at h
    have ih := foldl_drawStep_digs z gs _ _ _ tg ps t h
    obtain ⟨rfl, rfl⟩ := drawField_eq H t0 z a t1 ha
    obtain ⟨rfl, rfl⟩ := drawField_eq H _ z u t2 hu
    have hs : Link.sqDs H t0 (2 * (g :: gs).length) = (t0.squeeze H).1 :: ((t0.squeeze H).2.squeeze H).1
        :: Link.sqDs H ((t0.squeeze H).2.squeeze H).2 (2 * gs.length) := by
      rw [List.length_cons, show 2 * (gs.length + 1) = 2 * gs.length + 1 + 1 by ring, Link.sqDs_succ H,
        Link.sqDs_succ H]
    rw [hs, ih]
    simp [pairsOfDs]

/-- **The BAT's draws are `challenge_fp2` of its squeezes**: the scalar of the first, the pairs of the rest. -/
theorem draws_digs (t : Tr) (label : List UInt8) (T : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (pairs : List (ℕ × Fp2 × Fp2)) (t' : Tr) (h : draws H t label T gens z = some (sc, tg, pairs, t')) :
    sc = challengeFp2Of ((Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).getD 0 zeroDig)
      ∧ pairs = pairsOfDs gens ((Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * gens.length)).drop 1) := by
  unfold draws at h
  rcases hs : drawField H (t.absorb H label (ascii "scalar,ordered-source-and-u")) z with _ | ⟨s0, t1⟩
  · rw [hs] at h
    simp at h
  rw [hs] at h
  simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
  obtain ⟨tg1, ps1, t2, hf, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ z s0 t1 hs
  have hq : Link.sqDs H (t.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length)
      = ((t.absorb H label (ascii "scalar,ordered-source-and-u")).squeeze H).1
        :: Link.sqDs H ((t.absorb H label (ascii "scalar,ordered-source-and-u")).squeeze H).2 (2 * gens.length) := by
    rw [Nat.add_comm, Link.sqDs_succ H]
  rw [hq]
  refine ⟨rfl, ?_⟩
  rw [foldl_drawStep_digs H z gens _ _ _ _ _ _ hf]
  simp

end Draws

theorem pairsOfDs_length : ∀ (gs : List (ℕ × Fp2 × Fp2)) (ds : List Dig), 2 * gs.length ≤ ds.length →
    (pairsOfDs gs ds).length = gs.length
  | [], _, _ => by simp [pairsOfDs]
  | _ :: _, [], h => by simp at h
  | _ :: _, [_], h => by simp at h; omega
  | _ :: gs, _ :: _ :: ds, h => by
    simp only [List.length_cons] at h
    simp only [pairsOfDs, List.length_cons]
    rw [pairsOfDs_length gs ds (by omega)]

theorem pairsOfDs_getD : ∀ (gs : List (ℕ × Fp2 × Fp2)) (ds : List Dig) (i : ℕ), 2 * gs.length ≤ ds.length →
    i < gs.length → (pairsOfDs gs ds).getD i (0, Fp2.zero, Fp2.zero)
      = ((gs.getD i (0, Fp2.zero, Fp2.zero)).1, challengeFp2Of (ds.getD (2 * i) zeroDig),
        challengeFp2Of (ds.getD (2 * i + 1) zeroDig))
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, [_], _, h, _ => by simp at h; omega
  | g :: gs, d0 :: d1 :: ds, 0, _, _ => by simp [pairsOfDs]
  | g :: gs, d0 :: d1 :: ds, i + 1, h, hi => by
    simp only [List.length_cons] at h hi
    have e : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
    simp only [pairsOfDs, List.getD_cons_succ, e]
    rw [pairsOfDs_getD gs ds i (by omega) (by omega)]

/-- `mapM` over `Option` keeps a first coordinate that each step computes from its input. -/
theorem mapM_fst {α β γ : Type} (f : α → Option (β × γ)) (g : α → β) (hf : ∀ x y, f x = some y → y.1 = g x) :
    ∀ (l : List α) (ys : List (β × γ)), l.mapM f = some ys → ys.map Prod.fst = l.map g
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    rw [List.map_cons, List.map_cons, hf x y hy, mapM_fst f g hf xs zs hzs]

/-- **The opened columns' pairs carry the drawn positions** (one column per position). -/
theorem laterCols_fst (H : HIn → Dig) (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2)
    (pos : List ℕ) (cols : List Opened) (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : laterCols H tags T root point pos cols = some gens) : gens.map Prod.fst = pos := by
  unfold laterCols at h
  rw [mapM_fst _ Prod.fst _ _ gens h, List.map_fst_zip (le_of_eq hl)]
  intro x y hxy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hxy
  obtain ⟨-, -, fu, -, rfl⟩ := hxy
  rfl

/-! ## 2. The reader's words at the executable's digests -/

section Words

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

include hU

/-- A canonical word is the canonical word of its reading. -/
theorem ofK_toK (a : Fp2) (ha : a.Canon) : ofK U hbij (a.toK U) = a :=
  Fp2.toK_injective U hU (ofK_canon U hbij _) ha (toK_ofK U hbij _)

variable {μ ν M Sx : Type} [Fintype μ] (gY : M → ν → K)

/-- **The reader's words at the executable's digests**: for a later rung whose reader is the code's (`p = gP`, the
field reading `Equiv.ofBijective (fp2 U)`), at the reading `hdRd m0 d ms ds w Dp ++ [(mb, dB)]`, `ε`, the points,
the BAT scalar and the pairs as canonical words are `challenge_fp2` of `d`, of `ds`, of `dB`'s first digest, and the
positions `idxOf` of `Dp` with `dB`'s digests `1 + 2q`, `1 + 2q + 1`. -/
theorem wDraws_exec (L : LRungP K μ ν M Sx) (hp : L.p = gP)
    (heF : HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (m0 w mb : List UInt8) (d : Dig) (ms : List (Fp2 × Fp2)) (ds Dp dB : List Dig) (hms : ms.length = L.k)
    (hds : ds.length = L.k) (hDp : Dp.length = L.m2) :
    wEps U hbij L gY (hdRd m0 d ms ds w Dp ++ [(mb, dB)]) = challengeFp2Of d
      ∧ wPts U hbij L gY (hdRd m0 d ms ds w Dp ++ [(mb, dB)]) = ds.map challengeFp2Of
      ∧ wSc U hbij L gY (hdRd m0 d ms ds w Dp ++ [(mb, dB)]) = challengeFp2Of (dB.getD 0 zeroDig)
      ∧ wPairs U hbij L gY (hdRd m0 d ms ds w Dp ++ [(mb, dB)])
        = List.ofFn fun q : Fin L.t => ((Link.idxOf (2 ^ L.h) L.t Dp).getD q 0,
          challengeFp2Of (dB.getD (1 + 2 * q) zeroDig), challengeFp2Of (dB.getD (1 + 2 * q + 1) zeroDig)) := by
  obtain ⟨p, eF, h, k, t, m2, hnQ, gM, gR, enc, e, uw, src, upart, B, W, a, a₃, hasMsg, lab, labB, dec, xOf⟩ := L
  dsimp only at hp heF hms hds hDp ⊢
  subst hp
  obtain rfl := eq_of_heq heF
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).eps
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)]))) = _
    rw [eps_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB]
    exact ofK_toK U hU hbij _ (ZK60.ProtocolClassify.challengeFp2Of_canon _)
  · have hf : (fun j : Fin k => ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).rho
        (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) j)) = fun j : Fin k => challengeFp2Of (ds.getD j zeroDig) := by
      funext j
      erw [rho_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds j j.isLt]
      exact ofK_toK U hU hbij _ (ZK60.ProtocolClassify.challengeFp2Of_canon _)
    show List.ofFn (fun j : Fin k => ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).rho
        (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) j)) = _
    rw [hf]
    subst hds
    have hg : (fun j : Fin ds.length => challengeFp2Of (ds.getD j zeroDig))
        = challengeFp2Of ∘ (fun j : Fin ds.length => ds[(j : ℕ)]) := by
      funext j
      simp [List.getD_eq_getElem?_getD]
    rw [hg, ← List.map_ofFn, List.ofFn_getElem]
  · show ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).beta
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) none) = _
    erw [beta_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds none, batOrder_none]
    exact ofK_toK U hU hbij _ (ZK60.ProtocolClassify.challengeFp2Of_canon _)
  · show (List.ofFn fun q : Fin t => ((((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).pos
        (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) q : Fin (2 ^ h)) : ℕ),
        ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).beta
          (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) (some (q, false))),
        ofK U hbij ((rungRdCode gP (Equiv.ofBijective _ hbij) h k t m2 hnQ gM gR gY).beta
          (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) (some (q, true))))) = _
    congr 1
    funext q
    rw [pos_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds hDp q]
    erw [beta_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds (some (q, false)),
      beta_rd U hbij h k t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds (some (q, true))]
    rw [batOrder_some, batOrder_some,
      ofK_toK U hU hbij _ (ZK60.ProtocolClassify.challengeFp2Of_canon _), ofK_toK U hU hbij _ (ZK60.ProtocolClassify.challengeFp2Of_canon _)]
    simp

end Words

/-! ## 3. An accepted `replay` hands down `outW` at the reading of its digests -/

section ExRd

variable (H : HIn → Dig)

/-- The reading of a later rung's digests on the executable's run: `ε`'s squeeze output after `laterT0`, the fold
rounds' outputs, the positions' `idxCnt` outputs after the next root (from `t2`), the BAT's `1 + 2·checks` outputs after
the label (from `laterT3` at `t3`, `ptarget`, `gens`); the messages are any. -/
def exRd (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (t2 t3 : Tr) (ptarget : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (m0 w mb : List UInt8) : List (List UInt8 × List Dig) :=
  hdRd m0 ((laterT0 H T root b p).squeeze H).1 p.fold.rounds
    (foldDigs H p.fold.rounds ((laterT0 H T root b p).squeeze H).2) w
    (Link.sqDs H (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList)
      (idxCnt T.src.checks T.src.checks))
  ++ [(mb, Link.sqDs H ((laterT3 H t3 ptarget gens).absorb H (ascii "b6b-later-bat-weights")
      (ascii "scalar,ordered-source-and-u")) (1 + 2 * T.src.checks))]

end ExRd

section Replay

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν M Sx : Type} [Fintype μ] (gY : M → ν → K)
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

include hU

/-- **An accepted `replay` hands down `outW` at the reading of its digests**: on `replay … = some b'` (the
transcripts `t2`, `t3`, the target `ptarget` and the pairs `gens` pinned to `replay`'s), `b'.weights` is `outW` of
the incoming weights at `exRd`, for every messages `m0`, `w`, `mb`. -/
theorem replay_outW (L : LRungP K μ ν M Sx) (hp : L.p = gP)
    (heF : HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (b' : Batch) (hh : L.h = T.src.codeLog) (hk : L.k = T.src.rowVars) (ht : L.t = T.src.checks)
    (hm2 : L.m2 = idxCnt T.src.checks T.src.checks) (hn : 0 < T.src.checks)
    (h : replay H tags nttLog T root b p = some b') :
    ∃ point ptarget t2 coeff pos t3 gens,
      foldRounds H p.fold.rounds [] (p.fold.maskSum.add ((challengeFp2Of ((laterT0 H T root b p).squeeze H).1).mul
          b.target)) ((laterT0 H T root b p).squeeze H).2
          (padded T.src b.weights) = some (point, ptarget, t2, coeff)
        ∧ (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
            H T.src.checks T.src.domain = some (pos, t3)
        ∧ laterCols H tags T root point pos p.cols = some gens
        ∧ b'.rows = T.nxt.rows ∧ b'.width = T.nxt.width
        ∧ ∀ m0 w mb, b'.weights
          = outW U hbij L gY nttLog T.src T.nxt b.weights (exRd H T root b p t2 t3 ptarget gens m0 w mb) := by
  obtain ⟨hr, -, -, eps, t1, hd, -, point, ptarget, t2, coeff, hf, pos, t3, hpos, hpl, gens, hg, sc, dtarget, pairs,
    t4, hdr, w, hw, rfl⟩ := (replay_eq_some_iff H tags nttLog T root b p b').mp h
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
  have hgf : gens.map Prod.fst = pos := laterCols_fst H tags T root _ pos p.cols gens hpl hg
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

/-- **An accepted `replay`'s outgoing table is `outB`'s** at the reading of its digests. -/
theorem batchWt_replay (L : LRungP K μ ν M Sx) (hp : L.p = gP)
    (heF : HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij)) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) (b' : Batch) (hh : L.h = T.src.codeLog) (hk : L.k = T.src.rowVars) (ht : L.t = T.src.checks)
    (hm2 : L.m2 = idxCnt T.src.checks T.src.checks) (hn : 0 < T.src.checks)
    (h : replay H tags nttLog T root b p = some b') {R μ' : Type} [Fintype R] [Fintype μ'] [DecidableEq R]
    [DecidableEq μ'] (rowOf : ℕ → R) (colOf : ℕ → μ') :
    ∃ t2 t3 ptarget gens, ∀ m0 w mb, batchWt U b' rowOf colOf
      = batchWt U (outB U hbij L gY nttLog T.src T.nxt b (exRd H T root b p t2 t3 ptarget gens m0 w mb)) rowOf colOf := by
  obtain ⟨-, ptarget, t2, -, -, t3, gens, -, -, -, hr, hw, hW⟩ :=
    replay_outW U hU hbij gY H tags nttLog L hp heF T root b p b' hh hk ht hm2 hn h
  refine ⟨t2, t3, ptarget, gens, fun m0 w mb => ?_⟩
  have e1 : (outB U hbij L gY nttLog T.src T.nxt b (exRd H T root b p t2 t3 ptarget gens m0 w mb)).rows = b'.rows :=
    hr.symm
  have e2 : (outB U hbij L gY nttLog T.src T.nxt b (exRd H T root b p t2 t3 ptarget gens m0 w mb)).width
      = b'.width := hw.symm
  have e3 : (outB U hbij L gY nttLog T.src T.nxt b (exRd H T root b p t2 t3 ptarget gens m0 w mb)).weights
      = b'.weights := (hW m0 w mb).symm
  unfold batchWt
  rw [e1, e2, e3]

end Replay

/-! ## Witness -/

/-- The component's non-vacuity (gate convention): `pairsOfDs` on one position and two digests is that position
with the two digests' `challenge_fp2`s; with one digest it is empty (`foldl_drawStep_digs` needs two squeezes per
position). No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := pairsOfDs [(3, Fp2.zero, Fp2.zero)] [zeroDig, zeroDig]
    = [(3, challengeFp2Of zeroDig, challengeFp2Of zeroDig)]
  honestAccepts _ := pairsOfDs [(3, Fp2.zero, Fp2.zero)] [zeroDig] = []

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterExec
