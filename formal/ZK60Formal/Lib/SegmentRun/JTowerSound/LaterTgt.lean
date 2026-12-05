/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L9 (record item 2b, the target
link): **at a later rung's executable reading, the model's next target IS the executable's batched target**, outside
the extraction events.

A later rung's receiver (`LRungP.nextDat`, `rung_hand`, `base_hand`) carries the MODEL's next target `LRungP.nextT`
(the extracted table and U row at the drawn positions, the code's running target and draws). The executable's
outgoing batch carries `draws`' target `tg` (the opened columns' values). Here, for a later rung whose reader is the
code's with J's decoders (`p = gP`, `eF = Equiv.ofBijective (fp2 U)`, `gM = gMJ`, `gR = gRJ`, `dec = id`), at the
reading `exRd` of an accepting `replay`'s digests (`LaterRd.readAll_exec` reads it off the chain) the two agree in
`K`, given the two column links at the reading's points and positions (`hF`: the model's folded source at position
`q` is the opened column's `fold_q`; `hUu`: the U row at position `q` is the column's `U_q`). The links are the
extraction facts (the extracted table agrees with the authenticated opened columns), outside the extraction-failure
events; they name values, not the conclusion. This is `TgtNext.tgt_next` (the tower lane's, for any `LaterRung`)
composed with the later rung's running target (`RdTgt.tgt_rd`, `foldRd_toK`) and draws (`BatRd.beta_draws`).

**What is proved.**
* `gens_len` (an accepting later rung opens one column per position: `|gens| = checks`);
* **`nextT_exec`**: `L.nextT gY Wt dat x (exRd …) = tg.toK U` on the accepting `ε` draw, fold rounds, positions,
  columns and BAT, when the statement's incoming target is `b.target` (`hT`) and the column links hold.
Premises: the reader is the code's with J's decoders (`hp`, `heF`, `hgM`, `hgR`, `hdec`), the rung's numbers are the
source shape's (`hh`, `hk`, `ht`, `hm2`), at least one check (`hn`), the U sum canonical (`hmc`, `replay`'s own
guard). No probability bound.

Witness (`nonVacuity`): `idxOf` of no squeeze outputs gives no positions (so `gens_len` needs `hpos`'s outputs), and
of one output gives at most four.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.TgtNext

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterTgt

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd drawField_eq laterCols_fst)
open ZK60.Circuit (GF gP)

variable (H : HIn → Dig) (tags : Role → MTag)

/-- **An accepting later rung opens one column per position**: `|gens| = checks`. -/
theorem gens_len (T : Trans) (root : Dig) (point : List Fp2) (t2 : Tr) (p : LaterP) (pos : List ℕ) (t3 : Tr)
    (gens : List (ℕ × Fp2 × Fp2)) (hn : 0 < T.src.checks)
    (hpos : (t2.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain = some (pos, t3)) (hpl : pos.length = p.cols.length)
    (hg : laterCols H tags T root point pos p.cols = some gens) : gens.length = T.src.checks := by
  have hposE := challengeIndices_idxOf H _ T.src.checks T.src.domain pos t3 hn hpos
  have hgf : gens.map Prod.fst = pos := laterCols_fst H tags T root _ pos p.cols gens hpl hg
  rw [← List.length_map (f := Prod.fst), hgf, hposE, Link.idxOf_length]
  have := (idxCnt_bounds T.src.checks T.src.checks hn (by omega)).1
  rw [Link.sqDs_length]
  omega

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Sx : Type} [Fintype μ]

include hU

/-- **The model's next target at a later rung's executable reading is the executable's batched target**, in `K`, when
the statement's incoming target is the batch's and the reading's folded source and U row at the drawn positions are
the opened columns' values. -/
theorem nextT_exec (L : LRungP K μ ν (List UInt8) Sx) (hp : L.p = gP)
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
    (hg : laterCols H tags T root point pos p.cols = some gens) (sc tg : Fp2) (pairs : List (ℕ × Fp2 × Fp2))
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
  have hgl : gens.length = T.src.checks := gens_len H tags T root point t2 p pos t3 gens hn hpos hpl hg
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

end ZK60.Lib.SegmentRun.JTowerSound.LaterTgt

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterTgt

open ZK60.Exec

/-- The component's non-vacuity (gate convention): `idxOf` of no squeeze outputs gives no positions, and of one output
at most four (`gens_len` reads its count off the `idxCnt` outputs, four indices per output). No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (Link.idxOf 8 3 []).length = 0
  honestAccepts _ := (Link.idxOf 8 3 [zeroDig]).length = 3

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), show (Link.idxOf 8 3 []).length = 0 by rw [Link.idxOf_length]; rfl,
    show (Link.idxOf 8 3 [zeroDig]).length = 3 by rw [Link.idxOf_length]; rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterTgt
