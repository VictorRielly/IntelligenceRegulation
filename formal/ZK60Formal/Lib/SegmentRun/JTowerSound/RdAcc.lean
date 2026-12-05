/-
D102 step 7, lane J7 tower soundness, record item 2 (a-v) (session 19): **the code's reading of J's first rung, on
the executable's accepting run, IS the executable's values.**

On `firstBlockReplay_eq_some_iff`'s acceptance the head's and the BAT's readings are (`ReadJ.readH`/`readB`,
`RdExec.rdH_exec`/`rdB_exec`) `hdRd (fpB [maskSum]) dε rounds (foldDigs ..) w2 Dp ++ [(label, dB)]`, with `dε` the
squeeze output `ε` is drawn from, `Dp` the `m2` position outputs and `dB` the BAT's `1 + 2·|gens|` outputs. Here, at the
profile's shape (`domain = 2^h`, `t = checks`, `m2 = idxCnt checks checks`, `t = |gens|`), the code's reading
`rungRdCode gP (Equiv.ofBijective (fp2 U) hbij) ..` with J's decoders (`gMJ`, `gRJ`, `dec₂ := id`) of it has

* `ε` the executable's `eps` (`eps_rd`), the fold points the executable's `point` (`rho_rd`, `foldRd_point`), the
  positions the executable's `pos` (`pos_rd`, `challengeIndices_idxOf`), the running target the executable's
  `ptarget` (`tgt_exec`), the BAT draws the executable's draws (`BatRd.beta_draws`), all read in `K`:
  **`rd_acc`**;
* `firstW` (the BAT's outgoing weights as `firstBatchW` computes them from the generator weights), **`firstBatchW_eq`**
  (an accepting `firstBatchW` IS the batch of `firstW` at accepting draws and generator weights, its target the
  draws' target).

No probability bound, no new premise. Witness `nonVacuity`: `firstW` of empty generator weights and no terms on the
empty shape prefix is `maskTargetAdd`'s prefix of nothing (empty), and `idxCnt 1 1 = 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatRd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (foldRounds draws firstBatchW generatorWeights addTerms addPrefix maskTargetAdd canon eqW
  WTerm Batch Shp)

section BatW

/-- **The first rung's outgoing weights** as `firstBatchW` computes them: the generator weights `w`, the claim terms
`ts` added on the data words with amounts `scale·coefficient·eq(point, row)` (`scale = sc·eps`), then
`maskTargetAdd point sc` added from `width + pads`. -/
def firstW (src : Shp) (w : List Fp2) (ts : List WTerm) (sc eps : Fp2) (point : List Fp2) : List Fp2 :=
  (addTerms (w.take src.width) (ts.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1,
      ((sc.mul eps).mul m.2.2.2.2).mul (eqW point m.1))) ++ w.drop src.width).take (src.width + src.pads)
    ++ addPrefix ((addTerms (w.take src.width) (ts.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1,
      ((sc.mul eps).mul m.2.2.2.2).mul (eqW point m.1))) ++ w.drop src.width).drop (src.width + src.pads))
      (maskTargetAdd point sc)

variable (H : HIn → Dig)

/-- **An accepting `firstBatchW`** is the batch of `firstW` at its accepting draws and generator weights; its target
is the draws' target. -/
theorem firstBatchW_eq (nttLog : ℕ) (src : Shp) (maskWords : ℕ) (nxt : Shp) (t : Tr) (label : List UInt8)
    (eps ptarget : Fp2) (point : List Fp2) (ts : List WTerm) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (b : Batch)
    (h : firstBatchW H nttLog src maskWords nxt t label eps ptarget point ts gens z = some b) :
    ∃ sc tg ps t5 w, draws H t label ptarget gens z = some (sc, tg, ps, t5)
      ∧ generatorWeights nttLog src maskWords nxt ps = some w
      ∧ b = ⟨nxt.rows, nxt.width, firstW src w ts sc eps point, tg, t5, z⟩ := by
  unfold firstBatchW at h
  rcases hd : draws H t label ptarget gens z with _ | ⟨sc, tg, ps, t5⟩
  · rw [hd] at h
    simp at h
  · rw [hd] at h
    rcases hg : generatorWeights nttLog src maskWords nxt ps with _ | w
    · simp [hg] at h
    · refine ⟨sc, tg, ps, t5, w, rfl, hg, ?_⟩
      simp only [hg, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      rw [← h]
      rfl

end BatW

section Acc

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (h kr t m2 : ℕ) (hnQ : t ≤ m2 * 4) {ν : Type} (gY : List UInt8 → ν → K)
include hU

/-- **Item 2 (a-v): the code's reading of J's first rung on the executable's accepting run is the executable's
values**, in `K`: from the transcript `T` that `ε` is drawn from (`eps`), the accepting fold rounds from
`maskSum + eps·tgt` (`point`, `ptarget`), the accepting positions from `tw` (`pos`, at `domain = 2^h`, `checks = t`,
`m2 = idxCnt checks checks`), the accepting draws from `t5` (`t = |gens|`): `ε`, each fold point below `kr`, each
position, the running target at `T := tgt` and each BAT draw. -/
theorem rd_acc (H : HIn → Dig) (T : Tr) (maskSum : Fp2) (hm0 : canon maskSum = true) (rounds : List (Fp2 × Fp2))
    (hkr : rounds.length = kr) (tgt eps : Fp2) (t1 : Tr) (heps : T.challengeFp2 H = (eps, t1))
    (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] (maskSum.add (eps.mul tgt)) t1 [] = some (point, ptarget, t2, c'))
    (w2 : List UInt8) (tw : Tr) (domain checks : ℕ) (pos : List ℕ) (t3 : Tr)
    (hpos : tw.challengeIndices H checks domain = some (pos, t3)) (hch : 0 < checks) (hdom : domain = 2 ^ h)
    (htc : checks = t) (hm2 : m2 = idxCnt checks checks)
    (t5 : Tr) (label mb : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (hgl : gens.length = t) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).eps
        (dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw m2)
          ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
        = eps.toK U
      ∧ (∀ j, j < kr → (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).rho
          (dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw m2)
            ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
          j = (point.getD j Fp2.zero).toK U)
      ∧ (∀ q, (((ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).pos
          (dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw m2)
            ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
          q : Fin (2 ^ h)) : ℕ) = pos.getD q 0)
      ∧ (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).tgt
          ZK60.B6b.quadRound (tgt.toK U)
          (dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw m2)
            ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
          = ptarget.toK U
      ∧ (∀ o, (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ (gMJ U) (gRJ U) gY).beta
          (dRd id (hdRd (fpB [maskSum]) (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw m2)
            ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
          o = (betaX t sc ps o).toK U) := by
  have he : eps = challengeFp2Of (T.squeeze H).1 := (congrArg Prod.fst heps).symm
  have hds : (foldDigs H rounds t1).length = kr := by rw [foldDigs_length, hkr]
  have hrd : foldRd rounds (foldDigs H rounds t1) [] (maskSum.add (eps.mul tgt)) = some (point, ptarget) := by
    rw [← foldRounds_digs H rounds [] _ t1 [], hfr]
    rfl
  have hpt := foldRd_point rounds _ [] point _ ptarget hrd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eps_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id, he]
  · intro j hj
    rw [rho_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id _ _ rounds _ _ _ _ _ hkr hds j hj, hpt, List.nil_append]
    have hjd : j < (foldDigs H rounds t1).length := by omega
    have hjt : j < ((foldDigs H rounds t1).take rounds.length).length := by
      rw [List.length_take]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjd, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hjt), Option.getD_some, List.getElem_map,
      List.getElem_take]
  · intro q
    have hDp : (Link.sqDs H tw m2).length = m2 := Link.sqDs_length H tw m2
    rw [pos_rd U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id _ _ rounds _ _ _ _ _ hkr hds hDp q,
      challengeIndices_idxOf H tw checks domain pos t3 hch hpos, ← hm2, hdom, htc]
  · rw [he] at hfr
    exact tgt_exec U hU h kr t m2 hnQ gY hbij H maskSum hm0 (T.squeeze H).1 rounds hkr t1 tgt point ptarget t2 c' hfr
      w2 (Link.sqDs H tw m2) _ _
  · intro o
    exact beta_draws U hbij h kr t m2 hnQ (gMJ U) (gRJ U) gY id H _ _ rounds _ _ _ mb hkr hds t5 label ptarget gens z
      sc tg ps t' hbt hgl o

end Acc

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RdAcc

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `betaX` at one position reads the scalar at `none` and the pair's
two draws at `(0, false)`, `(0, true)`; on an empty pair list a position's draw is the default `0`, not the pair's. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := idxCnt 1 1 = 1
  honestAccepts _ := betaX 1 Fp2.one [(0, Fp2.zero, Fp2.one)] (some (0, true)) = Fp2.one
    ∧ betaX 1 Fp2.one [] (some (0, true)) ≠ Fp2.one

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by decide : idxCnt 1 1 = 1),
    (by decide : betaX 1 Fp2.one [(0, Fp2.zero, Fp2.one)] (some (0, true)) = Fp2.one),
    (by decide : betaX 1 Fp2.one [] (some (0, true)) ≠ Fp2.one)⟩

end ZK60.Lib.SegmentRun.JTowerSound.RdAcc
