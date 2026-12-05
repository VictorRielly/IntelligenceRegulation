/-
D102 step 7, lane J7 tower soundness, record item 2 (a) (session 18): **the model reader's values on J's accepting
chain are the executable's.**

The first rung's head reader (`JFirst.R₂h`) reads, from `a₂ = n1J + 1`, the rounds `rdOut rsH ..` of segment 2's keyed
trace (`ReadJ.readH`), and the BAT tail's reader reads `rdOut rsB ..` (`ReadJ.readB`). Here those readings are written
out on the executable's run, and the code's reading `rungRdCode` of them is identified with the executable's values,
read in the field `K` through `toK` (the field reading `eF := Equiv.ofBijective (fp2 U) hbij`, `p := gP`).

* `trace_rd_cons`, **`rdOut_trace_cons`**, **`rdOut_trace_append`**: the reading of message rounds off their keyed
  trace, round by round (each round: its message and its squeeze outputs);
* `fRd` (the fold rounds' reading), `rdOut_folds` (the fold rounds' reading is their messages with `foldDigs`);
* `hdRd` (the head's reading shape), **`rdH_exec`** (the head's reading on segment 2's trace after the target absorb:
  the mask sum with `ε`'s squeeze output, the fold rounds with theirs, the W2 root with the `m2` position outputs);
  **`rdB_exec`** (the BAT's reading: its label message with the `wB` outputs);
* the code's reading of `hdRd .. ++ [BAT]`: **`eps_rd`** (`ε` is `challengeFp2Of` of its output, in `K`), `mask_rd`,
  **`rho_rd`** (fold point `j` is `challengeFp2Of` of fold output `j`), `y_rd` (the W2 message), **`pos_rd`** (the
  positions are `idxOf` of the position outputs), **`beta_rd`** (BAT draw `o` is `challengeFp2Of` of output
  `batOrder t o`);
* the executable's side: **`foldRd_point`** (the accepting fold rounds' point is `challengeFp2Of` of their outputs),
  `idxCnt_bounds`, **`challengeIndices_idxOf`** (the accepting positions are `idxOf` of the `idxCnt` outputs).

No probability bound, no new premise. Witness `nonVacuity`: `fRd` of one round is its message with its output, and
`foldRd_point`'s conclusion on that round; `idxCnt_bounds` at `275` checks (`69` squeezes).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.ReadJ
import ZK60Formal.LinkW16MaskChain
import ZK60Formal.LinkW16Parse

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (foldRounds)

/-! ## 1. Readings of message rounds off their keyed trace -/

section RdTrace

variable (H : HIn → Dig) (k : Option Dig) (off : Option Dig → UInt64)

/-- Keyed entries keep their digests. -/
theorem keyE_snd (l : List (TItem × Dig)) : (l.map (keyE k off)).map Prod.snd = l.map Prod.snd := by
  simp [keyE, List.map_map, Function.comp_def]

/-- The trace of a round's steps then the rest. -/
theorem trace_rd_cons (r : List UInt8 × List UInt8 × ℕ) (rs : List (List UInt8 × List UInt8 × ℕ)) (t : Tr) :
    opTrace H t (Link.stpsOps (rdStps (r :: rs)))
      = (TItem.absorb r.1 r.2.1, (t.absorb H r.1 r.2.1).state)
        :: (opTrace H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze)
          ++ opTrace H (runOps H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze))
            (Link.stpsOps (rdStps rs))) := by
  rw [rdStps_cons, Link.stpsOps_cons, Link.stpsOps_cons]
  show opTrace H t (Op.absorb r.1 r.2.1 :: (List.replicate r.2.2 Op.squeeze ++ Link.stpsOps (rdStps rs))) = _
  rw [opTrace, Block.opTrace_append]

/-- **The reading of a round off its keyed trace**: its message and its squeeze outputs, then the rest. -/
theorem rdOut_trace_cons (r : List UInt8 × List UInt8 × ℕ) (rs : List (List UInt8 × List UInt8 × ℕ)) (t : Tr) :
    rdOut (r :: rs) ((opTrace H t (Link.stpsOps (rdStps (r :: rs)))).map (keyE k off))
      = (r.2.1, (opTrace H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze)).map Prod.snd)
        :: rdOut rs ((opTrace H (runOps H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze))
          (Link.stpsOps (rdStps rs))).map (keyE k off)) := by
  have hl : ((opTrace H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze)).map (keyE k off)).length
      = r.2.2 := by
    rw [List.length_map, Block.opTrace_length, List.length_replicate]
  rw [trace_rd_cons, List.map_cons, List.map_append, rdOut, List.drop_one, List.tail_cons, List.take_left' hl,
    keyE_snd, Nat.add_comm 1, List.drop_succ_cons, List.drop_left' hl]

/-- **The reading of two runs of rounds** is the first run's reading then the second's, from the transcript after
the first. -/
theorem rdOut_trace_append : ∀ (rs rs' : List (List UInt8 × List UInt8 × ℕ)) (t : Tr),
    rdOut (rs ++ rs') ((opTrace H t (Link.stpsOps (rdStps (rs ++ rs')))).map (keyE k off))
      = rdOut rs ((opTrace H t (Link.stpsOps (rdStps rs))).map (keyE k off))
        ++ rdOut rs' ((opTrace H (runOps H t (Link.stpsOps (rdStps rs))) (Link.stpsOps (rdStps rs'))).map
          (keyE k off))
  | [], rs', t => rfl
  | r :: rs, rs', t => by
    have hR : runOps H t (Link.stpsOps (rdStps (r :: rs)))
        = runOps H (runOps H (t.absorb H r.1 r.2.1) (List.replicate r.2.2 Op.squeeze)) (Link.stpsOps (rdStps rs)) := by
      rw [rdStps_cons, Link.stpsOps_cons, Link.stpsOps_cons]
      show runOps H t (Op.absorb r.1 r.2.1 :: (List.replicate r.2.2 Op.squeeze ++ Link.stpsOps (rdStps rs))) = _
      rw [runOps, runOps_append]
    rw [List.cons_append, rdOut_trace_cons, rdOut_trace_cons, rdOut_trace_append rs rs', List.cons_append, hR]

/-- **The fold rounds' reading**: each round's message (its two coefficients) with its one squeeze output. -/
def fRd (ms : List (Fp2 × Fp2)) (ds : List Dig) : List (List UInt8 × List Dig) :=
  (ms.zip ds).map (fun p => (fpB [p.1.1, p.1.2], [p.2]))

theorem fRd_length (ms : List (Fp2 × Fp2)) (ds : List Dig) (h : ds.length = ms.length) :
    (fRd ms ds).length = ms.length := by
  simp [fRd, h]

/-- The fold rounds as message rounds (label, the two coefficients, one squeeze). -/
def fRs (ms : List (Fp2 × Fp2)) : List (List UInt8 × List UInt8 × ℕ) :=
  ms.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2], 1))

/-- **The fold rounds' reading off their keyed trace** is `fRd` of `foldDigs`. -/
theorem rdOut_folds : ∀ (ms : List (Fp2 × Fp2)) (t : Tr),
    rdOut (fRs ms) ((opTrace H t (Link.stpsOps (rdStps (fRs ms)))).map (keyE k off)) = fRd ms (foldDigs H ms t)
  | [], _ => rfl
  | m :: ms, t => by
    show rdOut ((ascii "b6b-source-fold-round", fpB [m.1, m.2], 1) :: fRs ms)
      ((opTrace H t (Link.stpsOps (rdStps ((ascii "b6b-source-fold-round", fpB [m.1, m.2], 1) :: fRs ms)))).map
        (keyE k off)) = _
    rw [rdOut_trace_cons, rdOut_folds ms]
    rfl

/-- **The head's reading shape**: round 0 (the mask sum and `ε`'s output), the fold rounds, the W2 round. -/
def hdRd (m0 : List UInt8) (d : Dig) (ms : List (Fp2 × Fp2)) (ds : List Dig) (w : List UInt8) (Dp : List Dig) :
    List (List UInt8 × List Dig) :=
  (m0, [d]) :: (fRd ms ds ++ [(w, Dp)])

/-- **The head's reading on the executable's run**: from the transcript `T1'` after the target absorb, the head's
rounds read off segment 2's keyed trace are the mask sum with `ε`'s squeeze output, the fold rounds with `foldDigs`
from `ε`'s transcript `t2`, the W2 root with the `m2` outputs after it (`tw`: the transcript after the fold rounds and
the W2 absorb). -/
theorem rdH_exec (P : JSegP) (o : JHd) (T1' : Tr) :
    rdOut (rsH P o) ((opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE k off))
      = hdRd (fpB [o.rung.fold.maskSum])
          ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).1
          o.rung.fold.rounds
          (foldDigs H o.rung.fold.rounds
            ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2)
          o.rung.w2Root.toList
          (Link.sqDs H ((runOps H ((T1'.absorb H (ascii "b6b-source-fold-mask-sum")
              (fpB [o.rung.fold.maskSum])).squeeze H).2 (Link.stpsOps (foldStps (foldAb o)))).absorb H
            (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList) P.m2) := by
  have hf : (foldAb o).map (fun f => (f.1, f.2, (1 : ℕ))) = fRs o.rung.fold.rounds := by
    simp [foldAb, fRs, List.map_map, Function.comp_def]
  unfold rsH
  rw [rdOut_trace_cons, rdOut_trace_append, hf, rdOut_folds, rdOut_trace_cons, ← hf, rdStps_map1]
  rfl

/-- **The BAT's reading on the executable's run**: its label message with the `wB` outputs after the label absorb. -/
theorem rdB_exec (wB : ℕ) (t : Tr) :
    rdOut (rsB wB) ((opTrace H t (Link.stpsOps (rdStps (rsB wB)))).map (keyE k off))
      = [(ascii "scalar,ordered-source-and-u",
          Link.sqDs H (t.absorb H (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) wB)] := by
  unfold rsB
  rw [rdOut_trace_cons]
  rfl

end RdTrace

/-! ## 2. The code's reading of the head's and the BAT's rounds -/

section CodeRd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (h kr t m2 : ℕ) (hnQ : t ≤ m2 * 4) {ν Msg M : Type} (gM : M → K) (gR : M → Msg) (gY : M → ν → K)
  (dec : List UInt8 → M)

/-- The decoded reading (messages by `dec`, digests as halves), as the child's state reads it. -/
def dRd (r : List (List UInt8 × List Dig)) : List (M × List Dg) := r.map (fun q => (dec q.1, q.2.map halves))

variable (m0 : List UInt8) (d : Dig) (ms : List (Fp2 × Fp2)) (ds : List Dig) (w : List UInt8) (Dp : List Dig)
  (mb : List UInt8) (dB : List Dig)

/-- **`ε` read by the code is the executable's `challenge_fp2` of `ε`'s output**, in `K`. -/
theorem eps_rd :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).eps
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) = (challengeFp2Of d).toK U := by
  rw [challengeFp2Of_toK U hbij]
  rfl

/-- The U sum read by the code is round 0's message, decoded. -/
theorem mask_rd :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).mask
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) = gM (dec m0) := rfl

/-- The fold rounds' entries of the decoded reading (`kr` fold rounds). -/
theorem fents_rd (hms : ms.length = kr) (hds : ds.length = kr) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).fents
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) = dRd dec (fRd ms ds) := by
  show ((dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])).drop 1).take kr = _
  have hl : (dRd dec (fRd ms ds)).length = kr := by
    rw [dRd, List.length_map, fRd_length ms ds (by rw [hds, hms]), hms]
  have hl' : ((fRd ms ds).map (fun q => (dec q.1, q.2.map halves))).length = kr := hl
  rw [hdRd, List.cons_append, dRd, List.map_cons, List.drop_one, List.tail_cons, List.append_assoc, List.map_append,
    List.take_left' hl']
  rfl

/-- **Fold point `j` read by the code is `challenge_fp2` of fold output `j`**, in `K`. -/
theorem rho_rd (hms : ms.length = kr) (hds : ds.length = kr) (j : ℕ) (hj : j < kr) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).rho
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) j = (challengeFp2Of (ds.getD j zeroDig)).toK U := by
  unfold ZK60.B6b.RungRd.rho
  rw [fents_rd U hbij h kr t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds, challengeFp2Of_toK U hbij]
  have hjm : j < ms.length := by omega
  have hjd : j < ds.length := by omega
  have hz : (ms.zip ds)[j]? = some (ms[j]'hjm, ds[j]'hjd) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
  rw [dRd, fRd, List.map_map, List.getElem?_map, hz, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjd]
  rfl

/-- The fold points beyond the `kr` rounds are `0`. -/
theorem rho_rd_ge (hms : ms.length = kr) (hds : ds.length = kr) (j : ℕ) (hj : kr ≤ j) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).rho
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) j = 0 := by
  unfold ZK60.B6b.RungRd.rho
  rw [fents_rd U hbij h kr t m2 hnQ gM gR gY dec m0 d ms ds w Dp mb dB hms hds]
  have hl : (dRd dec (fRd ms ds)).length = kr := by
    rw [dRd, List.length_map, fRd_length ms ds (by rw [hds, hms]), hms]
  rw [List.getElem?_eq_none (by omega)]
  rfl

/-- Entry `kr + 1` of the decoded reading is the W2 round's. -/
theorem rdW2_ent (hms : ms.length = kr) (hds : ds.length = kr) :
    (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)]))[kr + 1]? = some (dec w, Dp.map halves) := by
  have hl : (fRd ms ds).length = kr := by rw [fRd_length ms ds (by rw [hds, hms]), hms]
  rw [hdRd, List.cons_append, dRd, List.map_cons, List.getElem?_cons_succ, List.append_assoc, List.map_append,
    List.getElem?_append_right (by rw [List.length_map, hl]), List.length_map, hl, Nat.sub_self]
  rfl

/-- Entry `kr + 2` of the decoded reading is the BAT round's. -/
theorem rdBat_ent (hms : ms.length = kr) (hds : ds.length = kr) :
    (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)]))[kr + 2]? = some (dec mb, dB.map halves) := by
  have hl : (fRd ms ds).length = kr := by rw [fRd_length ms ds (by rw [hds, hms]), hms]
  rw [hdRd, List.cons_append, dRd, List.map_cons, List.getElem?_cons_succ, List.append_assoc, List.map_append,
    List.getElem?_append_right (by rw [List.length_map, hl]; exact Nat.le_succ kr), List.length_map, hl,
    show kr + 1 - kr = 1 by omega]
  rfl

/-- The W2 message read by the code is the W2 round's message, decoded. -/
theorem y_rd (hms : ms.length = kr) (hds : ds.length = kr) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).y
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) = gY (dec w) := by
  unfold ZK60.B6b.RungRd.y
  rw [show (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).k = kr from rfl,
    rdW2_ent kr dec m0 d ms ds w Dp mb dB hms hds]
  rfl

/-- **The positions read by the code are `idxOf` of the position outputs** (as numbers). -/
theorem pos_rd (hms : ms.length = kr) (hds : ds.length = kr) (hDp : Dp.length = m2) (q : Fin t) :
    (((ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).pos
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) q : Fin (2 ^ h)) : ℕ)
      = (Link.idxOf (2 ^ h) t Dp).getD q 0 := by
  unfold ZK60.B6b.RungRd.pos
  rw [show (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).k = kr from rfl,
    rdW2_ent kr dec m0 d ms ds w Dp mb dB hms hds]
  exact Link.idxCode_sqDs h hnQ Dp hDp q

/-- **BAT draw `o` read by the code is `challenge_fp2` of BAT output `batOrder t o`**, in `K`. -/
theorem beta_rd (hms : ms.length = kr) (hds : ds.length = kr) (o : Option (Fin t × Bool)) :
    (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).beta
      (dRd dec (hdRd m0 d ms ds w Dp ++ [(mb, dB)])) o
      = (challengeFp2Of (dB.getD (ZK60.B6b.batOrder t o) zeroDig)).toK U := by
  unfold ZK60.B6b.RungRd.beta
  rw [show (ZK60.B6b.rungRdCode gP (Equiv.ofBijective _ hbij) h kr t m2 hnQ gM gR gY).k = kr from rfl,
    rdBat_ent kr dec m0 d ms ds w Dp mb dB hms hds, challengeFp2Of_toK U hbij]
  show fp2Field gP (2 ^ 128) _ ((dB.map halves).getD _ dg0) = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases hx : dB[(ZK60.B6b.batOrder t o : ℕ)]? with _ | x
  · rfl
  · rfl

end CodeRd

/-! ## 3. The executable's side -/

section ExecSide

/-- **The accepting fold rounds' point is `challenge_fp2` of their squeeze outputs** (appended to the start). -/
theorem foldRd_point : ∀ (ms : List (Fp2 × Fp2)) (ds : List Dig) (pt pt' : List Fp2) (tg tg' : Fp2),
    foldRd ms ds pt tg = some (pt', tg') → pt' = pt ++ (ds.take ms.length).map challengeFp2Of
  | [], _, pt, pt', tg, tg', h => by
    simp only [foldRd, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_nil, List.take_zero, List.map_nil, List.append_nil]
  | _ :: _, [], _, _, _, _, h => by simp [foldRd] at h
  | m :: ms, d :: ds, pt, pt', tg, tg', h => by
    simp only [foldRd] at h
    split_ifs at h
    rw [foldRd_point ms ds _ pt' _ tg' h, List.length_cons, List.take_succ_cons, List.map_cons, List.append_assoc,
      List.singleton_append]

/-- `idxCnt`'s squeeze count covers the wanted indices with less than one squeeze to spare. -/
theorem idxCnt_bounds : ∀ (fuel rem : ℕ), 0 < rem → rem ≤ 4 * fuel →
    rem ≤ 4 * idxCnt fuel rem ∧ 4 * idxCnt fuel rem < rem + 4 ∧ idxCnt fuel rem ≤ fuel
  | 0, rem, _, h1 => absurd h1 (by omega)
  | fuel + 1, rem, h0, h1 => by
    by_cases h4 : rem ≤ 4
    · have hc : idxCnt (fuel + 1) rem = 1 := by rw [idxCnt]; simp [h4, show rem ≠ 0 by omega]
      rw [hc]
      omega
    · have hc : idxCnt (fuel + 1) rem = idxCnt fuel (rem - 4) + 1 := by
        rw [idxCnt]; simp [h4, show rem ≠ 0 by omega]
      obtain ⟨ha, hb, hf⟩ := idxCnt_bounds fuel (rem - 4) (by omega) (by omega)
      rw [hc]
      omega

/-- **The accepting positions are `idxOf` of the `idxCnt n n` squeeze outputs.** -/
theorem challengeIndices_idxOf (H : HIn → Dig) (t : Tr) (n bound : ℕ) (pos : List ℕ) (t' : Tr) (hn : 0 < n)
    (h : t.challengeIndices H n bound = some (pos, t')) :
    pos = Link.idxOf bound n (Link.sqDs H t (idxCnt n n)) := by
  unfold Tr.challengeIndices at h
  split_ifs at h
  obtain ⟨hb, hc, hf⟩ := idxCnt_bounds n n hn (by omega)
  rw [Link.idxLoop_sqDs H bound (idxCnt n n) n t n [] hn hb hc hf] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1, List.nil_append]

end ExecSide

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.RdExec

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): `idxCnt` at J's `275` checks is `69` squeezes (`idxCnt_bounds`'
premises hold there); `fRd` of one fold round with one output is that round's message with that output, and with no
output it is empty (so the reading needs the outputs). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := idxCnt 275 275 = 69 ∧ 0 < 275 ∧ 275 ≤ 4 * 275
  honestAccepts _ := fRd [(Fp2.zero, Fp2.zero)] [zeroDig] = [(fpB [Fp2.zero, Fp2.zero], [zeroDig])]
    ∧ fRd [(Fp2.zero, Fp2.zero)] [] ≠ [(fpB [Fp2.zero, Fp2.zero], [zeroDig])]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨by decide, by norm_num, by norm_num⟩, rfl, by simp [fRd]⟩

end ZK60.Lib.SegmentRun.JTowerSound.RdExec
