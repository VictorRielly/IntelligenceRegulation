/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L18: **W2's statement reader at
the executable's run**, and **W2's doomed start from `evLaterW2`'s conjunct** at the executable.

`LaterW2X.w2x_doomed_of` needs the reader to return the W2 batch `b2` the tower computes: its weights (`hwt`) and its
target (`htg`). Here both are proved at the executable:

* **the weights**: on the first rung's accepting run (`firstBlockReplay_eq_some_iff`: `ε` from `T`, the fold rounds,
  the positions `pos`, the opened columns `gens`, the BAT draws `(sc, tg, ps)` and the generator weights `w`), at the
  reading of its digests `hdRd .. ++ [(mb, BAT outputs)]` the reader's weights `w2Wts` ARE `firstW s w ts sc ε point`
  (`firstBatchW_eq`'s, i.e. `b2.weights`), given the claim-terms link `tsOf (x, θ) = ts`: **`w2Wts_exec`** (by
  `LaterExec.wDraws_exec` at the reading record `fL`, `draws_digs`, `foldRd_point`, `challengeIndices_idxOf` and
  **`oldCols_fst`**: the opened columns carry the drawn positions);
* **the root and the target, by position**: on a chain `pre ++ keyed trace of (lPre T root b ++ rest) ++ Z` the bytes
  at `|pre| + 2` are the root's and at `|pre| + 3` the target's (`absAt_lPre`; `Link.absAt_take` reused), so the
  target the reader names reads in `K` as `b.target` (`toK_fromBytes_toBytes`, `batchGood_congrK`: no canonicity needed);
* **`w2x_doomed_exec`**: W2's head (`ljW2` with the reader `w2X`) starts DOOMED at its window `|pre| + 4` when the
  executable's W2 batch `b2` (of W2's shape, weights `firstW ..`) is not `BatchGood` of the table its root names:
  `evLaterW2`'s `¬ BatchGood b2 (Vw2 log w2Root)` at `Vr (some w2Root.toList) = Vw2 log w2Root`.

Named premises (reading links, none carrying a conclusion): `hrd` (the first rung's complete reading of the header
before W2's window is the executable's digests: the tower lane's `ReadJ.readH`/`readB`, `RdExec.rdH_exec`/`rdB_exec`),
`hcx` (its statement), `hts` (the statement's claim terms are the executable's `claimBatch` terms), and the first
rung's instance facts `hp`, `heF`, `hh`, `hm2` (each `rfl` at `FirstJ.jfJ`).

Witness (`nonVacuity`): `toK_fromBytes_toBytes` at a NON-canonical word (`c0 = p`, whose bytes decode to `0`): the
decoded word differs (failure fixture: `fromBytes_toBytes` needs `Canon`) while its value in `K` agrees. No probability
bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2X
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterW2E

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block (absAt)
open ZK60.B6b
open ZK60.B6b.TowerExec (Batch Shp WTerm generatorWeights ptsK draws foldRounds oldCols OldCol FirstGeo Role)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (wDraws_exec draws_digs pairsOfDs_getD pairsOfDs_length mapM_fst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. Byte facts -/

section Bytes

variable {K : Type} [Field K] [Algebra GF K]

/-- **A word's bytes decode to the same value in `K`** (no canonicity: `Fp::new` reduces once). -/
theorem toK_fromBytes_toBytes (U : K) (a : Fp2) : (Fp2.fromBytes a.toBytes).toK U = a.toK U := by
  unfold Fp2.fromBytes Fp2.toBytes Fp.toBytes Fp2.toK
  rw [List.take_left' (le64_length _), List.drop_left' (le64_length _),
    List.take_of_length_le (by rw [le64_length]), ofLE64_le64, ofLE64_le64, Fp.toGF_new, Fp.toGF_new]
  rfl

/-- `BatchGood` reads the target only in `K`. -/
theorem batchGood_congrK {R μ ι : Type} [Fintype ι] (U : K) (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R)
    (colOf : ℕ → μ) (b b' : Batch) (hr : b.rows = b'.rows) (hw : b.width = b'.width) (hwt : b.weights = b'.weights)
    (ht : b.target.toK U = b'.target.toK U) (V : R → ι → K) :
    BatchGood U enc e rowOf colOf b V ↔ BatchGood U enc e rowOf colOf b' V := by
  unfold BatchGood batchClaim
  rw [hr, hw, hwt, ht]

end Bytes

/-! ## 2. The root and the target by position -/

section Pos

variable (H : HIn → Dig)

/-- **The root and the target by position**: on `pre ++ keyed trace of (lPre T root b ++ rest) ++ Z`, the bytes at
`|pre| + 2` are the root's and at `|pre| + 3` the incoming target's. -/
theorem absAt_lPre (t : Tr) (T : ZK60.B6b.TowerExec.Trans) (root : Dig) (b : Batch) (rest : List Link.Stp)
    (kk : Option Dig) (off : Option Dig → UInt64) (pre Z : List (TItem × Dig)) :
    absAt (pre ++ ((opTrace H t (Link.stpsOps (lPre T root b ++ rest))).map (keyE kk off) ++ Z)) (pre.length + 2)
        = some root.toList
      ∧ absAt (pre ++ ((opTrace H t (Link.stpsOps (lPre T root b ++ rest))).map (keyE kk off) ++ Z))
        (pre.length + 3) = some (fpB [b.target]) := by
  rw [Link.stpsOps_append, Block.opTrace_append, List.map_append, List.append_assoc]
  constructor <;>
  · unfold absAt
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by
      rw [List.length_map, Block.opTrace_length]
      simp [lPre, Link.stpsOps, Link.Stp.ops])]
    simp [lPre, Link.stpsOps, Link.Stp.ops, opTrace, keyE, keyT]

end Pos

/-! ## 3. The opened columns carry the drawn positions -/

section Cols

variable (H : HIn → Dig) (tags : Role → MTag)

/-- **The first rung's opened columns' pairs carry the drawn positions** (one column per position). -/
theorem oldCols_fst (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol)
    (gens : List (ℕ × Fp2 × Fp2)) (hl : pos.length = cols.length)
    (h : oldCols H tags G aRoot hRoot point pos cols = some gens) : gens.map Prod.fst = pos := by
  unfold oldCols at h
  rw [mapM_fst _ Prod.fst _ _ gens h, List.map_fst_zip (le_of_eq hl)]
  intro x y hxy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ZK60.B6b.TowerExec.guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq] at hxy
  obtain ⟨-, -, -, fu, -, rfl⟩ := hxy
  rfl

end Cols

/-! ## 4. The reader's weights at the executable -/

section Wts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (H : HIn → Dig)

include hU in
/-- **The reader's weights at the first rung's executable digests are `firstW` of the executable's values** (so
`b2.weights` by `firstBatchW_eq`): `ε` from `T`, the accepting fold rounds from any start `x0`, the accepting positions
from `tw`, the accepting BAT draws from `t5` over `gens` carrying those positions, the generator weights `w` at the
draws' pairs, and the statement's claim terms `ts` (`hts`). -/
theorem w2Wts_exec (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w : List Fp2) (hgw : generatorWeights nttLog s mw nxt ps = some w)
    (xθ : Sx × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8) :
    w2Wts U hbij J a₃F labB nttLog s nxt mw tsOf (some (some xθ,
        hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
          ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
      = firstW s w ts sc eps point := by
  set dB := Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length) with hdB
  obtain ⟨hwE, hwP, hwS, hwQ⟩ := wDraws_exec U hU hbij (fun _ _ => 0) (fL J a₃F labB) hp heF m0 w2 mb
    (T.squeeze H).1 rounds (foldDigs H rounds t1) (Link.sqDs H tw J.m2) dB hkr
    (by rw [foldDigs_length, hkr]; rfl) (Link.sqDs_length H tw J.m2)
  -- `ε`
  have he : eps = challengeFp2Of (T.squeeze H).1 := (congrArg Prod.fst heps).symm
  -- the fold points
  have hrd : foldRd rounds (foldDigs H rounds t1) [] x0 = some (point, ptarget) := by
    rw [← foldRounds_digs H rounds [] x0 t1 [], hfr]
    rfl
  have hpt := foldRd_point rounds _ [] point x0 ptarget hrd
  rw [List.take_of_length_le (le_of_eq (by rw [foldDigs_length])), List.nil_append] at hpt
  -- the positions
  have hposE := challengeIndices_idxOf H tw J.t (2 ^ J.h) pos t3 ht0 hpos
  have hgl : gens.length = J.t := by
    rw [← List.length_map (f := Prod.fst), hgf, hposE, Link.idxOf_length]
    have := (idxCnt_bounds J.t J.t ht0 (by omega)).1
    rw [Link.sqDs_length]
    omega
  obtain ⟨hsc, hpairs⟩ := draws_digs H t5 label ptarget gens z sc tg ps t' hbt
  have hQ : wPairs U hbij (fL J a₃F labB) (fun _ _ => 0)
      (hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2) ++ [(mb, dB)]) = ps := by
    rw [hwQ, hpairs]
    have hdl : 2 * gens.length ≤ (dB.drop 1).length := by
      rw [List.length_drop, hdB, Link.sqDs_length]
      omega
    apply List.ext_getElem
    · rw [List.length_ofFn, pairsOfDs_length _ _ hdl, hgl]
      rfl
    · intro q hq hq'
      have hqt : q < J.t := by simpa [fL] using hq
      have hqg : q < gens.length := by rw [hgl]; exact hqt
      conv_rhs => rw [List.getElem_eq_getD (0, Fp2.zero, Fp2.zero), pairsOfDs_getD _ _ _ hdl hqg]
      conv_lhs => rw [List.getElem_ofFn]
      have hg1 : (gens.getD q (0, Fp2.zero, Fp2.zero)).1 = pos.getD q 0 := by
        rw [← hgf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        rw [List.getElem?_eq_getElem hqg]
        rfl
      rw [hg1, hposE, ← hm2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have e1 : 1 + 2 * q + 1 = 1 + (2 * q + 1) := by ring
      rw [e1]
      rfl
  show (match generatorWeights nttLog s mw nxt (wPairs U hbij (fL J a₃F labB) (fun _ _ => 0)
      (hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2) ++ [(mb, dB)])) with
    | some w => firstW s w (tsOf xθ) (wSc U hbij (fL J a₃F labB) (fun _ _ => 0)
        (hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2) ++ [(mb, dB)]))
        (wEps U hbij (fL J a₃F labB) (fun _ _ => 0)
          (hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2) ++ [(mb, dB)]))
        (wPts U hbij (fL J a₃F labB) (fun _ _ => 0)
          (hdRd m0 (T.squeeze H).1 rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2) ++ [(mb, dB)]))
    | none => []) = _
  rw [hQ, hgw]
  dsimp only
  rw [hts, hwS, hwE, hwP, hsc, he, hpt]

end Wts

/-! ## 5. W2's doomed start at the executable -/

section Doom

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (s2 : Shp) (hn2 : 0 < s2.width) (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (e2 B2 : ℕ)
  (W : UInt64 → ℕ) (b2a : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)
variable (H : HIn → Dig)

include hU in
/-- **W2's head starts DOOMED at the executable** (`evLaterW2`'s conjunct): on a chain `pre ++ keyed trace of (lPre T
w2Root b2 ++ rest) ++ Z` (W2's window `a2 = |pre| + 4`), with the first rung's complete reading of the header before
the window the executable's digests (`hrd`), its statement `xθ` (`hcx`) and the statement's claim terms the
executable's (`hts`), an executable W2 batch `b2` of W2's shape with weights `firstW s w ts sc ε point` (the first
rung's accepting values, `firstBatchW_eq`) that is NOT `BatchGood` of the table its root names makes W2's head start
doomed. -/
theorem w2x_doomed_exec (gY : List UInt8 → ℕ → K)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w : List Fp2) (hgw : generatorWeights nttLog s mw s2 ps = some w)
    (xθ : Sx × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8)
    (tL : Tr) (TL : ZK60.B6b.TowerExec.Trans) (w2Root : Dig) (b2 : Batch) (rest : List Link.Stp)
    (kL : Option Dig) (off : Option Dig → UInt64) (pre Z : List (TItem × Dig))
    (hdr : List (TItem × Dig))
    (hhdr : hdr = pre ++ ((opTrace H tL (Link.stpsOps (lPre TL w2Root b2 ++ rest))).map (keyE kL off) ++ Z))
    (ha2 : J.a₂ ≤ pre.length + 4)
    (hrd : (fL J a₃F labB).readAll (hdr.take (pre.length + 4)) = some (hdRd m0 (T.squeeze H).1 rounds
      (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : J.childX (hdr.take J.a₂) = some xθ)
    (hr : b2.rows = s2.rows) (hw : b2.width = s2.width) (hwb : b2.weights = firstW s w ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (Vr (some w2Root.toList))) :
    ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2X J a₃F labB (pre.length + 4))).head gY
      (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labB nttLog s s2 mw tsOf)) (w2Dat U Vr ur)).St
        (hdr.take (pre.length + 4)) [] := by
  have hpos2 := absAt_lPre H tL TL w2Root b2 rest kL off pre Z
  rw [← hhdr] at hpos2
  have hroot : absAt (hdr.take (pre.length + 4)) (pre.length + 4 - 2) = some w2Root.toList := by
    rw [show pre.length + 4 - 2 = pre.length + 2 by omega, Link.absAt_take hdr _ _ (by omega)]
    exact hpos2.1
  have htgb : absAt (hdr.take (pre.length + 4)) (pre.length + 4 - 1) = some (fpB [b2.target]) := by
    rw [show pre.length + 4 - 1 = pre.length + 3 by omega, Link.absAt_take hdr _ _ (by omega)]
    exact hpos2.2
  have hcx' : J.childX ((hdr.take (pre.length + 4)).take J.a₂) = some xθ := by
    rw [List.take_take, Nat.min_eq_left ha2]
    exact hcx
  have hx1 : (w2X J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).1 = some (some xθ, hdRd m0 (T.squeeze H).1
      rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
    show ((fL J a₃F labB).readAll (hdr.take (pre.length + 4))).map
      (fun r => (J.childX ((hdr.take (pre.length + 4)).take J.a₂), r)) = _
    rw [hrd, hcx']
    rfl
  have hwt : w2Wts U hbij J a₃F labB nttLog s s2 mw tsOf (w2X J a₃F labB (pre.length + 4)
      (hdr.take (pre.length + 4))).1 = b2.weights := by
    rw [hx1, hwb]
    exact w2Wts_exec U hU hbij J a₃F labB nttLog s s2 mw tsOf H hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point
      ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t' hbt w hgw xθ ts hts m0 w2 mb
  have hx2 : (w2X J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).2.1 = some w2Root.toList := hroot
  have hx3 : (w2X J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).2.2 = some (fpB [b2.target]) := htgb
  refine w2x_doomed U hbij J a₃F labB nttLog s mw tsOf s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk Vr ur gY hdr ?_
  intro hg
  rw [hx2] at hg
  refine hng ((batchGood_congrK U _ e2 _ _
    (w2B U hbij J a₃F labB nttLog s s2 mw tsOf (w2X J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4)))) b2
    hr.symm hw.symm hwt ?_ _).mp ((batchGood_nrmB U hbij _ e2 _ _ s2 _ rfl rfl _).mp hg))
  show (tgW (w2X J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4)))).toK U = b2.target.toK U
  unfold tgW
  rw [hx3]
  show (Fp2.fromBytes (fpB [b2.target])).toK U = b2.target.toK U
  rw [show fpB [b2.target] = b2.target.toBytes by simp [fpB]]
  exact toK_fromBytes_toBytes U b2.target

end Doom

/-! ## Fixtures -/

/-- The fixture word: `c0 = p` (non-canonical), `c1 = 0`. -/
def w2eNC : Fp2 := ⟨⟨P64⟩, ⟨0⟩⟩

/-- The component's non-vacuity (gate convention): at the NON-canonical word `w2eNC` (`c0 = p`, premise), its bytes decode to
the zero word (failure fixture: `fromBytes_toBytes` needs `Canon`, so the decoded word differs), while its value in
`GF` read through `toK_fromBytes_toBytes` is the same. No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := w2eNC.c0.v.toNat = gP
  honestAccepts _ := Fp2.fromBytes w2eNC.toBytes ≠ w2eNC
    ∧ (Fp2.fromBytes w2eNC.toBytes).toK (algebraMap GF GF 0) = w2eNC.toK (algebraMap GF GF 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, by decide, toK_fromBytes_toBytes _ w2eNC⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
