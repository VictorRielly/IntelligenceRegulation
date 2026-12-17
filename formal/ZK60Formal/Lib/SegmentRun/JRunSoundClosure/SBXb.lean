/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `LaterW2E.w2x_doomed_exec` (`w2x_doomed_execG`; premise `hcx : xF (hdr.take J.a₂) = some xθ`).

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2E
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa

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

end Bytes

/-! ## 2. The root and the target by position -/

section Pos

variable (H : HIn → Dig)

end Pos

/-! ## 3. The opened columns carry the drawn positions -/

section Cols

variable (H : HIn → Dig) (tags : Role → MTag)

end Cols

/-! ## 4. The reader's weights at the executable -/

section Wts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s nxt : Shp) (mw : ℕ)
  (tsOf : Sx × (Qc → K) → List WTerm)
variable (H : HIn → Dig)

end Wts

/-! ## 5. W2's doomed start at the executable -/

section Doom

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ Sx Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (Sx × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ Sx Q) (a₃F : ℕ) (labB : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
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
theorem w2x_doomed_execG (gY : List UInt8 → ℕ → K)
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
    (hcx : xF (hdr.take J.a₂) = some xθ)
    (hr : b2.rows = s2.rows) (hw : b2.width = s2.width) (hwb : b2.weights = firstW s w ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (Vr (some w2Root.toList))) :
    ¬ ((ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2XG (xF := xF) J a₃F labB (pre.length + 4))).head gY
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
  have hcx' : xF ((hdr.take (pre.length + 4)).take J.a₂) = some xθ := by
    rw [List.take_take, Nat.min_eq_left ha2]
    exact hcx
  have hx1 : (w2XG (xF := xF) J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).1 = some (some xθ, hdRd m0 (T.squeeze H).1
      rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
    show ((fL J a₃F labB).readAll (hdr.take (pre.length + 4))).map
      (fun r => (xF ((hdr.take (pre.length + 4)).take J.a₂), r)) = _
    rw [hrd, hcx']
    rfl
  have hwt : w2Wts U hbij J a₃F labB nttLog s s2 mw tsOf (w2XG (xF := xF) J a₃F labB (pre.length + 4)
      (hdr.take (pre.length + 4))).1 = b2.weights := by
    rw [hx1, hwb]
    exact w2Wts_exec U hU hbij J a₃F labB nttLog s s2 mw tsOf H hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point
      ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t' hbt w hgw xθ ts hts m0 w2 mb
  have hx2 : (w2XG (xF := xF) J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).2.1 = some w2Root.toList := hroot
  have hx3 : (w2XG (xF := xF) J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4))).2.2 = some (fpB [b2.target]) := htgb
  refine w2x_doomedG (xF := xF) U hbij J a₃F labB nttLog s mw tsOf s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk Vr ur gY hdr ?_
  intro hg
  rw [hx2] at hg
  refine hng ((batchGood_congrK U _ e2 _ _
    (w2B U hbij J a₃F labB nttLog s s2 mw tsOf (w2XG (xF := xF) J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4)))) b2
    hr.symm hw.symm hwt ?_ _).mp ((batchGood_nrmB U hbij _ e2 _ _ s2 _ rfl rfl _).mp hg))
  show (tgW (w2XG (xF := xF) J a₃F labB (pre.length + 4) (hdr.take (pre.length + 4)))).toK U = b2.target.toK U
  unfold tgW
  rw [hx3]
  show (Fp2.fromBytes (fpB [b2.target])).toK U = b2.target.toK U
  rw [show fpB [b2.target] = b2.target.toBytes by simp [fpB]]
  exact toK_fromBytes_toBytes U b2.target

end Doom

/-! ## Fixtures -/

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JTowerSound.LaterW2E`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.LaterW2E.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JTowerSound.LaterW2E.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb
