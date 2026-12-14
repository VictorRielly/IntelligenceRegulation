/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen4 (the coordinator's ruling): the later chain at a
first-rung statement reader `xF` in place of `JFirst.childX` (the joint and block first rungs' bind draws are on
another transcript, so `childX` is `none` on their towers; `SBCx`). Twin of `CenLat2SJ.ljSix_execR` (`ljSix_execRG`; premise `hcx : xF (τ.take J.a₂) = some xθ`).

Every declaration is its original with `xF` for `J.childX` (same proof). No premise carries a conclusion. No
probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the source module's.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLat2SJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXa
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXe
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXh
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXi
import ZK60Formal.Lib.NonVacuity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBX2

open ZK60
open ZK60.Lib
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLat2SJ
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXa
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXb
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXc
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXd
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXe
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXh
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXi

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 authenticateR laterColsR replayR verifyBaseR
  laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenVerSJ (replayR_eq_some_iff laterColsR_isSome_iff verifyBaseR_eq_some_iff
  laterChainR_eq_some_iff baseColAuthR baseColOkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ

section S0

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun

variable (lr : LeafRule)
variable (H : HIn → Dig)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tags : Role → MTag)

end S0

section S1

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK_generatorWeights)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (pairsOfDs ofK_toK exRd drawField_eq replay_outW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps readAll_exec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.HonestClassify (ofK)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterIncl
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun

variable (lr : LeafRule)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)
variable {Sx : Type} (s nxt : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4) (e B : ℕ)
  (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx) (gY : List UInt8 → ℕ → K)

end S1

section S2

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK_generatorWeights)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (pairsOfDs ofK_toK exRd drawField_eq replay_outW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps readAll_exec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.HonestClassify (ofK)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterIncl
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun

variable (lr : LeafRule)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {Sx : Type} (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2 a3 b3 : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)
  (nttLog : ℕ) (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) (bIn : Sx → Batch)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
  {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4)
  (dat : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool)) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
  (Mn : Z → Fin (2 ^ sB.codeLog) → K) (A eA : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (zOf : List (TItem × Dig) → Z) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (H : HIn → Dig) (tags : Role → MTag)

end S2

section S3

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits dotK_generatorWeights)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (pairsOfDs ofK_toK exRd drawField_eq replay_outW)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps readAll_exec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.HonestClassify (ofK)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTowerSound.LaterIncl
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun

variable (lr : LeafRule)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (xF : List (ZK60.Exec.TItem × ZK60.Exec.Dig) → Option (SxF × (Qc → K))) (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (W : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (Vr : Option (List UInt8) → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (ur : Option (List UInt8) → Fin (2 ^ s2.codeLog) → K)
  (Vn : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (eB : ℕ) (Dn : List UInt8 → Fin (2 ^ sB.codeLog) → K)
  {Z : Type} (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (un : List UInt8 → Fin (2 ^ s3.codeLog) → K)
  (Mn : Z → Fin (2 ^ sB.codeLog) → K) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8)
  (zOf : List (TItem × Dig) → Z) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable (H : HIn → Dig) (tags : Role → MTag)

include hU in
/-- **J's later rungs' window ESCAPES at the end of the executable's accepting chain** when the executable's W2 batch
is not `BatchGood` of the table its root names (`evLaterW2`'s conjunct). The chain `τ` is a whole-step prefix `pre`,
then the keyed traces of W2's accepting `replay` (`K2`), W3's (`K3`) and BASE's accepting `verifyBase` (`KB`), then
anything. W2's statement is read by `w2X` (option (A)), W2's incoming batch is `w2BIn`, its data `w2Dat`; every
hand-off is J's (`ljSix_handOK`); W2's doomed start is `w2x_doomed_execG`; BP alive at the end is `ljBP_exec`, whose
weights link is DISCHARGED here (W2's batch through `w2BIn_exec`, W2's and W3's outgoing weights through `lj_replay`).
Premises: the shapes; the first rung's executable values and reading links (`hrd`, `hcx`, `hts`); the executable's
runs; the steps' widths (`hok2`, `hok3`, `hokB`); the window positions; the receivers' entries (`en*`, `t*`) and
window order (`h0`..`h4`); BASE's links `hT`, `hD`, `hM` at W3's reading `(x3, r3)` (`hx3`, `hr3` name it). -/
theorem ljSix_execRG
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    -- the first rung's executable values
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w : List Fp2) (hgw : generatorWeights nttLog s mw s2 ps = some w)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8)
    -- W2's accepting replayR lr
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2) (hx2 : T2.nxt = s3)
    (hc2 : 0 < s2.checks) (hR2 : replayR lr H tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds H p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 H T2 w2Root b2 p2).squeeze
      H).1).mul b2.target)) ((laterT0 H T2 w2Root b2 p2).squeeze H).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb H (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      H T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterColsR lr H tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replayR lr
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3) (hx3' : T3.nxt = sB)
    (hc3 : 0 < s3.checks) (hR3 : replayR lr H tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds H p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 H T3 root3 b3 p3).squeeze
      H).1).mul b3.target)) ((laterT0 H T3 root3 b3 p3).squeeze H).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb H (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      H T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterColsR lr H tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- BASE's accepting run
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hacc : verifyBaseR lr H tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    -- the chain
    (off : Option Dig → UInt64) (pre ZZ K2 K3 KB τ : List (TItem × Dig))
    (hK2 : K2 = (opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2
      gens2 (1 + 2 * T2.src.checks)))).map (keyE kk off))
    (hK3 : K3 = (opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3
      gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off))
    (hKB : KB = (opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))).map
      (keyE kk off))
    (hτ : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ))))
    (hpre : tRem W pre = some 0)
    (hok2 : Link.StpOK (fun c => W (c + off kk)) b2.tr.counter
      (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) b3.tr.counter
      (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))
    (hokB : Link.StpOK (fun c => W (c + off kk)) bB.tr.counter
      (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))
    -- the windows
    (ha2 : a2 = pre.length + 4)
    (hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)))).length
      + (lt3Stps ptarget2 gens2).length)
    (ha3 : a3 = (pre ++ K2).length + 4)
    (hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL p3 (idxCnt T3.src.checks
      T3.src.checks)))).length + (lt3Stps ptarget3 gens3).length)
    (haB : aB = (pre ++ K2 ++ K3).length + 3) (haP : aP = (pre ++ K2 ++ K3).length + 6)
    (h0 : a2 ≤ b2a) (h1 : b2a ≤ a3) (h2 : a3 ≤ b3a) (h3 : b3a ≤ aB) (h4 : aB ≤ aP)
    (en1 : b2a < τ.length) (u1 : tRem W (τ.take b2a) = some 0)
    (en2 : a3 < τ.length) (u2 : tRem W (τ.take a3) = some 0)
    (en3 : b3a < τ.length) (u3 : tRem W (τ.take b3a) = some 0)
    (en4 : aB < τ.length) (u4 : tRem W (τ.take aB) = some 0)
    (en5 : aP < τ.length) (u5 : tRem W (τ.take aP) = some 0)
    (u0 : tRem W (τ.take a2) = some 0)
    -- the first rung's reading links
    (ha2F : J.a₂ ≤ pre.length + 4)
    (hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd m0 (T.squeeze H).1 rounds
      (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : xF (τ.take J.a₂) = some xθ)
    -- W2's batch
    (hr : b2.rows = s2.rows) (hw : b2.width = s2.width) (hwb : b2.weights = firstW s w ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (Vr (some w2Root.toList)))
    -- BASE's labels and links at W3's reading
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2XG (xF := xF) J a₃F labF a2 (τ.take a2), exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2
      (fpB [p2.fold.maskSum]) p2.nextRoot.toList (ascii "scalar,ordered-source-and-u")))
    (hr3 : r3 = exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (hT : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2)).nextT
      (ljGY3 sB hnB eB Dn)
      (LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2) nttLog Vn
        (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)))
      ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2a kk (w2XG (xF := xF) J a₃F labF a2)).nextDat (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2
        e3 B2 B3 W a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2) Vn)
        (ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)) (w2Dat U Vr ur) Vn un) x3 r3
        = bB.target.toK U)
    (hD : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Dn ((ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2)).msgY r3)
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      Mn (zOf (LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB))
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.m.toK U) :
    everSt W (handL W (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF a2)
      nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB (w2Dat U Vr ur) un Mn A eA aB hasMsgB labB zOf
        relB aP hmP labP LaterBaseRd.extB)) τ := by
  subst ha2 haB haP
  -- lengths
  have hK2l : 4 ≤ K2.length := by
    rw [hK2, List.length_map, Block.opTrace_length]
    unfold lStps
    rw [Link.stpsOps_append, List.length_append]
    have e : (Link.stpsOps (lPre T2 w2Root b2)).length = 4 := rfl
    omega
  -- W2's doomed start
  have hdoom := w2x_doomed_execG (xF := xF) U hU hbij J a₃F labF nttLog s mw tsOf s2 hn2 hq2 e2 B2 W b2a kk Vr ur H
    (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2XG (xF := xF) J a₃F labF (pre.length + 4)) Vn)
    hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t'
    hbt w hgw xθ ts hts m0 w2 mb b2.tr T2 w2Root b2
    (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)) ++ (lt3Stps ptarget2 gens2
      ++ rdStps (LaterRd.rsLB (1 + 2 * T2.src.checks)))) kk off pre (K3 ++ (KB ++ ZZ)) τ
    (by rw [hτ, hK2]; rfl) ha2F hrd hcx hr hw hwb hng
  -- the prefixes' whole steps
  have hpre2 : tRem W (pre ++ K2) = some 0 := by
    rw [hK2]
    exact LaterRd.tRem_keyed H W kk off pre b2.tr _ hpre hok2
  have hpre3 : tRem W (pre ++ K2 ++ K3) = some 0 := by
    rw [hK3]
    exact LaterRd.tRem_keyed H W kk off (pre ++ K2) b3.tr _ hpre2 hok3
  -- W3's reading at BASE's header, and W2's within it
  set K0B := (opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bPre sB rootB pB))).map (keyE kk off) with hK0B
  have hbHd : LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB
      = (pre ++ K2) ++ ((opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks)
        ptarget3 gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off) ++ K0B) := by
    unfold LaterBaseRd.bHd
    rw [← hK3]
    simp only [List.append_assoc]
    rfl
  obtain ⟨hn3x, hW3⟩ := lj_replayR lr U hU hbij H tags nttLog s3 sB hn3 hq3 e3 B3 W a3 b3a kk
    (ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2XG (xF := xF) J a₃F labF (pre.length + 4))).nextX
    (ljGY3 sB hnB eB Dn) T3 root3 b3 p3 bB hs3 hx3' hc3 hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3 hpos3 hg3
    off (pre ++ K2) K0B hpre2 hok3 ha3 hb3
  have hK3l : 4 ≤ K3.length := by
    rw [hK3, List.length_map, Block.opTrace_length]
    unfold lStps
    rw [Link.stpsOps_append, List.length_append]
    have e : (Link.stpsOps (lPre T3 root3 b3)).length = 4 := rfl
    omega
  have htk3 : ((pre ++ K2) ++ ((opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks
      T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))).map (keyE kk off) ++ K0B)).take a3
      = pre ++ (K2 ++ (K3 ++ K0B).take 4) := by
    rw [← hK3, ha3, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  obtain ⟨hn2x, hW2⟩ := lj_replayR lr U hU hbij H tags nttLog s2 s3 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk
    (w2XG (xF := xF) J a₃F labF (pre.length + 4)) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2XG (xF := xF) J a₃F labF (pre.length + 4)) Vn) T2 w2Root b2 p2 b3 hs2 hx2 hc2 hR2 point2 ptarget2 t22 coeff2 pos2 t32
    gens2 hf2 hpos2 hg2 off pre ((K3 ++ K0B).take 4) hpre hok2 rfl hb2
  have htk2 : (pre ++ ((opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks)
      ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk off) ++ (K3 ++ K0B).take 4)).take (pre.length + 4)
      = τ.take (pre.length + 4) := by
    have hle : pre.length + 4 ≤ (pre ++ K2).length := by
      rw [List.length_append]
      omega
    rw [← hK2, hτ, ← List.append_assoc pre K2, ← List.append_assoc pre K2, List.take_append_of_le_length hle,
      List.take_append_of_le_length hle]
  have hxB : (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2XG (xF := xF) J a₃F labF (pre.length + 4))).nextX (LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk off sB rootB bB pB)
      = some (x3, r3) := by
    rw [hbHd]
    refine hn3x.trans ?_
    have e2 : (ljW2 U hbij s2 hn2 hq2 e2 B2 W (pre.length + 4) b2a kk (w2XG (xF := xF) J a₃F labF (pre.length + 4))).nextX
        (pre ++ (K2 ++ (K3 ++ K0B).take 4)) = some (w2XG (xF := xF) J a₃F labF (pre.length + 4) (τ.take (pre.length + 4)),
          exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
            (ascii "scalar,ordered-source-and-u")) := by
      rw [hK2]
      refine hn2x.trans ?_
      rw [htk2]
    rw [htk3, e2, hx3, hr3]
  -- W2's incoming batch, and the weights link
  have hx1 : (w2XG (xF := xF) J a₃F labF (pre.length + 4) (τ.take (pre.length + 4))).1 = some (some xθ, hdRd m0 (T.squeeze H).1
      rounds (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
    show ((fL J a₃F labF).readAll (τ.take (pre.length + 4))).map
      (fun r => (xF ((τ.take (pre.length + 4)).take J.a₂), r)) = _
    rw [hrd, List.take_take, Nat.min_eq_left ha2F, hcx]
    rfl
  have hw2in := w2BIn_exec U hU hbij J a₃F labF nttLog s s2 mw tsOf H hp heF hm2 ht0 T rounds hkr eps t1 heps x0 point
    ptarget t2 c' hfr tw pos t3 hpos t5 label gens hgf z sc tg ps t' hbt w hgw hm xθ ts hts m0 w2 mb _ hx1
  have hwB : (outB U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2XG (xF := xF) J a₃F labF (pre.length + 4))) (ljGY3 sB hnB eB Dn) nttLog s3 sB (ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3
        B2 B3 W (pre.length + 4) b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF (pre.length + 4)) nttLog Vn
        (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) x3) r3).weights = bB.weights := by
    rw [hx3, hr3]
    show outW U hbij (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
      (w2XG (xF := xF) J a₃F labF (pre.length + 4))) (ljGY3 sB hnB eB Dn) nttLog s3 sB (outW U hbij (ljW2 U hbij s2 hn2 hq2 e2 B2 W
        (pre.length + 4) b2a kk (w2XG (xF := xF) J a₃F labF (pre.length + 4))) (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W
          (pre.length + 4) b2a a3 b3a kk (w2XG (xF := xF) J a₃F labF (pre.length + 4)) Vn) nttLog s2 s3
          (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf (w2XG (xF := xF) J a₃F labF (pre.length + 4)
            (τ.take (pre.length + 4)))).weights
          (exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
            (ascii "scalar,ordered-source-and-u")))
        (exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
          (ascii "scalar,ordered-source-and-u")) = _
    rw [hw2in, ← hwb]
    unfold ljW2
    rw [← hW2]
    unfold ljW3
    rw [← hW3]
  have hBP := ljBP_execR lr U hU hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
    (w2XG (xF := xF) J a₃F labF (pre.length + 4)) nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB
    (w2Dat U Vr ur) un Mn A eA hasMsgB labB zOf relB hmP labP H tags rootB bB pB tB hacc hcB off (pre ++ K2 ++ K3) ZZ
    hpre3 hokB hM0 hl0 hmP0 hlP x3 r3 hxB hwB hT hD hM
  have hτB : τ = (pre ++ K2 ++ K3) ++ ((opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB
      (idxCnt sB.checks sB.checks)))).map (keyE kk off) ++ ZZ) := by
    rw [hτ, ← hKB]
    simp only [List.append_assoc]
  refine ljSix_end U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W (pre.length + 4) b2a a3 b3a kk
    (w2XG (xF := xF) J a₃F labF (pre.length + 4)) nttLog Vn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf) eB Dn hqB
    (w2Dat U Vr ur) un Mn A eA ((pre ++ K2 ++ K3).length + 3) hasMsgB labB zOf relB ((pre ++ K2 ++ K3).length + 6) hmP
    labP LaterBaseRd.extB hU hgeo2 hrows2 hmw2 h642 (w2_hin U hbij J a₃F labF nttLog s s2 mw tsOf) hgeo3 hrows3 hmw3
    h643 hBr h0 h1 h2 h3 h4 τ en1 u1 en2 u2 en3 u3 en4 u4 en5 u5 ?_ u0 hdoom
  rw [hτB]
  exact hBP

end S3

/-! ## Non-vacuity -/

section NonVac

open ZK60 ZK60.Exec ZK60.B6b.TowerExec

end NonVac

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`ZK60.Lib.SegmentRun.JRunSoundClosure.CenLat2SJ`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLat2SJ.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ZK60.Lib.SegmentRun.JRunSoundClosure.CenLat2SJ.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBX2
