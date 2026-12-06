/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L42: **the cover at `.later` in
`hcLater`'s shape** (`FinJ4.jrun_JH4` / `FinJH.jrun_JH`, window `.inr (k, .later)`), in the tower's `.first` pattern
(`FirstCtCov.ctCover`).

* **`lj_log`**: the run's log `((runF C S Ar chs).runLog G).2` is the block prover `Ar.bind (ret ∘ f)`'s log (the run
  prover projected to the block, `FinJ4.cbA_jcProver`'s form) followed by the forest hashing's log (two
  `SoundRO.runLog_bind` steps): `LaterCovX.ljCoverX`'s log `(Adv.runLog G).2 ++ Rl`;
* **`LaterFacts`**: `ljCoverX`'s premises that depend on the run, at one oracle `G` and the forest prover's output
  `Ar.run G`, together with the log identity `hP` (as `lj_log` gives it);
* **`ljCover`**: `∀ G, Acc G → Bad G → Xo G ∨ LaterFacts .. G` gives `∀ G, Acc G → Bad G → evWin .. Ar chs w G ∨
  (Xo G ∨ XwL .. G)`: `hcLater` at one block with `Acc := RunAcc ..`, `Bad := evLater ..` and `Xw (.inr (k, .later))
  := Xo ∨ XwL ..` at the block prover `Adv` (`Xo` the side events of the facts' providers, if any; `XwL`'s
  probability is at most `4·(collBound T Dig + (2T² + 2T)/|Dig|)`, `LaterSide.xwL_bound`).

Premises: `ljCoverX`'s, split into the fixed ones (geometry, labels, the window `hwin` / `hsh`, the decodes `rW` ..
`rMf`, the verifier part `V`, the lane bounds) and `LaterFacts` (per oracle); nothing carries a conclusion. No new
probability bound.

Witness (`nonVacuity`): `lcw_log`, the log of a two-query composition is the first query followed by the second
(`runLog_bind`, what `lj_log` applies twice); failure fixture `lcw_fail`: it is not the first computation's log alone.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/

import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCovX

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterCovW

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A hng_oRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL side_w2 side_w3 side_base lj_sides side4)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovJ (ljCoverJ)
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (runF forestOC ChainEncF)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)

/-! ## 1. The log of the run at a block prover -/

section Log

variable {I O : Type} {ι It : Type} {α γ : Type}

/-- **The run's log is the block prover's log followed by the verifier's** (two `SoundRO.runLog_bind` steps): with
the block prover `Ar.bind (ret ∘ f)` (the run prover projected to the block, `FinJ4.cbA_jcProver`'s form), the log of
`runF C S Ar chs` is its log followed by the forest hashing's log. -/
theorem lj_log (C : ChainEncF ι It I O) (S : Steps It) (Ar : OC I O α) (chs : α → List (ι × List It)) (f : α → γ)
    (G : I → O) :
    ((runF C S Ar chs).runLog G).2
      = ((Ar.bind (fun o => OC.ret (f o))).runLog G).2 ++ ((forestOC C S (chs (Ar.run G))).runLog G).2 := by
  unfold runF
  rw [OC.runLog_bind, OC.runLog_bind]
  simp [OC.runLog]

end Log

/-! ## 2. The later window's facts at one oracle, and the cover in `hcLater`'s shape -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ β : Type} (Adv : OC (QB L) Dig γ) (tags : Role → MTag) (h64 : 64 ≤ L)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K)
  (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

variable {W α : Type} {domain : List UInt8} {hL : (startMsg domain).length ≤ L} {sk : List CSk} {εmax : ENNReal}
  {sHd : ℕ} {hd : α → List (ItF R Ks L)}

set_option linter.unusedVariables false in
/-- **The later window's facts at one oracle** (the premises of `LaterCovX.ljCoverX` that depend on the run, at the
forest prover's output `Ar.run G`): the run's log is the block prover `Adv`'s log followed by a suffix `Rl`, and the
first rung's executable values, the three accepting replays, the `c_T` chain split, the windows' positions, the
reading links, W2's batch not `BatchGood` at `Vw2A`, the readings, the chain on the forest, the four root decodes,
the chain identities and the Merkle query memberships. -/
def LaterFacts (kB : Option Dig) (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W) (V : γ → OC (QB L) Dig β)
    (rW r3f rBf rMf : γ → Dig) (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) :
    Prop :=
  ∃ (Rl : List (QB L × Dig))
    (hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
      = (Adv.runLog G).2 ++ Rl)
    (T : Tr)
    (rounds : List (Fp2 × Fp2))
    (hkr : rounds.length = J.kr)
    (eps : Fp2)
    (t1 : Tr)
    (heps : T.challengeFp2 (liftH G) = (eps, t1))
    (x0 : Fp2)
    (point : List Fp2)
    (ptarget : Fp2)
    (t2 : Tr)
    (c' : List Fp2)
    (hfr : foldRounds (liftH G) rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr)
    (pos : List ℕ)
    (t3 : Tr)
    (hpos : tw.challengeIndices (liftH G) J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr)
    (label : List UInt8)
    (gens : List (ℕ × Fp2 × Fp2))
    (hgf : gens.map Prod.fst = pos)
    (z : Bool)
    (sc tg : Fp2)
    (ps : List (ℕ × Fp2 × Fp2))
    (t' : Tr)
    (hbt : draws (liftH G) t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w0 : List Fp2)
    (hgw : generatorWeights nttLog s mw s2 ps = some w0)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K))
    (ts : List WTerm)
    (hts : tsOf xθ = ts)
    (m0 w2 mb : List UInt8)
    (T2 : Trans)
    (w2Root : Dig)
    (b2 : Batch)
    (p2 : LaterP)
    (b3 : Batch)
    (hs2 : T2.src = s2)
    (hx2 : T2.nxt = s3)
    (hc2 : 0 < s2.checks)
    (hR2 : replay (liftH G) tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2)
    (ptarget2 : Fp2)
    (t22 : Tr)
    (coeff2 : List Fp2)
    (pos2 : List ℕ)
    (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds (liftH G) p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T2 w2Root
      b2 p2).squeeze (liftH G)).1).mul b2.target)) ((laterT0 (liftH G) T2 w2Root b2 p2).squeeze (liftH G)).2 (padded
      T2.src b2.weights) = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions")
      p2.nextRoot.toList).challengeIndices (liftH G) T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols (liftH G) tags T2 w2Root point2 pos2 p2.cols = some gens2)
    (T3 : Trans)
    (root3 : Dig)
    (p3 : LaterP)
    (bB : Batch)
    (hs3 : T3.src = s3)
    (hx3' : T3.nxt = sB)
    (hc3 : 0 < s3.checks)
    (hR3 : replay (liftH G) tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2)
    (ptarget3 : Fp2)
    (t23 : Tr)
    (coeff3 : List Fp2)
    (pos3 : List ℕ)
    (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds (liftH G) p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 (liftH G) T3 root3
      b3 p3).squeeze (liftH G)).1).mul b3.target)) ((laterT0 (liftH G) T3 root3 b3 p3).squeeze (liftH G)).2 (padded
      T3.src b3.weights) = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb (liftH G) (ascii "b6b-later-bind-next-before-old-positions")
      p3.nextRoot.toList).challengeIndices (liftH G) T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols (liftH G) tags T3 root3 point3 pos3 p3.cols = some gens3)
    (rootB : Dig)
    (pB : BaseP)
    (tB : Tr)
    (hvB : verifyBase (liftH G) tags sB rootB bB pB = some tB)
    (hcB : 0 < sB.checks)
    (offK : Option Dig → UInt64)
    (pre ZZ K2 K3 KB τ : List (TItem × Dig))
    (hK2 : K2 = (opTrace (liftH G) b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks)
      ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK))
    (hK3 : K3 = (opTrace (liftH G) b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks)
      ptarget3 gens3 (1 + 2 * T3.src.checks)))).map (keyE kk offK))
    (hKB : KB = (opTrace (liftH G) bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks
      sB.checks)))).map (keyE kk offK))
    (hτR : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ))))
    (hpre : tRem Wf pre = some 0)
    (hok2 : Link.StpOK (fun c => Wf (c + offK kk)) b2.tr.counter (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks
      T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))
    (hok3 : Link.StpOK (fun c => Wf (c + offK kk)) b3.tr.counter (lStps T3 root3 b3 p3 (idxCnt T3.src.checks
      T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))
    (hokB : Link.StpOK (fun c => Wf (c + offK kk)) bB.tr.counter (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks
      sB.checks)))
    (ha2 : a2 = pre.length + 4)
    (hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)))).length +
      (lt3Stps ptarget2 gens2).length)
    (ha3 : a3 = (pre ++ K2).length + 4)
    (hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL p3 (idxCnt T3.src.checks
      T3.src.checks)))).length + (lt3Stps ptarget3 gens3).length)
    (haB : aB = (pre ++ K2 ++ K3).length + 3)
    (haP : aP = (pre ++ K2 ++ K3).length + 6)
    (ha2F : J.a₂ ≤ pre.length + 4)
    (hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd m0 (T.squeeze (liftH G)).1 rounds (foldDigs
      (liftH G) rounds t1) w2 (Link.sqDs (liftH G) tw J.m2) ++ [(mb, Link.sqDs (liftH G) (t5.absorb (liftH G) label
      (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : J.childX (τ.take J.a₂) = some xθ)
    (hr : b2.rows = s2.rows)
    (hwd : b2.width = s2.width)
    (hwb : b2.weights = firstW s w0 ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars) (ljCol s2.width s2.pads
      hn2) b2 (Vw2A tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows (Adv.runLog G).2 w2Root))
    (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd (liftH G) T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig)))
    (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2X J a₃F labF a2 (τ.take a2), r2))
    (hr3 : r3 = exRd (liftH G) T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (hτC : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (stepsF
      R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1 ((((forestJ R Ks L st hinj hst).toEnc
      (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 -
      1)))
    (hrW : rW (Adv.run G) = w2Root)
    (hr3f : r3f (Adv.run G) = root3)
    (hrBf : rBf (Adv.run G) = rootB)
    (hrMf : rMf (Adv.run G) = pB.maskRoot)
    (hroot3 : root3 = p2.nextRoot)
    (hrootB : rootB = p3.nextRoot)
    (hq2c : ∀ o ∈ p2.cols, ∀ hc : 8 * o.col.words.length ≤ L, ∀ v ∈ (merkleEncV (tags s2.role) L h64).openQs G o.pos
      ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩, v ∈ OC.queries G (Adv.bind V))
    (hq3c : ∀ o ∈ p3.cols, ∀ hc : 8 * o.col.words.length ≤ L, ∀ v ∈ (merkleEncV (tags s3.role) L h64).openQs G o.pos
      ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩, v ∈ OC.queries G (Adv.bind V))
    (hqd : ∀ c ∈ pB.cols, ∀ hc : 8 * c.data.words.length ≤ L, ∀ v ∈ (merkleEncV (tags sB.role) L h64).openQs G c.pos
      ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩, v ∈ OC.queries G (Adv.bind V))
    (hqm : ∀ c ∈ pB.cols, ∀ hc : 8 * c.mask.words.length ≤ L, ∀ v ∈ (merkleEncV (tags .baseMask) L h64).openQs G
      c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩, v ∈ OC.queries G (Adv.bind V)), True

include hU h64 in
/-- **THE COVER AT `.later`, REDUCED TO THE RUN'S FACTS** (`FinJ4.jrun_JH4`'s / `FinJH.jrun_JH`'s `hcLater` at one
block, `ctCover`'s pattern): at the later window `w` (`hwin`, `hsh`, the fixed geometry and labels), wherever the
acceptance `Acc` and the bad event `Bad` hold and another side event `Xo` (of the facts' providers) fails, the run's
facts `LaterFacts` at the forest prover `Ar` give the window's event `evWin` at `w` or the later window's side event
`XwL` (four extraction failures at the `absAny` cut, at most
`4·(collBound T Dig + (2T² + 2T)/|Dig|)` by `LaterSide.xwL_bound`). -/
theorem ljCover (kB : Option Dig) (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W)
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars)
    (hmw2 : s2.maskWords ≤ s2.width)
    (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars)
    (hmw3 : s3.maskWords ≤ s3.width)
    (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    (hp : J.p = gP)
    (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t)
    (ht0 : 0 < J.t)
    (hM0 : hasMsgB 0 = true)
    (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3
      hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv (xLat tags L h64 U
      s2.role s2.codeLog s2.rowVars s2.rows) dVr (xLatU tags L h64 U s2.role s2.codeLog s2.rows) dur (xLat tags L h64
      U s3.role s3.codeLog s3.rowVars s3.rows) dVn (xLatU tags L h64 U s3.role s3.codeLog s3.rows) dun (xPair0 tags L
      h64 U sB.role sB.codeLog) dDn (xPair0 tags L h64 U .baseMask sB.codeLog) dMn P') sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (V : γ → OC (QB L) Dig β)
    (rW r3f rBf rMf : γ → Dig)
    (hL2 : 8 * s2.lanes ≤ L)
    (hL3 : 8 * s3.lanes ≤ L)
    (hLB : 8 * sB.lanes ≤ L)
    (hLm : 8 * (sB.withRole .baseMask).lanes ≤ L)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (Acc Bad Xo : (QB L → Dig) → Prop)
    (hf : ∀ G, Acc G → Bad G → Xo G ∨
      LaterFacts U J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 e2 Wf a2 b2a a3 b3a kk aB aP Adv tags h64 R Ks off st
      hinj hst hW hW64 kB Wd w V rW r3f rBf rMf Ar chs G) :
    ∀ G, Acc G → Bad G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ar chs w G
        ∨ (Xo G ∨ XwL tags L h64 s2 s3 sB Adv rW r3f rBf rMf V G) := by
  intro G hA hB
  rcases hf G hA hB with hXo | hF
  · exact Or.inr (Or.inl hXo)
  obtain ⟨Rl, hP, T, rounds, hkr, eps, t1, heps, x0, point, ptarget, t2, c', hfr, tw, pos, t3, hpos, t5, label, gens,
      hgf, z, sc, tg, ps, t', hbt, w0, hgw, hm, xθ, ts, hts, m0, w2, mb, T2, w2Root, b2, p2, b3, hs2, hx2, hc2, hR2,
      point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2, T3, root3, p3, bB, hs3, hx3', hc3, hR3,
      point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3, rootB, pB, tB, hvB, hcB, offK, pre, ZZ, K2,
      K3, KB, τ, hK2, hK3, hKB, hτR, hpre, hok2, hok3, hokB, ha2, hb2, ha3, hb3, haB, haP, ha2F, hrd, hcx, hr, hwd,
      hwb, hng, r2, hr2, x3, r3, hx3, hr3, hτC, hgd, hrW, hr3f, hrBf, hrMf, hroot3, hrootB, hq2c, hq3c, hqd, hqm, -⟩ := hF
  have h := ljCoverX
    (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog) (s := s) (mw := mw)
    (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB) (hq2 := hq2) (hq3 := hq3)
    (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (Wf := Wf) (a2 := a2) (b2a := b2a) (a3 := a3) (b3a := b3a) (kk := kk)
    (eB := eB) (hqB := hqB) (A := A) (eA := eA) (aB := aB) (aP := aP) (hasMsgB := hasMsgB) (labB := labB)
    (relB := relB) (hmP := hmP) (labP := labP) (Adv := Adv) (tags := tags) (h64 := h64) (G := G) (Rl := Rl)
    (dVr := dVr) (dur := dur) (dVn := dVn) (dun := dun) (dDn := dDn) (dMn := dMn) (R := R) (Ks := Ks) (off := off)
    (st := st) (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) (hgeo2 := hgeo2) (hrows2 := hrows2)
    (hmw2 := hmw2) (h642 := h642) (hgeo3 := hgeo3) (hrows3 := hrows3) (hmw3 := hmw3) (h643 := h643) (hBr := hBr)
    (hp := hp) (heF := heF) (hm2 := hm2) (ht0 := ht0) (T := T) (rounds := rounds) (hkr := hkr) (eps := eps)
    (t1 := t1) (heps := heps) (x0 := x0) (point := point) (ptarget := ptarget) (t2 := t2) (c' := c') (hfr := hfr)
    (tw := tw) (pos := pos) (t3 := t3) (hpos := hpos) (t5 := t5) (label := label) (gens := gens) (hgf := hgf)
    (z := z) (sc := sc) (tg := tg) (ps := ps) (t' := t') (hbt := hbt) (w0 := w0) (hgw := hgw) (hm := hm) (xθ := xθ)
    (ts := ts) (hts := hts) (m0 := m0) (w2 := w2) (mb := mb) (T2 := T2) (w2Root := w2Root) (b2 := b2) (p2 := p2)
    (b3 := b3) (hs2 := hs2) (hx2 := hx2) (hc2 := hc2) (hR2 := hR2) (point2 := point2) (ptarget2 := ptarget2)
    (t22 := t22) (coeff2 := coeff2) (pos2 := pos2) (t32 := t32) (gens2 := gens2) (hf2 := hf2) (hpos2 := hpos2)
    (hg2 := hg2) (T3 := T3) (root3 := root3) (p3 := p3) (bB := bB) (hs3 := hs3) (hx3' := hx3') (hc3 := hc3)
    (hR3 := hR3) (point3 := point3) (ptarget3 := ptarget3) (t23 := t23) (coeff3 := coeff3) (pos3 := pos3)
    (t33 := t33) (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (rootB := rootB) (pB := pB) (tB := tB)
    (hvB := hvB) (hcB := hcB) (offK := offK) (pre := pre) (ZZ := ZZ) (K2 := K2) (K3 := K3) (KB := KB) (τ := τ)
    (hK2 := hK2) (hK3 := hK3) (hKB := hKB) (hτR := hτR) (hpre := hpre) (hok2 := hok2) (hok3 := hok3) (hokB := hokB)
    (ha2 := ha2) (hb2 := hb2) (ha3 := ha3) (hb3 := hb3) (haB := haB) (haP := haP) (ha2F := ha2F) (hrd := hrd)
    (hcx := hcx) (hr := hr) (hwd := hwd) (hwb := hwb) (hng := hng) (hM0 := hM0) (hl0 := hl0) (hmP0 := hmP0)
    (hlP := hlP) (r2 := r2) (hr2 := hr2) (x3 := x3) (r3 := r3) (hx3 := hx3) (hr3 := hr3) (hwin := hwin) (hsh := hsh)
    (a := Ar.run G) (hτC := hτC) (hgd := hgd) (V := V) (rW := rW) (r3f := r3f) (rBf := rBf) (rMf := rMf) (hrW := hrW)
    (hr3f := hr3f) (hrBf := hrBf) (hrMf := hrMf) (hroot3 := hroot3) (hrootB := hrootB) (hL2 := hL2) (hL3 := hL3)
    (hLB := hLB) (hLm := hLm) (hq2c := hq2c) (hq3c := hq3c) (hqd := hqd) (hqm := hqm)
  unfold evWin
  rw [hP]
  exact h.imp id Or.inr

end Cov

/-! ## Fixtures -/

/-- **Witness** (the log step `lj_log` rests on): the log of a sequential composition of two one-query computations
is the first's query followed by the second's. -/
theorem lcw_log :
    (((OC.ask (0 : ℕ) (fun d => OC.ret d) : OC ℕ ℕ ℕ).bind (fun _ => (OC.ask (1 : ℕ) (fun d => OC.ret d) :
      OC ℕ ℕ ℕ))).runLog id).2 = [((0 : ℕ), (0 : ℕ)), (1, 1)] := rfl

/-- **Failure fixture**: that log is not the first computation's log alone (the verifier's suffix `Rl` is present). -/
theorem lcw_fail :
    (((OC.ask (0 : ℕ) (fun d => OC.ret d) : OC ℕ ℕ ℕ).bind (fun _ => (OC.ask (1 : ℕ) (fun d => OC.ret d) :
      OC ℕ ℕ ℕ))).runLog id).2 ≠ [((0 : ℕ), (0 : ℕ))] := by
  rw [lcw_log]
  decide

/-- The component's non-vacuity (gate convention): `lcw_log` and `lcw_fail`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (((OC.ask (0 : ℕ) (fun d => OC.ret d) : OC ℕ ℕ ℕ).bind (fun _ => (OC.ask (1 : ℕ) (fun d => OC.ret d) :
      OC ℕ ℕ ℕ))).runLog id).2 = [((0 : ℕ), (0 : ℕ)), (1, 1)]
  honestAccepts _ := (((OC.ask (0 : ℕ) (fun d => OC.ret d) : OC ℕ ℕ ℕ).bind (fun _ => (OC.ask (1 : ℕ)
      (fun d => OC.ret d) : OC ℕ ℕ ℕ))).runLog id).2 ≠ [((0 : ℕ), (0 : ℕ))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lcw_log, lcw_fail⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterCovW
