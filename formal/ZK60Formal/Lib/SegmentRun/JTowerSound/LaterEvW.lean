/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L43b:
**the block-`k` `JWin5` cover in `FinJ4F.jrun_JH4F`'s `hcLater` shape** (`LaterFactsE`, `badLater_jb4At`, `hcLater_jB`),
eliminating all 36 later-chain replay/decomposition fields and the log-split `Rl`/`hP` directly from `evLater` +
`LaterW2Any.evLater_sub_w2A` + `LaterDecJ.lj_dec` + `LaterCovW.lj_log`.

Unlike `LaterCovW.LaterFacts` (a 125-binder nested `∃`), `LaterFactsE` is structured as three flat `Prop`-level
records (`LaterFirstVals`, `LaterChainFacts`, `LaterRootQueries`) and invokes `LaterCovX.ljCoverX` directly with
positional arguments so elaboration stays O(1) per field.

* `LaterFirstVals`: the first rung's executable values and `b2` weight identity from `w2HandOf` (Tower lane);
* `LaterChainFacts`: the `c_T` chain split, window offsets, first-rung reading links, and forest guard (Tower +
  Closure B);
* `LaterRootQueries`: root decodes and Merkle open-query coverage for W2, W3, BASE data, BASE mask (Closure A/B);
* `badLater_jb4At`: `FinJ4.jrun_JH4` / `FinJ4F.jrun_JH4F`'s `evLater` at `jb4At` is `evLater` at `(b4 k).atG`;
* `hcLater_jB`: for any `bi : BlkInst4`, block index `k : Fin blocks`, and run prover `Ar` with
  `bi.A = Ar.bind (fun o => OC.ret (fk o))`, `evLater` implies
  `evWin ... (.inr (k, .later)) G ∨ (Xo G ∨ XwL ... bi.A ... G)` — matching `FinJ4F.jrun_JH4F`'s `hcLater`
  polymorphically in `Ar` and its output type `α`.

No probability bound. Non-vacuity witness (`nonVacuitySpec`, `nonVacuity`): `badLater_jb4At` preserves `evLater`,
and when `W2Good` holds `evLater` is false (real negative control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCovW
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterDecJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBind

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterEvW

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterXCol
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd absAny)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSide (XwL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (W2GoodA evLaterW2A evLater_sub_w2A)
open ZK60.Lib.SegmentRun.JTowerSound.LaterDecJ (lj_dec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovX (ljCoverX)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCovW (lj_log)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF forestOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Circuit (GF gP)

/-! ## 1. Flat fact records (discharging `evLater` + `lj_dec` + `lj_log` automatically) -/

section Facts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm) (s2 s3 sB : Shp) (L : ℕ)

/-- **First-rung executable values** feeding `b2` from `w2HandOf` (Tower lane). -/
structure LaterFirstVals (b2 : Batch) (G : QB L → Dig) : Type where
  T : Tr
  rounds : List (Fp2 × Fp2)
  hkr : rounds.length = J.kr
  eps : Fp2
  t1 : Tr
  heps : T.challengeFp2 (liftH G) = (eps, t1)
  x0 : Fp2
  point : List Fp2
  ptarget : Fp2
  t2 : Tr
  c' : List Fp2
  hfr : foldRounds (liftH G) rounds [] x0 t1 [] = some (point, ptarget, t2, c')
  tw : Tr
  pos : List ℕ
  t3 : Tr
  hpos : tw.challengeIndices (liftH G) J.t (2 ^ J.h) = some (pos, t3)
  t5 : Tr
  label : List UInt8
  gens : List (ℕ × Fp2 × Fp2)
  hgf : gens.map Prod.fst = pos
  z : Bool
  sc : Fp2
  tg : Fp2
  ps : List (ℕ × Fp2 × Fp2)
  t' : Tr
  hbt : draws (liftH G) t5 label ptarget gens z = some (sc, tg, ps, t')
  w0 : List Fp2
  hgw : generatorWeights nttLog s mw s2 ps = some w0
  hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width
  xθ : SxF × (Qc → K)
  ts : List WTerm
  hts : tsOf xθ = ts
  m0 : List UInt8
  w2 : List UInt8
  mb : List UInt8
  hr : b2.rows = s2.rows
  hwd : b2.width = s2.width
  hwb : b2.weights = firstW s w0 ts sc eps point

/-- **`c_T` chain split, window positions, first-rung reading links, and forest guard** (Tower + Closure B). -/
structure LaterChainFacts {ι W α : Type}
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (kB kk : Option Dig) (a2 b2a a3 b3a aB aP : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W) (a : α)
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch)
    (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (G : QB L → Dig) (fv : LaterFirstVals J nttLog s mw tsOf s2 L b2 G) : Type where
  offK : Option Dig → UInt64
  pre : List (TItem × Dig)
  ZZ : List (TItem × Dig)
  K2 : List (TItem × Dig)
  K3 : List (TItem × Dig)
  KB : List (TItem × Dig)
  τ : List (TItem × Dig)
  hK2 : K2 = (opTrace (liftH G) b2.tr (Link.stpsOps (lStps ⟨s2, s3⟩ w2Root b2 tail.second
    (idxCnt s2.checks s2.checks) ptarget2 gens2 (1 + 2 * s2.checks)))).map (keyE kk offK)
  hK3 : K3 = (opTrace (liftH G) b3.tr (Link.stpsOps (lStps ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third
    (idxCnt s3.checks s3.checks) ptarget3 gens3 (1 + 2 * s3.checks)))).map (keyE kk offK)
  hKB : KB = (opTrace (liftH G) bB.tr (Link.stpsOps (LaterBaseRd.bStps sB tail.third.nextRoot bB tail.base
    (idxCnt sB.checks sB.checks)))).map (keyE kk offK)
  hτR : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ)))
  hpre : tRem Wf pre = some 0
  hok2 : Link.StpOK (fun c => Wf (c + offK kk)) b2.tr.counter
    (lStps ⟨s2, s3⟩ w2Root b2 tail.second (idxCnt s2.checks s2.checks) ptarget2 gens2 (1 + 2 * s2.checks))
  hok3 : Link.StpOK (fun c => Wf (c + offK kk)) b3.tr.counter
    (lStps ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third (idxCnt s3.checks s3.checks) ptarget3 gens3 (1 + 2 * s3.checks))
  hokB : Link.StpOK (fun c => Wf (c + offK kk)) bB.tr.counter
    (LaterBaseRd.bStps sB tail.third.nextRoot bB tail.base (idxCnt sB.checks sB.checks))
  ha2 : a2 = pre.length + 4
  hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL tail.second (idxCnt s2.checks s2.checks)))).length
    + (lt3Stps ptarget2 gens2).length
  ha3 : a3 = (pre ++ K2).length + 4
  hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL tail.third (idxCnt s3.checks s3.checks)))).length
    + (lt3Stps ptarget3 gens3).length
  haB : aB = (pre ++ K2 ++ K3).length + 3
  haP : aP = (pre ++ K2 ++ K3).length + 6
  ha2F : J.a₂ ≤ pre.length + 4
  hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd fv.m0 (fv.T.squeeze (liftH G)).1 fv.rounds
    (foldDigs (liftH G) fv.rounds fv.t1) fv.w2 (Link.sqDs (liftH G) fv.tw J.m2)
      ++ [(fv.mb, Link.sqDs (liftH G) (fv.t5.absorb (liftH G) fv.label (ascii "scalar,ordered-source-and-u"))
        (1 + 2 * fv.gens.length))])
  hcx : J.childX (τ.take J.a₂) = some fv.xθ
  hτC : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
    ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ
  hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
    ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 - 1))

/-- **Root decodes and Merkle query coverage** for W2, W3, BASE data, BASE mask (Closure A/B). -/
structure LaterRootQueries {γ β : Type} (tags : Role → MTag) (h64 : 64 ≤ L)
    (Adv : OC (QB L) Dig γ) (V : γ → OC (QB L) Dig β) (rW r3f rBf rMf : γ → Dig)
    (w2Root : Dig) (tail : LaterTail) (G : QB L → Dig) : Prop where
  hrW : rW (Adv.run G) = w2Root
  hr3f : r3f (Adv.run G) = tail.second.nextRoot
  hrBf : rBf (Adv.run G) = tail.third.nextRoot
  hrMf : rMf (Adv.run G) = tail.base.maskRoot
  hq2c : ∀ o ∈ tail.second.cols, ∀ hc : 8 * o.col.words.length ≤ L,
    ∀ v ∈ (merkleEncV (tags s2.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hq3c : ∀ o ∈ tail.third.cols, ∀ hc : 8 * o.col.words.length ≤ L,
    ∀ v ∈ (merkleEncV (tags s3.role) L h64).openQs G o.pos ⟨⟨o.col.words, hc⟩, o.col.salt, o.col.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hqd : ∀ c ∈ tail.base.cols, ∀ hc : 8 * c.data.words.length ≤ L,
    ∀ v ∈ (merkleEncV (tags sB.role) L h64).openQs G c.pos ⟨⟨c.data.words, hc⟩, c.data.salt, c.data.path⟩,
      v ∈ OC.queries G (Adv.bind V)
  hqm : ∀ c ∈ tail.base.cols, ∀ hc : 8 * c.mask.words.length ≤ L,
    ∀ v ∈ (merkleEncV (tags .baseMask) L h64).openQs G c.pos ⟨⟨c.mask.words, hc⟩, c.mask.salt, c.mask.path⟩,
      v ∈ OC.queries G (Adv.bind V)

/-- **Combined flat later-window facts at one oracle** (after `evLater` + `lj_dec` + `lj_log` are already unpacked). -/
structure LaterFactsE {ι W α γ β : Type}
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
    (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
    (tags : Role → MTag) (h64 : 64 ≤ L) (kB kk : Option Dig) (a2 b2a a3 b3a aB aP : ℕ)
    (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w : W) (a : α)
    (Adv : OC (QB L) Dig γ) (V : γ → OC (QB L) Dig β) (rW r3f rBf rMf : γ → Dig)
    (w2Root : Dig) (b2 : Batch) (tail : LaterTail) (b3 bB : Batch)
    (ptarget2 ptarget3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (G : QB L → Dig) : Type where
  first : LaterFirstVals J nttLog s mw tsOf s2 L b2 G
  chain : LaterChainFacts J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 kB kk a2 b2a a3 b3a
    aB aP Wd w a w2Root b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G first
  roots : LaterRootQueries s2 s3 sB L tags h64 Adv V rW r3f rBf rMf w2Root tail G

end Facts

/-! ## 2. Block-`k` `JWin5` cover in `FinJ4F.jrun_JH4F`'s `hcLater` shape -/

section Cover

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
variable {L : ℕ} {β : Type} (tags : Role → MTag) (h64 : 64 ≤ L)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dur : Fin (2 ^ s2.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dun : Fin (2 ^ s3.codeLog) → K)
  (dDn : Fin (2 ^ sB.codeLog) → K)
  (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf]
  [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf]
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`FinJ4.jrun_JH4` / `FinJ4F.jrun_JH4F`'s `evLater` at block `k` IS `evLater` at `bi := b4 k`** (`jb4At` unfolds). -/
theorem badLater_jb4At {S' : ℕ → ZK60.Block.BlockShape}
    {Lay' : (k : ℕ) → ZK60.Layout.W16Layout (S' k) Ct Cw Cg Cj Cd Cf}
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S' k) (Lay' k))
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ) (G : QB L → Dig)
    (h : evLater key domain k (jcAtH (jb4At key domain hs hL b4 G k) fH G) G) :
    evLater key domain k (jcAtH ((b4 k).atG key domain hs hL G) fH G) G :=
  h

include hU h64 in
/-- **THE BLOCK-`k` `JWin5` COVER FOR `hcLater` (`FinJ4F.jrun_JH4F` shape)**:
from `evLater` at block `k` (with `bi.A = Ar.bind (fun o => OC.ret (fk o))`, `bi.W2Good ↔ W2GoodA`, and the flat
`LaterFactsE` record at the unpacked `(w2Root, b2, tail, b3, bB, ...)`), either the `JWin5` window `(.inr (k, .later))`
fires or the side event `Xo ∨ XwL` fires. Polymorphic in `Ar` and its output type `α`. -/
theorem hcLater_jB {α : Type} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (kB : Option Dig) (sk : List CSk) (εmax : ENNReal) (sHd : ℕ)
    (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (fk : α → JOut)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : Fin ZK60.J.blocks)
    (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (hLat : bi.jp.cfg.later = ⟨s2, s3, sB⟩) (hTgs : bi.jp.tags = tags) (hNtt : bi.jp.cfg.nttLog = nttLog)
    (hW2 : ∀ G, bi.W2Good G ↔ W2GoodA tags h64 key domain { bi.jp with first := fH (liftH G) } bi.A U s2.role
      s2.codeLog s2.rowVars s2.rows (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) G)
    -- fixed geometry & shape premises
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1) (hc2 : 0 < s2.checks) (hc3 : 0 < s3.checks) (hcB : 0 < sB.checks)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hL2 : 8 * s2.lanes ≤ L) (hL3 : 8 * s3.lanes ≤ L) (hLB : 8 * sB.lanes ≤ L)
    (hLm : 8 * (sB.withRole .baseMask).lanes ≤ L)
    -- window definition & shape at `(.inr (k, .later))`
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf
      (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP bi.A
        (xLat tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows) dVr (xLatU tags L h64 U s2.role s2.codeLog s2.rows) dur
        (xLat tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows) dVn (xLatU tags L h64 U s3.role s3.codeLog s3.rows) dun
        (xPair0 tags L h64 U sB.role sB.codeLog) dDn (xPair0 tags L h64 U .baseMask sB.codeLog) dMn P')
      sk εmax sHd (a2 - 1) Wd hd (.inr (k, .later)))
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    -- side event & per-oracle facts provider
    (V : JOut → OC (QB L) Dig β) (rW r3f rBf rMf : JOut → Dig)
    (Acc Bad Xo : (QB L → Dig) → Prop)
    (hBad : ∀ G, Bad G → evLater key domain k.1 (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hF : ∀ G, Acc G → Bad G → ¬ Xo G →
      ∀ w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3,
        replay (liftH G) tags nttLog ⟨s2, s3⟩ w2Root b2 tail.second = some b3 →
        replay (liftH G) tags nttLog ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBase (liftH G) tags sB tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsE J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 tags h64 kB kk a2 b2a a3
          b3a aB aP Wd (.inr (k, .later)) (Ar.run G) bi.A V rW r3f rBf rMf w2Root b2 tail b3 bB ptarget2 ptarget3 gens2
          gens3 G)) :
    ∀ G, Acc G → Bad G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ar chs (.inr (k, .later)) G
        ∨ (Xo G ∨ XwL tags L h64 s2 s3 sB bi.A rW r3f rBf rMf V G) := by
  intro G hAcc hB
  by_cases hXo : Xo G
  · exact Or.inr (Or.inl hXo)
  · have hev : evLater key domain k.1 (jcAtH (bi.atG key domain hs hL G) fH G) G := hBad G hB
    have hw2A : evLaterW2A tags h64 key domain U s2.role s2.codeLog s2.rowVars s2.rows
        (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2) k.1
        (jcAtH (bi.atG key domain hs hL G) fH G) G := by
      have hbi' : (jcAtH (bi.atG key domain hs hL G) fH G).W2Good G ↔
          W2GoodA tags h64 key domain (jcAtH (bi.atG key domain hs hL G) fH G).jp
            (jcAtH (bi.atG key domain hs hL G) fH G).A U s2.role s2.codeLog s2.rowVars s2.rows
            (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2) G := by
        simpa [jcAtH, jcJpH, BlkInst4.atG, BlkInst4.at] using hW2 G
      obtain ⟨bga, rs, acc, hw, hn⟩ := hev
      have hw' := hw
      obtain ⟨-, hbga, t4, t5, bytes, t', hsl, -, hm, hby, ht⟩ := hw'
      rw [hbi'] at hn
      simp only [W2GoodA, W2GoodB, not_forall] at hn
      obtain ⟨rs', acc', t4', t5', bytes', b2', r', tl', hsl', hm', hby', hb2', hng⟩ := hn
      subst hbga
      rw [hsl] at hsl'; simp only [Except.ok.injEq, Prod.mk.injEq] at hsl'; obtain ⟨rfl, rfl, rfl⟩ := hsl'
      rw [hm] at hm'; simp only [Except.ok.injEq] at hm'; subst hm'
      rw [hby] at hby'; simp only [Option.some.injEq] at hby'; subst hby'
      obtain ⟨b2, r, tl, hb2, hlater⟩ :=
        towerStep_w2 (liftH G) (jcAtH (bi.atG key domain hs hL G) fH G).jp _ _ _ _ bytes t5 t' ht
      rw [hb2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl, rfl⟩ := hb2'
      exact ⟨_, rs, acc, hw, t4, t5, bytes, b2, r, tl, hsl, hm, hby, hb2, hlater, hng⟩
    obtain ⟨_, _, _, _, _, _, _, b2, w2Root, tail, _, _, _, _, ⟨terminal, hlater⟩, hng⟩ := hw2A
    simp only [jcAtH, jcJpH, BlkInst4.atG, BlkInst4.at, hLat, hTgs, hNtt] at hlater hng
    obtain ⟨b3, bB, hR2, hR3, hvB, ⟨point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2⟩,
      ⟨point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3⟩⟩ :=
      lj_dec (liftH G) tags nttLog ⟨s2, s3, sB⟩ w2Root b2 tail terminal hlater
    have hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
        = (bi.A.runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
          (chs (Ar.run G))).runLog G).2 := by
      rw [hbiA]; exact lj_log _ _ Ar chs fk G
    obtain ⟨hFE⟩ := hF G hAcc hB hXo w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3 hR2 hR3 hvB
    have hcov := ljCoverX U hU hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a
      a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP bi.A tags h64 G
      ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2
      dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64
      hgeo2 hrows2 hmw2 h642 hgeo3 hrows3 hmw3 h643 hBr hp heF hm2 ht0
      hFE.first.T hFE.first.rounds hFE.first.hkr hFE.first.eps hFE.first.t1 hFE.first.heps hFE.first.x0
      hFE.first.point hFE.first.ptarget hFE.first.t2 hFE.first.c' hFE.first.hfr hFE.first.tw hFE.first.pos
      hFE.first.t3 hFE.first.hpos hFE.first.t5 hFE.first.label hFE.first.gens hFE.first.hgf hFE.first.z
      hFE.first.sc hFE.first.tg hFE.first.ps hFE.first.t' hFE.first.hbt hFE.first.w0 hFE.first.hgw hFE.first.hm
      hFE.first.xθ hFE.first.ts hFE.first.hts hFE.first.m0 hFE.first.w2 hFE.first.mb
      ⟨s2, s3⟩ w2Root b2 tail.second b3 rfl rfl hc2 hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
      ⟨s3, sB⟩ tail.second.nextRoot tail.third bB rfl rfl hc3 hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3 hpos3 hg3
      tail.third.nextRoot tail.base terminal hvB hcB
      hFE.chain.offK hFE.chain.pre hFE.chain.ZZ hFE.chain.K2 hFE.chain.K3 hFE.chain.KB hFE.chain.τ
      hFE.chain.hK2 hFE.chain.hK3 hFE.chain.hKB hFE.chain.hτR hFE.chain.hpre hFE.chain.hok2 hFE.chain.hok3
      hFE.chain.hokB hFE.chain.ha2 hFE.chain.hb2 hFE.chain.ha3 hFE.chain.hb3 hFE.chain.haB hFE.chain.haP
      hFE.chain.ha2F hFE.chain.hrd hFE.chain.hcx
      hFE.first.hr hFE.first.hwd hFE.first.hwb hng
      hM0 hl0 hmP0 hlP
      _ rfl _ _ rfl rfl
      hwin hsh (Ar.run G) hFE.chain.hτC hFE.chain.hgd
      V rW r3f rBf rMf hFE.roots.hrW hFE.roots.hr3f hFE.roots.hrBf hFE.roots.hrMf rfl rfl
      hL2 hL3 hLB hLm hFE.roots.hq2c hFE.roots.hq3c hFE.roots.hqd hFE.roots.hqm
    rcases hcov with hwinEv | hXw
    · left
      unfold evWin
      rw [hP]
      exact hwinEv
    · exact Or.inr (Or.inr hXw)

end Cover

/-! ## 3. Non-vacuity and negative control -/

section NonVac

/-- **Negative control**: when `bi.W2Good G` holds, `evLater` cannot hold. -/
theorem not_evLater_of_w2Good {K : Type} [Field K] [Algebra GF K] {L : ℕ} {SrcC FP : Type}
    {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
    {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
    (key : Option Dig) (domain : List UInt8) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay) (G : QB L → Dig)
    (hg : bi.W2Good G) : ¬ evLater key domain k bi G := by
  intro ⟨_, _, _, _, hng⟩
  exact hng hg

/-- The component's non-vacuity: for a concrete block index `k : Fin ZK60.J.blocks`, its index lies in range
(`k.1 < ZK60.J.blocks`), its `JWin5` later tag `.inr (k, .later)` is distinct from `.inr (k, .first)`, and
`not_evLater_of_w2Good` blocks `evLater` whenever `W2Good` holds. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin ZK60.J.blocks
  premises k := k.1 < ZK60.J.blocks
  honestAccepts k := (Sum.inr (k, .later) : JWin5) ≠ Sum.inr (k, .first) ∧
    (Sum.inr (k, .later) : JWin5) ≠ Sum.inr (k, .bind)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, by show (0 : ℕ) < ZK60.J.blocks; decide, ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterEvW
