/-
Profile J v2 (D109), lane J7b, option (a) of FINDING J7b-cen1 (the coordinator's ruling of about 12:21Z): **the
block-`k` later cover with the window rooted at its own domain**.

`SBLw.hcLater_jBS` roots the later window `hwin` at the bundle's run domain (shared with `bi.atG` and `W2GoodAS`),
but a block tower's transcript starts at `Tr.newTagged (ascii firstOpeningProfile) kO` (`B6bFirstExec.firstT0`), the
window system's `ForestJT.stT .tower` root; the window chain cannot carry the tower's states from the run root.

* **`hcLater_jBSW`**: `hcLater_jBS` with a SEPARATE window domain `dW` and fit `hLW : (startMsg dW).length ≤ L`,
  used only in `IsLWinK2` (the run's `domain`, `hs`, `hL` stay on `bi.atG`, `W2GoodAS` and `evLaterG`). At S:
  `dW := ascii firstOpeningProfile` (`ForestJT.towerDom`), `kB := some kO`;
* **`rootW_tower`**: the window root equation `IsLWinK2.root_eq` is met at the window system's tower root
  (`ForestJT.stT_tower`), and **`rootW_run_ne`**: never at the run root of S's domain (`jRunDomainBytes`).

No premise carries a conclusion; the proof is `hcLater_jBS`'s (the domain enters `ljCoverXS` only through `hwin`).
No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tower root meets the window root equation at `dW = towerDom`;
failure control: the run root at S's domain does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLw
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ForestJT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwW

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh towerVerifyG towerStepG JAccWG evLaterG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR verifyBaseR laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (xLatS xLatUS xPair0S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS XwLS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatSJ (lj_decR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatXSJ (ljCoverXS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (LaterFactsES)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS evLaterG_unpack)

/-! ## 1. The block-`k` later cover with the window at its own domain -/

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
variable (hL2 : 32 + 8 * s2.lanes ≤ L) (hL3 : 32 + 8 * s3.lanes ≤ L) (hLB : 32 + 8 * sB.lanes ≤ L)
  (hLm : 32 + 8 * (sB.withRole .baseMask).lanes ≤ L)

include hU h64 in
/-- **THE BLOCK-`k` LATER COVER AT S** (twin of `LaterEvW.hcLater_jB` at `laterChainR lrV2`, the salted W2 goodness,
`CenLatJSJ.LaterFactsES` and `CenLatXSJ.ljCoverXS`): from `evLaterG (laterChainR lrV2)` at block `k` (with
`bi.A = Ar.bind (fun o => OC.ret (fk o))`, `bi.W2Good ↔ W2GoodAS`, and the salted facts at the unpacked hand-off), either
the window `(.inr (k, .later))` fires or `Xo ∨ XwLS`. -/
theorem hcLater_jBSW {α : Type} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (dW : List UInt8) (hLW : (startMsg dW).length ≤ L) (kB : Option Dig) (sk : List CSk) (εmax : ENNReal) (sHd : ℕ)
    (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α) (hd : α → List (ItF R Ks L))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (fk : α → JOut)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : Fin ZK60.J.blocks)
    (hbiA : bi.A = Ar.bind (fun o => OC.ret (fk o)))
    (hLat : bi.jp.cfg.later = ⟨s2, s3, sB⟩) (hTgs : bi.jp.tags = tags) (hNtt : bi.jp.cfg.nttLog = nttLog)
    (hW2 : ∀ G, bi.W2Good G ↔ W2GoodAS tags h64 key domain { bi.jp with first := fH (liftH G) } bi.A U s2.role
      s2.codeLog s2.rowVars s2.rows s2.lanes hL2 (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) G)
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1) (hc2 : 0 < s2.checks) (hc3 : 0 < s3.checks) (hcB : 0 < sB.checks)
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets")
    (hmP0 : hmP 0 = true) (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hwin : IsLWinK2 R Ks st kB dW hLW off Wf
      (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a
        kk eB hqB A eA aB aP hasMsgB labB relB hmP labP bi.A
        (xLatS tags L h64 U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2) dVr
        (xLatUS tags L h64 U s2.role s2.codeLog s2.rows s2.lanes hL2) dur
        (xLatS tags L h64 U s3.role s3.codeLog s3.rowVars s3.rows s3.lanes hL3) dVn
        (xLatUS tags L h64 U s3.role s3.codeLog s3.rows s3.lanes hL3) dun
        (xPair0S tags L h64 U sB.role sB.codeLog sB.lanes hLB) dDn
        (xPair0S tags L h64 U .baseMask sB.codeLog (sB.withRole .baseMask).lanes hLm) dMn P')
      sk εmax sHd (a2 - 1) Wd hd (.inr (k, .later)))
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1))
    (V : JOut → OC (QB L) Dig β) (rW r3f rBf rMf : JOut → Dig)
    (Acc Bad Xo : (QB L → Dig) → Prop)
    (hBad : ∀ G, Bad G → evLaterG (laterChainR lrV2) key domain k.1 (jcAtH (bi.atG key domain hs hL G) fH G) G)
    (hF : ∀ G, Acc G → Bad G → ¬ Xo G →
      ∀ w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3,
        replayR lrV2 (liftH G) tags nttLog ⟨s2, s3⟩ w2Root b2 tail.second = some b3 →
        replayR lrV2 (liftH G) tags nttLog ⟨s3, sB⟩ tail.second.nextRoot b3 tail.third = some bB →
        verifyBaseR lrV2 (liftH G) tags sB tail.third.nextRoot bB tail.base = some terminal →
        Nonempty (LaterFactsES J a₃F labF nttLog s mw tsOf s2 s3 sB L R Ks off st hinj hst Wf hW hW64 tags h64 hL2 hL3
          hLB hLm kB kk a2 b2a a3 b3a aB aP Wd (.inr (k, .later)) (Ar.run G) bi.A V rW r3f rBf rMf w2Root b2 tail b3
          bB ptarget2 ptarget3 gens2 gens3 G)) :
    ∀ G, Acc G → Bad G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ar chs (.inr (k, .later)) G
        ∨ (Xo G ∨ XwLS tags L h64 s2 s3 sB hL2 hL3 hLB hLm bi.A rW r3f rBf rMf V G) := by
  intro G hAcc hB
  by_cases hXo : Xo G
  · exact Or.inr (Or.inl hXo)
  · have hev := hBad G hB
    have hbi' : (jcAtH (bi.atG key domain hs hL G) fH G).W2Good G ↔
        W2GoodAS tags h64 key domain (jcAtH (bi.atG key domain hs hL G) fH G).jp
          (jcAtH (bi.atG key domain hs hL G) fH G).A U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2
          (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2) G := by
      simpa [jcAtH, jcJpH, BlkInst4.atG, BlkInst4.at] using hW2 G
    obtain ⟨b2, w2Root, tail, ⟨terminal, hlater⟩, hng⟩ :=
      evLaterG_unpack tags h64 key domain U s2.role s2.codeLog s2.rowVars s2.rows s2.lanes hL2
        (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars) (ljCol s2.width s2.pads hn2) k.1
        (jcAtH (bi.atG key domain hs hL G) fH G) G hbi' hev
    simp only [jcAtH, jcJpH, BlkInst4.atG, BlkInst4.at, hLat, hTgs, hNtt] at hlater hng
    obtain ⟨b3, bB, hR2, hR3, hvB, ⟨point2, ptarget2, t22, coeff2, pos2, t32, gens2, hf2, hpos2, hg2⟩,
      ⟨point3, ptarget3, t23, coeff3, pos3, t33, gens3, hf3, hpos3, hg3⟩⟩ :=
      lj_decR lrV2 (liftH G) tags nttLog ⟨s2, s3, sB⟩ w2Root b2 tail terminal hlater
    have hP : ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Ar chs).runLog G).2
        = (bi.A.runLog G).2 ++ ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
          (chs (Ar.run G))).runLog G).2 := by
      rw [hbiA]; exact lj_log _ _ Ar chs fk G
    obtain ⟨hFE⟩ := hF G hAcc hB hXo w2Root b2 tail b3 bB terminal ptarget2 ptarget3 gens2 gens3 hR2 hR3 hvB
    have hcov := ljCoverXS U hU hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a
      a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP bi.A tags h64 G
      ((forestOC (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) (chs (Ar.run G))).runLog G).2
      dVr dur dVn dun dDn dMn R Ks off st hinj hst hW hW64 hL2 hL3 hLB hLm
      hgeo2 hrows2 hmw2 h642 hgeo3 hrows3 hmw3 h643 hBr hp heF hm2 ht0
      hFE.first.T hFE.first.rounds hFE.first.hkr hFE.first.eps hFE.first.t1 hFE.first.heps hFE.first.x0
      hFE.first.point hFE.first.ptarget hFE.first.t2 hFE.first.c' hFE.first.hfr hFE.first.tw hFE.first.pos
      hFE.first.t3 hFE.first.hpos hFE.first.t5 hFE.first.label hFE.first.gens hFE.first.hgf hFE.first.z
      hFE.first.sc hFE.first.tg hFE.first.ps hFE.first.t' hFE.first.hbt hFE.first.w0 hFE.first.hgw hFE.first.hm
      hFE.first.xθ hFE.first.ts hFE.first.hts hFE.first.m0 hFE.first.w2 hFE.first.mb
      ⟨s2, s3⟩ w2Root b2 tail.second b3 rfl rfl hc2 hR2 point2 ptarget2 t22 coeff2 pos2 t32 gens2 hf2 hpos2 hg2
      ⟨s3, sB⟩ tail.second.nextRoot tail.third bB rfl rfl hc3 hR3 point3 ptarget3 t23 coeff3 pos3 t33 gens3 hf3
      hpos3 hg3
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
      hFE.roots.hq2c hFE.roots.hq3c hFE.roots.hqd hFE.roots.hqm
    rcases hcov with hwinEv | hXw
    · left
      unfold evWin
      rw [hP]
      exact hwinEv
    · exact Or.inr (Or.inr hXw)

end Cover

/-! ## 2. The window root at S's tower root; non-vacuity -/

section Root

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT stT_tower towerDom towerDom_len)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (startLenDomS)

/-- **The window root equation at the tower root**: `stT .tower = (some kO, startMsg towerDom)`, the root `IsLWinK2`
asks for at `kB := some kO`, `dW := towerDom`. -/
theorem rootW_tower {L : ℕ} (key : Option Dig) (domain : List UInt8) (hL : (startMsg domain).length ≤ L) (kO : Dig)
    (h64 : 64 ≤ L) (hLW : (startMsg towerDom).length ≤ L) :
    stT key domain hL kO h64 .tower = (some kO, ⟨startMsg towerDom, hLW⟩) :=
  stT_tower key domain hL kO h64 hLW

/-- **The run root of S's domain is not the window root**: the start messages differ in length (`86` against `55`). -/
theorem rootW_run_ne {L : ℕ} (key : Option Dig) (hL : (startMsg jRunDomainBytes).length ≤ L) (kO : Dig)
    (h64 : 64 ≤ L) (hLW : (startMsg towerDom).length ≤ L) :
    stT key jRunDomainBytes hL kO h64 .run ≠ (some kO, ⟨startMsg towerDom, hLW⟩) := by
  intro h
  have h2 := congrArg (fun q : QB L => q.2.1.length) h
  simp only [ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT.stT_run] at h2
  rw [startLenDomS, towerDom_len] at h2
  exact absurd h2 (by decide)

end Root

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (stT towerDom towerDom_len)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (startLenDomS)

/-- At `L = 2^20`: the tower root meets the window root equation; failure control: the run root of S's domain does
not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := True
  honestAccepts kO :=
    stT (L := 2 ^ 20) none jRunDomainBytes (by rw [startLenDomS]; norm_num) kO (by norm_num) .tower
        = (some kO, ⟨startMsg towerDom, by rw [towerDom_len]; norm_num⟩)
      ∧ stT (L := 2 ^ 20) none jRunDomainBytes (by rw [startLenDomS]; norm_num) kO (by norm_num) .run
        ≠ (some kO, ⟨startMsg towerDom, by rw [towerDom_len]; norm_num⟩)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, trivial, rootW_tower _ _ _ _ _ _, rootW_run_ne _ _ _ _ _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLwW
