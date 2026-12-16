/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1): **the prefix twin of `SBFm.hcM_SS`**, with the event `EvMJFG` shown STABLE when the window run's log
extends the block prover's.

At the final instance the window run `runP Pr (vOCSE2 ..)` adds the replays' queries after the block prover's log
(`BatPfx.b4SSw_pfx`), so `hcM_SS`'s log EQUALITY `hlog` has no instance. `M`'s event reads the log in one place only:
the extracted columns `SBMj.colsMG`, the log CUT at the first absorb of `M`'s root (header entry `hdrLen + 6` of the
chain's statement `chJ.take aM`), both in its good predicate `GMJG` and in its sub-protocol `maskCSubX` (whose state
reads the statement `xOf (τ.take aM)` only). A cut at a root absorbed in the prefix does not move when the log is
extended (`SWIoP.cutO_ext`), so:

* **`subSt_toCSub_congr`** (a sub-protocol's state reads its statement at its window only), **`dmJG_ext`** (`M`'s data
  at an extended log, when the cut root is absorbed in the prefix), **`evMJFG_ext`** (THE STABILITY: `EvMJFG` moves
  from the block prover to a computation with the same run whose log extends its log; the bound of `M`'s window is the
  same, its error `maskEps` reads no log);
* **`cbM_coverGP`**, **`cbM_coverSP`**, **`hcM_SSP`**: `SBMp.cbM_coverG`, `SBFm.cbM_coverS`, `SBFm.hcM_SS` with `hlog`
  replaced by the PREFIX premise (`∃ V, Ap log = bi.A log ++ V`, from `BatPfx.b4SSw_pfx`) and the absorption fact
  `hMr` (on the event, `M`'s cut root is absorbed in the block prover's log; the block verifier's pass absorbs the
  mask root it reads, `SWRtS.hRt_S`'s `maskRoot`, at the chain entry `rootsAtJ_trace` names).

Named inputs, none a conclusion: `hMr` (a fact of the block prover's own run; at S from `SWRtS.hRt_S` and
`SBMc.run_accJG`), the rest are `hcM_SS`'s. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s (a log absorbing the root keeps its cut under an extension;
failure control: with no absorption the cut moves).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFm
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMpP

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped FirstBlock)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinM (mW_proverLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB bRB_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_run cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix (bWd bWd_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (ColEx colsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evMG)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (EvMJG GMJG DmJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMc (MExtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMv (EvMJFG mCoverG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG mW_winG mW_endG evMJG_good mFactsG mStab0G)

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (colsG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evMG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs (EvXJS mExtL_S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS prS_hPm hsqS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc (hdecS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (pDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMj (colsMG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMp (cbMJFG_mv)
open scoped ENNReal

/-! ## 1. The stability of `M`'s event under log extension -/

section Stab

/-- **A sub-protocol's state reads its statement only at its window**: two readers agreeing on `τ.take a` give the
same state. -/
theorem subSt_toCSub_congr {X M : Type} (W : UInt64 → ℕ) (a : ℕ) (R : Rounds) (ε : ℝ≥0∞)
    (St : X → List (M × List Dg) → Prop) (f g : List (TItem × Dig) → X) (dec : List UInt8 → M)
    (rel : List (TItem × Dig) → Prop) (τ : List (TItem × Dig)) (h : f (τ.take a) = g (τ.take a)) :
    subSt W (toCSub a R ε St f dec rel) τ ↔ subSt W (toCSub a R ε St g dec rel) τ := by
  unfold subSt rdAlive toCSub
  dsimp only
  rw [h]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (cx : ColEx L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **`M`'s data at an extended log**: when the statement's cut root is absorbed in the prefix, it is the prefix's. -/
theorem dmJG_ext (log V : List (QB L × Dig)) (hdr : List (TItem × Dig))
    (h : ∀ x, absAt hdr (pr.hdrLen + 3 + 3) = some x →
      ∃ e ∈ log, absOfC (chainEncB key domain hs L hL) e.1 = some x) :
    DmJG U pr L cx key domain hs hL (log ++ V) hdr = DmJG U pr L cx key domain hs hL log hdr := by
  unfold DmJG colsMG
  rw [SWIoP.cutO_ext _ _ log V h]

/-- **THE STABILITY OF `M`'S EVENT** (module header): `EvMJFG` moves from `A` to `A'` when the runs agree and `A'`'s
log is `A`'s followed by anything, provided `M`'s cut root is absorbed in `A`'s log (twin of `SBMp.cbMJFG_mv`). -/
theorem evMJFG_ext (R : List UInt8 → Bool) (A A' : OC (QB L) Dig JOut) (G : QB L → Dig) (V : List (QB L × Dig))
    (h1 : A.run G = A'.run G) (h2 : (A'.runLog G).2 = (A.runLog G).2 ++ V)
    (hMr : ∀ x, absAt ((chJ pr L key domain hs hL G (A.run G)).take pr.aM) (pr.hdrLen + 3 + 3) = some x →
      ∃ e ∈ (A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x)
    (h : EvMJFG U hbij pr L cx key domain hs hL R A G) : EvMJFG U hbij pr L cx key domain hs hL R A' G := by
  have hD := dmJG_ext U pr L cx key domain hs hL (A.runLog G).2 V _ hMr
  unfold EvMJFG EvMJG GMJG at h ⊢
  rw [← h1, h2, hD]
  obtain ⟨⟨hc, hsub⟩, hsh, hnr⟩ := h
  refine ⟨⟨hc, ?_⟩, hsh, hnr⟩
  unfold maskCSubX at hsub ⊢
  exact (subSt_toCSub_congr _ _ _ _ _ _ _ _ _ _ hD).mpr hsub

end Stab

/-! ## 2. `hcM` at a block at a prefix log -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) {L : ℕ}
variable {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcM` AT A BLOCK AT A PREFIX LOG** (twin of `SBMp.cbM_coverG`; the window run's log EXTENDS the block prover's, and `M`'s cut root is absorbed in the block prover's log). Original: **`hcM` AT A BLOCK at the later chains `LC`, the leaf rule `lr` and the extractor `cx`** (twin of
`CBKindJ.cbM_cover`): `evMG LC` at the oracle-indexed instance gives `M`'s bounded run-rule window event on the run
prover, or the extraction failure `Xm` (`Xw` of `M`'s window). -/
theorem cbM_coverGP (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (LC : (HIn → Dig) → LaterCh) (lr : LeafRule) (cx : ColEx L)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp) (hpr : pr.hdrLen = bi.hdrLen)
    (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (hms : ∀ cu rt ts, bi.msX cu rt ts = Link.msOfTab U pr.S (colsG cx pr.S cu.2.1 rt.2.1) ts)
    (Xm : (QB L → Dig) → Prop) (hext : MExtL lr cx pr.tag pr.S key domain hs hL bi.A Xm)
    (hdec : ∀ G₀ G' : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      CoreCanon (bi.A.run G').2 ∧ CoreShape bi.jp.P.geom (bi.A.run G').2)
    (hsq : ∀ G₀ G' : QB L → Dig, JBlockAccG LC key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
      Link.sqN (bi.A.run G').1.1 = pr.hdrSq)
    (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk : Ks key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {Ap : OC (QB L) Dig α} {f : α → JOut} {w : W} (hoff : off key = o)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (hw : IsBWinRB R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI st domain hL
      (mCsG U hbij pr L cx key domain hs hL (Ap.bind (fun a => OC.ret (f a))))
      (mSkG U hbij pr L cx key domain hs hL) (maskEps (K := K) bi.jp.P.nFunctionals pr.S) Wd f w)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (bi.A.run G)) → R l = false)
    (hrun : bi.A.run G = f (Ap.run G)) (V : List (QB L × Dig)) (hlog : (Ap.runLog G).2 = (bi.A.runLog G).2 ++ V)
    (hMr : ∀ x, absAt ((chJ pr L key domain hs hL G (bi.A.run G)).take pr.aM) (pr.hdrLen + 3 + 3) = some x →
      ∃ e ∈ (bi.A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x)
    (hok : GoodOJ pr L (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ pr (f (Ap.run G)))), ¬ rekeyShaped R t) →
      OKRB (L := L) R Ks pr key hk off o Wf hW hW64 Zh sH (pr.hdrLen + 8) eI (f (Ap.run G)))
    (hev : evMG LC U key domain hs hL k (jcAtH bi fH G) G) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64) Wd Ap chs w G ∨ Xm G := by
  have hev' : ∃ bga rs acc, JAccWG LC key domain (jcJpH bi.jp fH G) k (jcPrH pr fH G).hdrLen G (bi.A.run G) bga rs acc
      ∧ ¬ MTrue U (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (acc.fs ++ acc.hostFs) := by
    obtain ⟨bga, rs, acc, hw', hnm⟩ := hev
    refine ⟨bga, rs, acc, ?_, hnm⟩
    show JAccWG LC key domain (jcJpH bi.jp fH G) k pr.hdrLen G (bi.A.run G) bga rs acc
    rw [hpr]
    exact hw'
  rcases mCoverG U hbij (jcPrH pr fH G) L cx key domain hs hL hU LC lr hL20 hL64 k hPm hgt hgeomL bi.msX hms bi.A Xm
    hext (fun G' h => hdec G G' (by rw [← hpr]; exact h)) (fun G' h => hsq G G' (by rw [← hpr]; exact h)) R G hlab
    hev' with h | h
  · left
    have h' : EvMJFG U hbij pr L cx key domain hs hL R bi.A G := h
    exact SBMp.cbM_evG U hbij pr L cx key domain hs hL R Ks hL64 hoff hWr hw chs G hok
      (evMJFG_ext U hbij pr L cx key domain hs hL R bi.A _ G V (hrun.trans (cbRet_run Ap f G).symm)
        ((cbRet_log Ap f G).trans hlog) hMr h')
  · exact Or.inr h


end Cov

/-! ## 3. `hcM` at an S block instance at a prefix log -/

section CovS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hcM` AT AN S BLOCK INSTANCE AT A PREFIX LOG** (twin of `SBFm.cbM_coverS`). Original: **`hcM` AT AN S BLOCK INSTANCE** (`SBMp.cbM_coverG` with every instance premise discharged at S's actual objects):
`evMG (laterChainR lrV2)` at the oracle-indexed instance gives `M`'s window event on the run prover, or the salted
extraction failure `SBMs.EvXJS` of the block's prover. -/
theorem cbM_coverSP (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (h64 : 64 ≤ Lq) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (k : ℕ) (hk : k < blocks) (bi : BlkInst K Lq BlockSrc FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hjp : bi.jp.P = (jpS cfg sJ k).P)
    (hms : ∀ cu rt ts, bi.msX cu rt ts
      = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ι (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk bi.jp hjp).hdrSq ≤ k' →
      k' < (prMS cfg sJ k hk bi.jp hjp).cM + (2 * (prMS cfg sJ k hk bi.jp hjp).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk bi.jp hjp).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk bi.jp hjp) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 8) eI st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k hk bi.jp hjp) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        (Ap.bind (fun a => OC.ret (f a))))
      (mSkG U hbij (prMS cfg sJ k hk bi.jp hjp) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) bi.jp.P.nFunctionals (prMS cfg sJ k hk bi.jp hjp).S) Wd f w)
    (chs : α → List (ι × List (ItF Rw Ks Lq))) (G : QB Lq → Dig)
    (hrun : bi.A.run G = f (Ap.run G)) (V : List (QB Lq × Dig)) (hlog : (Ap.runLog G).2 = (bi.A.runLog G).2 ++ V)
    (hMr : ∀ x, absAt ((chJ (prMS cfg sJ k hk bi.jp hjp) Lq cfg.key cfg.domain hs hL G (bi.A.run G)).take
        (prMS cfg sJ k hk bi.jp hjp).aM) ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 3 + 3) = some x →
      ∃ e ∈ (bi.A.runLog G).2, absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x)
    (hok : GoodOJ (prMS cfg sJ k hk bi.jp hjp) Lq (f (Ap.run G)) →
      Link.fullSq bi.jp.P 0 (f (Ap.run G)).2.slots = Link.shapeSq bi.jp.P 0 bi.jp.P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk bi.jp hjp) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk bi.jp hjp) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 8) eI (f (Ap.run G)))
    (hev : evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k (jcAtH bi fH G) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G
      ∨ EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A G := by
  have hgeo : bi.jp.P.geom = (jpS cfg sJ k).P.geom := by rw [hjp]
  refine cbM_coverGP U hU hbij (laterChainR lrV2) lrV2 (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL k bi fH
    (prMS cfg sJ k hk bi.jp hjp) hhl.symm hL20 hL64 (prS_hPm cfg sJ k hk bi.jp hjp)
    (by rw [hjp]; exact SBPar.jpS_hgt cfg sJ k)
    (fun j hj => by
      rw [hjp] at hj ⊢
      refine ⟨SBPar.jpS_hgeom cfg sJ k j hj, ?_⟩
      rw [SBPar.jpS_P] at hj ⊢
      exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 k j hj)
    hms (EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A)
    (mExtL_S cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL bi.A)
    (hdecS_bi Lq cfg sJ decOut d0 o0 h0 P k bi hA hhl hgeo (laterChainR lrV2) _)
    (hsqS_bi Lq cfg sJ decOut d0 o0 hL20 hd0 h0 P k bi hA hhl _ rfl (laterChainR lrV2) _)
    Rw Ks hoff hWr hw chs G (fun l _ _ => hRw l) hrun V hlog hMr hok hev


end CovS

/-! ## 4. The field at `b4SSw` at a prefix log -/

section Fld

/-- **THE FIELD `hcM` AT `b4SSw` AT A PREFIX LOG** (twin of `SBFm.hcM_SS`: the window run's log extends each block prover's, and `M`'s cut root is absorbed in the block prover's log on the event). Original: **THE FIELD `hcM` AT `b4SSw`** (`SBVdS.J7RestS.hcM` without its three unused run guards, at any run prover
computation `Ap`; the bundle's is `AsmInst.runP P (vOCS …)`): at every block `k` and oracle `G`, `evMG (laterChainR
lrV2)` at the oracle-indexed instance gives `M`'s window event or `Xw (.inr (k, .m))`. -/
theorem hcM_SSP {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
    (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
    (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
      → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
    (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K) (ioIn ioOut : ℕ)
    (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
    (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)
    (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hmsX : ∀ k cu rt ts, msX k cu rt ts = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (fk : Fin blocks → α → JOut) (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k' →
      k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * 23 + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64
      (Zh k) (sH k) (hdrLenS cfg sJ k.1 + 8) (eI k) st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        (Ap.bind (fun a => OC.ret (fk k a))))
      (mSkG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) (jpS cfg sJ k.1).P.nFunctionals 23) Wd (fk k) (.inr (k, .m)))
    (hrun : ∀ (k : Fin blocks) G, (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1).A.run G = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ∃ V, (Ap.runLog G).2 = ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
      k.1).A.runLog G).2 ++ V)
    (hMr : ∀ (k : Fin blocks) G, evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
      (jcAtH (jb4At cfg.key cfg.domain hs hL
        (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
      ∀ x, absAt ((chJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq cfg.key cfg.domain hs hL G
          ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A.run G)).take
          (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).aM) ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + 3 + 3)
          = some x →
        ∃ e ∈ ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A.runLog G).2,
          absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        (hdrLenS cfg sJ k.1 + 8) (eI k) (fk k (Ap.run G)))
    -- the side-event containment (owner J7c)
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (hXw : ∀ (k : Fin blocks) G, EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A G
        → Xw (.inr (k, .m)) G) :
    ∀ (k : Fin blocks) G, evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
      (jcAtH (jb4At cfg.key cfg.domain hs hL
        (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .m)) G
      ∨ Xw (.inr (k, .m)) G := by
  intro k G hev
  obtain ⟨V, hV⟩ := hlog k G
  rcases cbM_coverSP Lq cfg sJ decOut d0 o0 P U hU hbij hL20 hL64 h64 hr hs hL hd0 h0 k.1 k.2
    (jb4At cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
    (fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 G') rfl rfl
    (fun cu rt ts => hmsX k.1 cu rt ts) (fHS cfg sJ) Rw hRw Ks (hoff k) (hWr k) (hw k) chs G (hrun k G) V hV (hMr k G hev)
    (hok k G) hev with h | h
  · exact Or.inl h
  · exact Or.inr (hXw k G h)


end Fld

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMpP
