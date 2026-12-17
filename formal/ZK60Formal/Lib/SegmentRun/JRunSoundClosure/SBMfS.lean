/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1), `M`, part 3: **`hMr` discharged at S on the accepted run, and the field `hcM` at the final window prover
`OpnOutE2.ApSE2`** (twin of `SWIoE.hcIO_SE` / `hcIO_SE2F` for `M`).

* **`hMr_jc`** (generic): `SBMpP`'s input `hMr` at any block instance, from the event `evMG` (its acceptance at the
  oracle-indexed parameters `jcJpH`), the core facts (`hdec`, `hsq` in `SBMpP.cbM_coverGP`'s form) and the absorption of
  the core's roots in the prover's log (`SWIoP.RtAbs`), by `SBMpR.hMr_of` at `jcPrH`;
* **`hMr_S`**: at an S block instance (`SBDc.hdecS_bi`, `SBHs2.hsqS_bi`, `SBHs2.prS_hPm`, the shapes `SBPar`), on every
  accepted run (`SWRtS.hRt_S`): NO input beyond the run's acceptance;
* **`hcM_SE`**: THE RESTATED FIELD at a window prover whose log EXTENDS the block provers' (`hlog : ∀ k G, ∃ V, Ap log =
  b4SSw k log ++ V`), `hMr` discharged on the accepted run (so the field takes `RunAcc`, as `hcIO_SE`);
* at the final instance (`P := aProj s0 A`): **`hrunM_SE2`**, **`hlogM_SE2`** (`hrun`, `hlog` at `ApSE2`, any block
  instance parameters), **`hcM_SE2F`** (the field at `ApSE2` with both discharged).

Remaining inputs of `hcM_SE2F` (none a conclusion): the window `hw` (J7's `BatWB.hwM_BJ` form), the output guard `hok`
at `M`'s start index `hdrLenS k + 8`, and the side-event containment `hXw : EvXJS ⊆ Xw (.inr (k, .m))`: at the final
side family `SWDry.XwFin` the `.m` member is `False` (`SWSide.xbJ`), the subject of FINDING J7b-m1. No probability
bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s (an absorbed root keeps its cut under extension; failure
control: an unabsorbed one moves).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMpP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBMpR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBMfS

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcJpH jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM (jcPrH)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (colsG cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG JAccWG evMG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMw (mCsG mSkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBMs (EvXJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS prS_hPm hsqS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc (hdecS_bi)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (apSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (hAl_SE2)
open scoped ENNReal

/-! ## 1. `hMr` at any block instance -/

section Gen

variable {L : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  {SrcC FP : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- `jcPrH` keeps `M`'s chain (it changes only the first rung, which `chJ` does not read). -/
theorem chJ_jcPrH {J : JParams SrcC FP} (pr : JMProf J) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (G₀ : QB L → Dig) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (G : QB L → Dig) (o : JOut) :
    chJ (jcPrH pr fH G₀) L key domain hs hL G o = chJ pr L key domain hs hL G o := rfl

/-- `jcPrH` keeps `M`'s start. -/
theorem aM_jcPrH {J : JParams SrcC FP} (pr : JMProf J) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (G₀ : QB L → Dig) : (jcPrH pr fH G₀).aM = pr.aM := rfl

/-- **`hMr` AT ANY BLOCK INSTANCE** (module header). -/
theorem hMr_jc (LC : (HIn → Dig) → LaterCh) (lr : LeafRule) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (k : ℕ)
    (bi : BlkInst K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (pr : JMProf bi.jp)
    (hpr : pr.hdrLen = bi.hdrLen) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hPm : bi.jp.P.maskVerify = maskFieldR lr pr.tag pr.S)
    (hgt : bi.jp.P.geom.slots.length = bi.jp.P.geom.terms.length)
    (hgeomL : ∀ j, j < bi.jp.P.geom.slots.length → 1 ≤ (slotShape bi.jp.P j).2.2
      ∧ 56 + 16 * ((slotShape bi.jp.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms bi.jp.P j ≤ L)
    (G : QB L → Dig)
    (hdec : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      CoreCanon (bi.A.run G).2 ∧ CoreShape bi.jp.P.geom (bi.A.run G).2)
    (hsq : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) →
      Link.sqN (bi.A.run G).1.1 = pr.hdrSq)
    (hRt : RtAbs (absOfC (chainEncB key domain hs L hL)) (bi.A.runLog G).2 (rootsOf (bi.A.run G).2))
    (hev : evMG LC U key domain hs hL k (jcAtH bi fH G) G) :
    ∀ x, absAt ((chJ pr L key domain hs hL G (bi.A.run G)).take pr.aM) (pr.hdrLen + 3 + 3) = some x →
      ∃ e ∈ (bi.A.runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x := by
  intro x hx
  obtain ⟨bga, rs, acc, hw, -⟩ := hev
  have hw' : JAccWG LC key domain (jcJpH bi.jp fH G) k (jcPrH pr fH G).hdrLen G (bi.A.run G) bga rs acc := by
    show JAccWG LC key domain (jcJpH bi.jp fH G) k pr.hdrLen G (bi.A.run G) bga rs acc
    rw [hpr]
    exact hw
  have hB : JBlockAccG LC key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) := by
    rw [← hpr]
    exact hw'.1
  rw [← chJ_jcPrH pr fH G, ← aM_jcPrH pr fH G] at hx
  exact SBMpR.hMr_of LC lr (jcPrH pr fH G) hL20 hL64 key domain hs hL k hPm hgt hgeomL bi.A G bga rs acc hw'
    (hdec hB) (hsq hB) hRt x hx

end Gen

/-! ## 2. `hMr` at an S block instance, on every accepted run -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw]
  [Fintype Cg] [Fintype Cj] [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg]
  [DecidableEq Cj] [DecidableEq Cd] [DecidableEq Cf] {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hMr` AT AN S BLOCK INSTANCE ON EVERY ACCEPTED RUN** (module header). -/
theorem hMr_S (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (k : ℕ) (hk : k < blocks) (bi : BlkInst K Lq BlockSrc FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hlogA : ∀ G, (bi.A.runLog G).2 = ((P.bind (vOCS Lq cfg sJ decOut d0 o0)).runLog G).2)
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hjp : bi.jp.P = (jpS cfg sJ k).P)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP) (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G)
    (hev : evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k (jcAtH bi fH G) G) :
    ∀ x, absAt ((chJ (prMS cfg sJ k hk bi.jp hjp) Lq cfg.key cfg.domain hs hL G (bi.A.run G)).take
        (prMS cfg sJ k hk bi.jp hjp).aM) ((prMS cfg sJ k hk bi.jp hjp).hdrLen + 3 + 3) = some x →
      ∃ e ∈ (bi.A.runLog G).2, absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x := by
  have hgeo : bi.jp.P.geom = (jpS cfg sJ k).P.geom := by rw [hjp]
  have hRt := SWRtS.hRt_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL hL64 h0 k hk bi.A G (hA G) (hlogA G) hacc
  exact hMr_jc U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL k bi fH (prMS cfg sJ k hk bi.jp hjp) hhl.symm
    hL20 hL64 (prS_hPm cfg sJ k hk bi.jp hjp)
    (by rw [hjp]; exact SBPar.jpS_hgt cfg sJ k)
    (fun j hj => by
      rw [hjp] at hj ⊢
      refine ⟨SBPar.jpS_hgeom cfg sJ k j hj, ?_⟩
      rw [SBPar.jpS_P] at hj ⊢
      exact SBPar.jPkR_geomL lrV2 _ _ _ _ _ Lq hL20 k j hj)
    G (hdecS_bi Lq cfg sJ decOut d0 o0 h0 P k bi hA hhl hgeo (laterChainR lrV2) (fun G₀ => jcJpH bi.jp fH G₀) G G)
    (hsqS_bi Lq cfg sJ decOut d0 o0 hL20 hd0 h0 P k bi hA hhl _ rfl (laterChainR lrV2)
      (fun G₀ => jcJpH bi.jp fH G₀) G G) hRt hev

end AtS

/-! ## 3. The field at `b4SSw` at a window prover whose log extends the block provers' -/

section Fld

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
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

/-- **THE FIELD `hcM` AT `b4SSw` AT A PREFIX LOG, `hMr` DISCHARGED** (module header; twin of `SWIoE.hcIO_SE`). -/
theorem hcM_SE (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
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
    (hlog : ∀ (k : Fin blocks) G, ∃ V, (Ap.runLog G).2 = ((b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm
      ioIn ioOut msX h64 hL2 e2 k.1).A.runLog G).2 ++ V)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        (hdrLenS cfg sJ k.1 + 8) (eI k) (fk k (Ap.run G)))
    -- the side-event containment (owner J7c; FINDING J7b-m1 at the final side family)
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (hXw : ∀ (k : Fin blocks) G, EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A G
        → Xw (.inr (k, .m)) G) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL
          (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G := by
  intro k G hacc hev
  obtain ⟨V, hV⟩ := hlog k G
  have hMr := hMr_S Lq cfg sJ decOut d0 o0 P U hL20 hL64 hhf hs hL hd0 h0 k.1 k.2
    (jb4At cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
    (fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 G')
    (fun G' => b4SSw_log Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 G')
    rfl rfl (fHS cfg sJ) G hacc hev
  rcases SBMpP.cbM_coverSP Lq cfg sJ decOut d0 o0 P U hU hbij hL20 hL64 h64 hr hs hL hd0 h0 k.1 k.2
    (jb4At cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
    (fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1 G') rfl rfl
    (fun cu rt ts => hmsX k.1 cu rt ts) (fHS cfg sJ) Rw hRw Ks (hoff k) (hWr k) (hw k) chs G (hrun k G) V hV hMr
    (hok k G) hev with h | h
  · exact Or.inl h
  · exact Or.inr (hXw k G h)

/-! ## 4. At the final window prover `ApSE2` -/

variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **`hrun` at `ApSE2`** for any block instance parameters, with `fk k := fOutT o0 k` (`SWIoE.hrun_SE2`'s proof). -/
theorem hrunM_SE2 (k : ℕ) (G : QB Lq → Dig) :
    (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k).A.run G
      = fOutT o0 k ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G) := by
  rw [b4SSw_run Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G,
    apSE2_run, apSE_run, show (runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).run G
      = (vOCS Lq cfg sJ decOut d0 o0 ((aProj s0 A).run G)).run G from OC.run_bind _ _ _]
  rfl

/-- **The PREFIX premise at `ApSE2`** for any block instance parameters (`SWIoE.hlog_SE2`'s proof). -/
theorem hlogM_SE2 (k : ℕ) (G : QB Lq → Dig) :
    ∃ V, ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).runLog G).2
      = ((b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2
        k).A.runLog G).2 ++ V := by
  obtain ⟨V, hV⟩ := hAl_SE2 Lq R cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A G
  refine ⟨V, ?_⟩
  rw [hV, b4SSw_log Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k G]

/-- **THE FIELD `hcM` AT THE FINAL WINDOW PROVER** (module header): `hcM_SE` at `P := aProj s0 A`, `Ap := ApSE2`,
`fk k := fOutT o0 k`, with `hrun`, `hlog` discharged. -/
theorem hcM_SE2F (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hr : 32 + 8 * (2 * 23 + 4) ≤ Lq)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hmsX : ∀ k cu rt ts, msX k cu rt ts = Link.msOfTab U 23 (colsG (cxS cfg.P₀.stageTag Lq h64) 23 cu.2.1 rt.2.1) ts)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k' →
      k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * 23 + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64
      (Zh k) (sH k) (hdrLenS cfg sJ k.1 + 8) (eI k) st cfg.domain hL
      (mCsG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL
        ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (fOutT o0 k.1 a))))
      (mSkG U hbij (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (cxS cfg.P₀.stageTag Lq h64) cfg.key cfg.domain hs hL)
      (maskEps (K := K) (jpS cfg sJ k.1).P.nFunctionals 23) Wd (fOutT o0 k.1) (.inr (k, .m)))
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq
        (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl)
          (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        (hdrLenS cfg sJ k.1 + 8) (eI k) (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop)
    (hXw : ∀ (k : Fin blocks) G, EvXJS cfg.P₀.stageTag Lq 23 h64 hr cfg.key cfg.domain hs hL
      (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 k.1).A G
        → Xw (.inr (k, .m)) G) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      evMG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL
          (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2) G k.1)
          (fHS cfg sJ) G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd
        (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs (.inr (k, .m)) G
        ∨ Xw (.inr (k, .m)) G :=
  hcM_SE Lq cfg sJ decOut d0 o0 (aProj s0 A) U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 hU hbij hL20 hL64 hr
    hhf hs hL hd0 h0 hmsX Rw hRw Ks st hinj hst hk' off Wf hW hW64 Wd
    (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs o Zh sH eI (fun k => fOutT o0 k.1) hoff hWr hw
    (fun k G => hrunM_SE2 Lq cfg sJ decOut d0 o0 U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 nE kO nT dT dA dP
      s0 A k.1 G)
    (fun k G => hlogM_SE2 Lq cfg sJ decOut d0 o0 U ev xJ hR RD rE QE XE4 Rm ioIn ioOut msX h64 hL2 e2 nE kO nT dT dA dP
      s0 A k.1 G)
    hok Xw hXw

end Fld

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBMfS
