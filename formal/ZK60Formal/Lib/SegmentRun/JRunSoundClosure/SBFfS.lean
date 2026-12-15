/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1), `Sc`, `Rel`, `Lk`, part 3: **the fields `hcRel`, `hcLk`, `hcSc` at `b4SSw` at a window prover whose log
EXTENDS the block provers'** (twins of `SBFl.hcRel_SS`, `SBFl.hcLk_SS`, `SBIc.hcSc_SS`; the IO pattern of
`SWIoE.hcIO_SE`).

* **`hcRel_SE`**, **`hcLk_SE`**, **`hcSc_SE`**: every premise is the original's except `hlog`, now
  `∀ k G, ∃ V, Ap log = block k's log ++ V` (at the final window prover `OpnOutE2.ApSE2`: `SBMfS.hlogM_SE2`, and for
  `Sc`'s `bSS` `SWIoE.hlog_SE2`; `hrun` by `SBMfS.hrunM_SE2` / `SWIoE.hrun_SE2`), plus the header bound `hhf`; the
  absorption facts are discharged on the accepted run (`SWRtS.hRt_S`, and `SWRtS.hJr_S` for `Sc`), so each field
  takes `RunAcc`, as the final theorem's fields do. No side event: each concludes the window event (`Or.inl`).

Named inputs, none a conclusion: the originals' (the window data `hw`, `hok`, owner J7). No probability bound; the
constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s (a log absorbing the root keeps its cut under an extension;
failure control: with no absorption the cut moves).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFsP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRtS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFfS

section hcRel_SESec

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run famsLogUpW16U1)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr (DRb DHb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz (drawF drawF_hdr1 drawF_mem drawF_van gd_of_drawF rs_some_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFl
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **THE FIELD AT `b4SSw` AT A PREFIX LOG** (twin of `SBFl.hcRel_SS`: the window run's log extends each block prover's, `hlog : ∀ k G, ∃ V, Ap log = block log ++ V`; the absorption facts discharged on the accepted run by `SWRtS.hRt_S`, so the field takes `RunAcc`). -/
theorem hcRel_SE (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → ℕ → List CSk) (εmax : Fin blocks → ℝ≥0∞) (fk : Fin blocks → α → JOut)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH + 1) (eI k) st cfg.domain hL (4 + 1)
      (fun i => sqAt U ((DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).ks.map
        (defSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).Φ (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) hcard i).dg))
        (Ap.bind (fun a => OC.ret (fk k a))))
      (sk k) (εmax k) Wd (fk k) (.inr (k, .rel)))
    (hrun : ∀ (k : Fin blocks) G, (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).A.run G = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ∃ V, (Ap.runLog G).2 = ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).A.runLog G).2 ++ V)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))), ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH + 1) (eI k) (fk k (Ap.run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      ¬ (¬ evRelG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G
      ∧ ¬ SBHg.hlpSS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 hs hL
        k.1 G) →
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .rel)) G
      ∨ Xw (.inr (k, .rel)) G := by
  intro k G hacc hev
  obtain ⟨V, hV⟩ := hlog k G
  have hA := SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hlA := SBLs.b4SSw_log Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hRt := SWRtS.hRt_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL hL64 h0 k.1 k.2 _ G hA hlA hacc
  exact Or.inl (SBFsP.cbRel_coverSP Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 hU hbij hcard
    hL20 hL64 hs hL hd0 h0 hρA hVA k.1 k.2 (hlin k.1) (fHS cfg sJ) Rw hRw Ks G (hoff k) (hWr k) (hw k) chs (hrun k G) V hV hRt (hok k G) hev)

end hcRel_SESec

section hcLk_SESec

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (ShieldU1Run famsLogUpW16U1)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 laterChainR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcDofAR)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Exec.Block.Join.W16U1.Help (spHU1 HGdU1)
open ZK60.Exec.Block.Join.W16U1.Look (AlkU1 TU1 mlkU1 SgIxU1 PrIxU1 TbIxU1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr (DRb DHb)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFz (drawF drawF_hdr1 drawF_mem drawF_van gd_of_drawF rs_some_of_acc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR (DSF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFl
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι) (rE QE : ℕ → Cm → ℕ)
  (XE4 : (k : ℕ) → List (QB Lq × Dig) → Option (List UInt8) → Cuts3 Lq → RootsO → (cm : Cm) → Fin (rE k cm)
    → Fin (2 ^ rowLog (jpS cfg sJ k).P cm + QE k cm) → K)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **THE FIELD AT `b4SSw` AT A PREFIX LOG** (twin of `SBFl.hcLk_SS`: the window run's log extends each block prover's, `hlog : ∀ k G, ∃ V, Ap log = block log ++ V`; the absorption facts discharged on the accepted run by `SWRtS.hRt_S`, so the field takes `RunAcc`). -/
theorem hcLk_SE (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq)
    (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → List CSk) (εmax : Fin blocks → ℝ≥0∞) (fk : Fin blocks → α → JOut)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posA + 1) (eI k) st cfg.domain hL
      (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (SBFr.AlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) cfg.key cfg.domain hs hL)
          (TU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).Pb (shieldShape (jcLyJ k.1)).nG) (SBFr.mlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1) (jpS_hlc cfg sJ k.1) RD (rE k.1) (QE k.1) (XE4 k.1) cfg.key cfg.domain hs hL)]
        (Ap.bind (fun a => OC.ret (fk k a))))
      (sk k) (εmax k) Wd (fk k) (.inr (k, .lk)))
    (hrun : ∀ (k : Fin blocks) G, (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).A.run G = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ∃ V, (Ap.runLog G).2 = ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k.1).A.runLog G).2 ++ V)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))), ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posA + 1) (eI k) (fk k (Ap.run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      evLkG (laterChainR lrV2) U cfg.key cfg.domain hs hL famsLogUpW16U1 k.1
      (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SSw Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2) G k.1) (fHS cfg sJ) G) G →
      ¬ SBHg.hlpSS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 hs hL k.1
        G →
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .lk)) G
      ∨ Xw (.inr (k, .lk)) G := by
  intro k G hacc hev hnh
  obtain ⟨V, hV⟩ := hlog k G
  have hA := SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hlA := SBLs.b4SSw_log Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hRt := SWRtS.hRt_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL hL64 h0 k.1 k.2 _ G hA hlA hacc
  exact Or.inl (SBFsP.cbLk_coverSP Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 hU hcard hL20
    hL64 hs hL hd0 h0 hρA hVA k.1 k.2 (fHS cfg sJ) Rw hRw Ks G (hoff k) (hWr k) (hw k) chs (hrun k G) V hV hRt
    (hok k G) hev hnh)

end hcLk_SESec

section hcSc_SESec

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
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterChainR jPkR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD jcDof4R jcCsAHR jcHAHR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (xc4J)
open ZK60.Exec.Block.Join.W16U1
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (IsBWinRB OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evScG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Sc (blockSchedXR4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcPbJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (XE4S rES QES)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  (hR : ShieldU1Run R) (RD : JcRD Lq kr μ ι)
  (Rm : ℕ → Cuts3 Lq → RootsO → ℕ → ℕ → K)
  (msX : ℕ → Cuts3 Lq → RootsO → List (ℕ × List Fp2) → K)
  (h64 : 64 ≤ Lq) (hL2 : 32 + 8 * laterV2.w2.lanes ≤ Lq) (e2 : ℕ)

/-- **THE FIELD AT `b4SSw` AT A PREFIX LOG** (twin of `SBIc.hcSc_SS`: the window run's log extends each block prover's, `hlog : ∀ k G, ∃ V, Ap log = block log ++ V`; the absorption facts discharged on the accepted run by `SWRtS.hRt_S` and `SWRtS.hJr_S`, so the field takes `RunAcc`). -/
theorem hcSc_SE (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → List CSk) (εmax : Fin blocks → ℝ≥0∞) (fk : Fin blocks → α → JOut)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k'
      → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64
      (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
        + 1) (eI k) st cfg.domain hL
      (csAt U (blockSchedXR4 (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH) (jpS cfg sJ k.1).P
        (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).F4) (Ap.bind (fun a => OC.ret (fk k a))))
      (sk k) (εmax k) Wd (fk k) (.inr (k, .sc)))
    (hrun : ∀ (k : Fin blocks) G, (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A.run G
      = fk k (Ap.run G))
    (hlog : ∀ (k : Fin blocks) G, ∃ V, (Ap.runLog G).2 = ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A.runLog G).2 ++ V)
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fk k (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fk k (Ap.run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fk k (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
          + 1) (eI k) (fk k (Ap.run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      evScG (laterChainR lrV2) U cfg.key cfg.domain hs hL k.1
        ((jcAt4H (b4SSw Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
          (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1) (fHS cfg sJ) G).atG
          cfg.key cfg.domain hs hL G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .sc)) G
        ∨ Xw (.inr (k, .sc)) G := by
  intro k G hacc hev
  obtain ⟨V, hV⟩ := hlog k G
  have hA := SBLs.b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hlA := SBLs.b4SSw_log Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hRt := SWRtS.hRt_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL hL64 h0 k.1 k.2 _ G hA hlA hacc
  have hJr := SWRtS.hJr_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL k.1 k.2 _ G hA hlA hacc
  exact Or.inl (SBFsP.cbSc_coverSP Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hL20 hL64 hs hL hd0 h0 hio
    hlin k.1 k.2 (fHS cfg sJ) Rw hRw Ks G (hoff k) (hWr k) (hw k) chs (hrun k G) V hV hRt hJr (hok k G) hev)

end hcSc_SESec

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFfS
