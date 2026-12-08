/-
Profile J v2 (D109), the J7 bundle at S, work item 2, the `hdr1` finding resolved by option (a): **`hcRel` at S's
block instances `SBLs.b4SSw`** with the window schedule restricted to the slots that have draws.

* **`DSF`**: `Rel`'s window schedule at S, the union of the four relation layers (`SBFr.DRb`) and the helper layer
  (`SBFr.DHb`), each restricted by `SBFz.drawF` (slot `20`, which has no draw, drops out of layer `0` and of the helper
  layer);
* **`cbRel_coverS`**: `SBRk.cbRel_coverG` at block `k`'s instance at oracle `G` (`(b4SSw … k).atG … G`, the bundle's
  `jb4At`), at the restricted layers `nR := 4`, `nH := 1`, start claims `SBHg.HGdS4` (the bundle's `hlp`): the
  restricted layers' facts come from `SBPo2`'s (`hvR_R`, `hgdR_R`, `hvH_R`, `hgdH_R`) through `SBFz.gd_of_drawF` (a
  zero-draw slot's start claim follows from its zero-check on every accepting outcome, `SBFz.rs_some_of_acc`), and
  `hks`, `hdr1`, `hΦ` hold at `DSF` (`hdr1` by `SBFz.drawF_hdr1`); every instance premise is discharged.

Named inputs (none carries a conclusion; owners): the window system's data (J7): `Rw` with `hRw`, `Ks`, `off`, `Wf`,
`st`, `Wd`, `chs`, and per block `Rel`'s window `hw` (`CBBURB.IsBUWinRB` AT `DSF`), `hoff`, `hWr`, `hok`, the block
projection `f` with `hrun` / `hlog`; this lane's instance choices, satisfiable at S (`SBPo3.ownSatPo`): `hρA`, `hVA`,
`hlin`, `h0`, `hd0`. No probability bound; the constant does not move (the window cap counts the `5` layers).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBFz`'s (the restriction drops a zero-draw slot; failure control: the
unrestricted list keeps it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFr
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFz
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal

/-! ## 1. `hcRel` at S's block `k` -/

section RelS

/-- **`Rel`'s window schedule at S**: the union of the four relation layers and the helper layer, each restricted to
the slots that have draws (`SBFz.drawF`; slot `20` drops out). -/
noncomputable abbrev DSF {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
    {S : ZK60.Block.BlockShape} {SrcC FP : Type} {Lay : W16Layout S CtU1 CwU1 CgU1 CjU1 CdU1 CfU1}
    {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (U : K) (b : BlkInst4 K L SrcC FP S Lay)
    (hdr : b.jp.P.draws = ZK60.Exec.Block.W16R2.shieldDraws) (hlc : b.jp.P.logCols = 14) (RD : JcRD L kr μ ι)
    (rE QE : Cm → ℕ)
    (XE4 : List (QB L × Dig) → Option (List UInt8) → Cuts3 L → RootsO → (cm : Cm) → Fin (rE cm)
      → Fin (2 ^ rowLog b.jp.P cm + QE cm) → K) (hcard : 78 < Fintype.card K) : ℕ → DefSched K L b.jp.P :=
  fun i => if i < 4 then drawF b.jp.P (DRb U b hdr hlc RD rE QE XE4 hcard i)
    else drawF b.jp.P (DHb U b hdr hlc RD rE QE XE4 hcard (i - 4))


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

/-- **`hcRel` AT S'S BLOCK `k`** (`SBRk.cbRel_coverG` at `(b4SSw … k).atG … G`, every per-outcome fact and instance
premise discharged): the `rel` union window's event on the run prover, unless neither `evRelG` nor the helpers' event
(start claims `SBHg.HGdS4`, the bundle's `hlp`) holds. -/
theorem cbRel_coverS (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    (k : ℕ) (hk : k < blocks) (hlin : ∀ cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' →
      k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBUWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI
      st cfg.domain hL (4 + 1)
      (fun i => sqAt U ((DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k)
          (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k)
          (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i).ks.map
        (defSqR (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH) (jpS cfg sJ k).P
          (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k)
            (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2
              k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i).Φ
          (DSF U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k)
            (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2
              k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i).dg))
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G))
    (hlog : ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2
      = (Ap.runLog G).2)
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : ¬ (¬ evRelG (laterChainR lrV2) U cfg.key cfg.domain hs hL k
        (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL
          G) fH G) G
      ∧ ¬ EvHlpJG U (laterChainR lrV2) cfg.key cfg.domain hs hL k
        (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL
          G) fH G)
        (SBHg.HGdS4 U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k)
          (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k)
          (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k)) G)) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hdr := SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2
    e2 k
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k
  have hdef := bS_hdef Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k hk
  have hdec := bS_hdec Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k
  obtain ⟨hcn, hS, -, hLay⟩ := FourCut.D4RJ.jcRJ_layer (jcLyJ k) (jcLyJ_mem k)
  have hA : ∀ G', ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs
      hL G).A.run G' = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  have hsh : ∀ G', JBlockAccG (laterChainR lrV2) cfg.key cfg.domain (jcJpH (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).jp fH G') k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).hdrLen G'
      ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G') → CoreShape (jpS cfg sJ k).P.geom ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G').2 := fun G' h => (hdec G' h).2
  have hrsR : ∀ bga rs acc, SBPo.AccTJ4G (laterChainR lrV2) U cfg.key cfg.domain hs hL k (jcAt4H (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH G) G bga rs acc →
      ∀ i, i < 4 → ∀ j ∈ (DRb U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdr (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i).ks, ∃ r, rs[j]? = some r :=
    fun bga rs acc hT i hi j hj => rs_some_of_acc (laterChainR lrV2) U cfg.key cfg.domain hs hL _ k _ _ _ _ _ G bga rs
      acc hT (hsh G hT.1.1) j (FourCut.SchedH4.jcR4_hks _ hsl _ i hi j hj)
  have hrsH : ∀ bga rs acc, SBPo.AccTJ4G (laterChainR lrV2) U cfg.key cfg.domain hs hL k (jcAt4H (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH G) G bga rs acc →
      ∀ i, i < 1 → ∀ j ∈ (DHb U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdr (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i).ks, ∃ r, rs[j]? = some r :=
    fun bga rs acc hT i hi j hj => rs_some_of_acc (laterChainR lrV2) U cfg.key cfg.domain hs hL _ k _ _ _ _ _ G bga rs
      acc hT (hsh G hT.1.1) j (FourCut.SchedH4.jcH4_hks _ hsl _ i hi j hj)
  have hvR := fun bga rs acc hT => SBPo2.hvR_R (laterChainR lrV2) U hU hbij cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH
    (jpS_hlc cfg sJ k) hdr hsl _ _ _ _ hcn hdef hS hLay hcard RD (rE k) (QE k) (XE4 k) (fun _ _ => rfl) (Rm k)
    (fun _ _ _ _ => rfl) 512 hlin (bS_hNs Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdec G
    bga rs acc hT
  have hvH := fun bga rs acc hT => SBPo2.hvH_R (laterChainR lrV2) U hU hbij cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH
    (jpS_hlc cfg sJ k) hdr hsl _ _ _ _ hcn hdef hS hLay hcard (SBPo3.jPkR_kindS lrV2 _ _ _ _ _ k).1
    (SBPo3.jPkR_kindS lrV2 _ _ _ _ _ k).2.1 (SBPo3.jPkR_kindS lrV2 _ _ _ _ _ k).2.2 RD (rE k) (QE k) (XE4 k)
    (fun _ _ => rfl) (Rm k) (fun _ _ _ _ => rfl) 512 hlin
    (bS_hNs Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdec G bga rs acc hT
  exact SBRk.cbRel_coverG U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL k ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH
    (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20 hL64 (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl)
    (SBPar.jpS_hgt cfg sJ k) (SBIs.hgeomLS Lq cfg sJ hL20 k _ rfl) Rw Ks G (hdec G)
    (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l) 4 (fun i => drawF _ (DRb U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdr (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i))
    (fun bga rs acc hT i hi hp => drawF_van U _ _ _ _ bga rs (hvR bga rs acc hT i hi
      (gd_of_drawF U _ 4 _ _ _ bga rs (hvR bga rs acc hT)
        (fun i' hi' j h hj h0 => FourCut.SchedH4.jcR4_hΦ _ _ i' hi' _ _ j h hj h0) (hrsR bga rs acc hT) i
        (le_of_lt hi) hp)))
    (fun bga rs acc hT hall => SBPo2.hgdR_R (laterChainR lrV2) U cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k)
      hdr hcard hLay RD (rE k) (QE k) (XE4 k) G bga rs acc hT
      (gd_of_drawF U _ 4 _ _ _ bga rs (hvR bga rs acc hT)
        (fun i' hi' j h hj h0 => FourCut.SchedH4.jcR4_hΦ _ _ i' hi' _ _ j h hj h0) (hrsR bga rs acc hT) 4 le_rfl hall))
    _ 1 (fun i => drawF _ (DHb U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) hdr (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) hcard i))
    (fun bga rs acc hT i hi hp => drawF_van U _ _ _ _ bga rs (hvH bga rs acc hT i hi
      (gd_of_drawF U _ 1 _ _ _ bga rs (hvH bga rs acc hT)
        (fun i' hi' j h hj h0 => FourCut.SchedH4.jcH4_hΦ _ _ i' hi' _ _ j h hj h0) (hrsH bga rs acc hT) i
        (le_of_lt hi) hp)))
    (fun bga rs acc hT hall => SBPo2.hgdH_R (laterChainR lrV2) U cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k)
      hdr hcard RD (rE k) (QE k) (XE4 k) G bga rs acc hT
      (gd_of_drawF U _ 1 _ _ _ bga rs (hvH bga rs acc hT)
        (fun i' hi' j h hj h0 => FourCut.SchedH4.jcH4_hΦ _ _ i' hi' _ _ j h hj h0) (hrsH bga rs acc hT) 1 le_rfl hall))
    (SBIs.hL81S Lq hL20) hoff hWr hw
    (fun i hi j hj => by
      by_cases h4 : i < 4
      · simp only [h4, ↓reduceIte] at hj
        exact FourCut.SchedH4.jcR4_hks _ hsl _ i h4 j (drawF_mem _ _ hj)
      · simp only [h4, ↓reduceIte] at hj
        exact FourCut.SchedH4.jcH4_hks _ hsl _ (i - 4) (by omega) j (drawF_mem _ _ hj))
    (fun i _ j hj => by
      by_cases h4 : i < 4
      · simp only [h4, ↓reduceIte] at hj
        exact drawF_hdr1 _ _ j hj
      · simp only [h4, ↓reduceIte] at hj
        exact drawF_hdr1 _ _ j hj)
    (fun i hi cu rt j h hj h0 => by
      by_cases h4 : i < 4
      · simp only [h4, ↓reduceIte] at hj h0 ⊢
        exact FourCut.SchedH4.jcR4_hΦ _ _ i h4 cu rt j h (drawF_mem _ _ hj) h0
      · simp only [h4, ↓reduceIte] at hj h0 ⊢
        exact FourCut.SchedH4.jcH4_hΦ _ _ (i - 4) (by omega) cu rt j h (drawF_mem _ _ hj) h0)
    chs hrun hlog hok hev

end RelS

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBFz.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBFz.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR
