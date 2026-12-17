/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, item 3 (ruling (a) on FINDING
J7b-blk1), `Sc`, `Rel`, `Lk`, part 2: **the S-level covers at a prefix log**, twins of `SBFrR.cbRel_coverS`,
`SBFr.cbLk_coverS` and `SBIc.cbSc_coverS` (each original's proof verbatim, with its final step through the prefix
twins `SBRkP.cbRel_coverGP`, `cbLk_coverGP`, `cbSc_cover4GP`).

* **`cbRel_coverSP`**, **`cbLk_coverSP`**, **`cbSc_coverSP`**: the original premise `hlog` (block prover's log = run
  prover's log) is replaced by a tail `V` with `hlog : Ap log = block prover's log ++ V`, and the absorption facts of
  the block prover's own run: `hRt` (the core's three roots; at S `SWRtS.hRt_S`) and, for `Sc`, `hJr` (J's root at
  header position `9`; at S `SWRtS.hJr_S`). The events are stable under the extension (`SBRkP.evLkF_ext`,
  `evScF_ext`, `SWIoP.evDefF_ext`), and the windows' bounds read no log: no bound changes.

Named inputs, none a conclusion: the originals' and the absorption facts. No probability bound; the constant does not
move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SWIoP`'s (a log absorbing the root keeps its cut under an extension;
failure control: with no absorption the cut moves).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFrR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRkP
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBFsP

section cbRel_coverSPSec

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFrR
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (jr4)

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

/-- **cbRel_coverS AT A PREFIX LOG** (twin of `SBFrR.cbRel_coverS` through `SBRkP.cbRel_coverGP`: the window run's log extends the block prover's by `V`; the absorption facts `hRt`). -/
theorem cbRel_coverSP (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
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
    (V : List (QB Lq × Dig))
    (hlog : (Ap.runLog G).2 = ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2
      (rootsOf ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G).2))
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
  exact SBRkP.cbRel_coverGP U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL k ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH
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
    chs hrun V hlog hRt hok hev

end cbRel_coverSPSec

section cbLk_coverSPSec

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evRelG evLkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRc (EvHlpJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo2 (d4R)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdef bS_hNs bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmJ (jcLyJ jcLayJ jcLyJ_mem)
open ZK60.Layout (W16Layout)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFr
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (jr4)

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

/-- **cbLk_coverS AT A PREFIX LOG** (twin of `SBFr.cbLk_coverS` through `SBRkP.cbLk_coverGP`: the window run's log extends the block prover's by `V`; the absorption facts `hRt`). -/
theorem cbLk_coverSP (hU : U ^ 2 = algebraMap GF K 7) (hcard : 78 < Fintype.card K) (hL20 : 2 ^ 20 ≤ Lq)
    (hL64 : Lq < 2 ^ 64) (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hρA : ∀ i s, RD.isA (RD.ρA i s).1 = true)
    (hVA : ∀ cu rt, RD.VA cu rt = RD.VA (cu.1, [], []) (rt.1, none, none))
    (k : ℕ) (hk : k < blocks) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posA + 1) eI st cfg.domain hL
      (sqAt U [lkSqR (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH) (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen
          (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (AlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL) (TU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Pb (shieldShape (jcLyJ k)).nG) (mlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL)]
        (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G)) (V : List (QB Lq × Dig))
    (hlog : (Ap.runLog G).2 = ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.runLog G).2
      (rootsOf ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).A.run G).2))
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))), ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posA + 1) eI (f (Ap.run G)))
    (hev : evLkG (laterChainR lrV2) U cfg.key cfg.domain hs hL famsLogUpW16U1 k
      (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH G) G)
    (hnh : ¬ EvHlpJG U (laterChainR lrV2) cfg.key cfg.domain hs hL k (jcAtH ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH G)
      (SBHg.HGdS4 U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k)) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hdr := (SBHg.b4SSw_hdr Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k)
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k
  have hdef := bS_hdef Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k hk
  have hdec := bS_hdec Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k
  have hls : (jpS cfg sJ k).P.logupSumClaim = DefW16.logupSumW16 (cfgU1 (jcLyJ k).cnA (jcLyJ k).cnM) := by
    rw [SBPar.jpS_P]
    exact SBPo3.jPkR_lscS lrV2 _ _ _ _ _ k _ _
  obtain ⟨-, hS, hnG, -⟩ := FourCut.D4RJ.jcRJ_layer (jcLyJ k) (jcLyJ_mem k)
  have hA : ∀ G', ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).A.run G'
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  exact SBRkP.cbLk_coverGP U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL famsLogUpW16U1 k
    ((bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20 hL64 (SBIs.hL81S Lq hL20)
    (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl) (SBPar.jpS_hgt cfg sJ k) (SBIs.hgeomLS Lq cfg sJ hL20 k _ rfl) Rw Ks
    G (hdec G) (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l) _ (AlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL) (TU1 (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k).Pb (shieldShape (jcLyJ k)).nG) (mlkS U (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) (jpS_hlc cfg sJ k) RD (rE k) (QE k) (XE4 k) cfg.key cfg.domain hs hL)
    (fun bga rs acc hT => SBPo2.hbr_R (laterChainR lrV2) U cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k) hS hnG
      RD hρA hVA (rE k) (QE k) (XE4 k) (fun _ _ => rfl) G bga rs acc hT)
    (fun bga rs acc hT => SBPo2.hhr_R (laterChainR lrV2) U hU cfg.key cfg.domain hs hL k (bS Lq cfg sJ decOut d0 o0 P U ev xJ hR RD rE QE XE4 Rm msX h64 hL2 e2 k) fH (jpS_hlc cfg sJ k) hdr
      hsl _ _ _ _ hdef hls RD hρA hVA (rE k) (QE k) (XE4 k) ev (FourCut.Pfx.xc4J xJ) rfl hdec G bga rs acc hT)
    hoff hWr hw chs hrun V hlog hRt hok hev hnh

end cbLk_coverSPSec

section cbSc_coverSPSec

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (jr4)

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

/-- **cbSc_coverS AT A PREFIX LOG** (twin of `SBIc.cbSc_coverS` through `SBRkP.cbSc_cover4GP`: the window run's log extends the block prover's by `V`; the absorption facts `hRt`, `hJr`). -/
theorem cbSc_coverSP (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (k : ℕ) (hk : k < blocks) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM
      + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI st
      cfg.domain hL
      (csAt U (blockSchedXR4 (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH) (jpS cfg sJ k).P
        (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen 9 (absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).F4) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G))
    (V : List (QB Lq × Dig))
    (hlog : (Ap.runLog G).2 = ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2
      (rootsOf ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G).2))
    (hJr : ∀ x, jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G = some x →
      ∃ e ∈ ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2, absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x)
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evScG (laterChainR lrV2) U cfg.key cfg.domain hs hL k
      ((jcAt4H (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) fH G).atG cfg.key cfg.domain hs hL G) G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hA : ∀ G', (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base.A.run G'
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  have hdef := bS_hdef Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k hk
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k
  have hprog := DefW16.progW16_shieldU1_okP _ hsl
    (by show 0 < (jpS cfg sJ k).P.logCols; rw [jpS_hlc cfg sJ k]; norm_num)
    (by show 0 < (jpS cfg sJ k).P.endpointLogN; rw [SBPar.jpS_P, jPkR_epS]; norm_num)
    (jcLyJ k).cnA (jcLyJ k).cnM cfg.P₀.ioIn cfg.P₀.ioOut
  exact SBRkP.cbSc_cover4GP U (laterChainR lrV2) lrV2 hU cfg.key cfg.domain hs hL k
    (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) fH (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20
    hL64 (SBIs.hL81S Lq hL20) (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl) (SBPar.jpS_hgt cfg sJ k)
    (SBIs.hgeomLS Lq cfg sJ hL20 k (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl)
    (SBIs.hgeomS Lq cfg sJ hL20 k (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl) Rw Ks G
    (bS_hdec Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k G)
    (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l)
    (defineS_polyC _ _ _ hdef)
    (hEvalNS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hio hlin k hk)
    (FourCut.EvJ4.jcHdeg4_polyS U (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) (Rm k)
      (jcDof4R (jpS cfg sJ k).P (jpS_hlc cfg sJ k) RD (rES cfg.P₀.ioIn cfg.P₀.ioOut) QES (XE4Sk Lq cfg sJ xJ k)) _ _
      (fun _ _ _ _ => rfl) (fun j hj => (SBIs.hgeomLS Lq cfg sJ hL20 k
        (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).base rfl j hj).1) hprog)
    (SBIs.hjposS cfg sJ k)
    hoff hWr hw chs hrun V hlog hRt hJr hok hev

end cbSc_coverSPSec

/-! ## Non-vacuity -/

/-- `SWIoP`'s (an absorbed root keeps its cut under extension; failure control: an unabsorbed one moves). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SWIoP.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SWIoP.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBFsP
