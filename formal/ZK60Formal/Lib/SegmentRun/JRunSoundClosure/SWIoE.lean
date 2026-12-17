/-
Profile J v2 (D109), mismatch M2 at S (the coordinator's 15:29:50Z ruling): **the field `hcIO` restated at a window
prover whose log EXTENDS the block provers'**, and its instance at the final window prover `OpnOutE2.ApSE2`.

`SWIoS.hcIO_SS4` asked `hlog : bSS k log = Ap log`; at `ApSE2` the log is `ApSS`'s followed by the pass extension
(`SWGnE.hAl_SE2`), so that premise has no instance there. Here:

* **`cbIO_coverSE`**: `SWIoS.cbIO_coverS4` through `SWIoP.cbIO_coverG4P` (the prefix premise and the absorption facts
  `hRt`, `hJr`);
* **`hcIO_SE`**: THE RESTATED FIELD. Every premise is `hcIO_SS4`'s except `hlog`, now
  `∀ k G, ∃ V, Ap log = bSS k log ++ V`; `hRt` and `hJr` are discharged on the accepted run (`SWRtS.hRt_S`,
  `SWRtS.hJr_S`), so no new premise is added;
* at the final instance (`P := aProj s0 A`): **`hrun_SE2`** (`hrun` at `ApSE2` with `fk k := fOutT o0 k`),
  **`hlog_SE2`** (the prefix premise at `ApSE2`), **`hcIO_SE2F`** (the field at `ApSE2` with both discharged).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a log extended by a nonempty tail has the old log as a prefix (the new
`hlog`), while the old equality premise fails on it (failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRtS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWGnE
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoE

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)
open ZK60.Exec.Block.Join.W16 (piB)
open ZK60.Exec.Block.Join.R13H (nD)
open ZK60.Exec.Block.Join.W16U1 (c0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBRB (OKRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh evIOG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPo3 (bS bS_hsl bS_hdec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS fHS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS jpS_hlc fOutT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLs (b4SSw b4SSw_run b4SSw_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwinJTTS (jcIxJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (rES QES)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIc (XE4Sk bSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBId (aInS aOutS bInS bOutS posS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIo4 (ioSq4 ioSq4_rbr ioSq4_stab cbIO_coverG4)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoS (ioSqS jpS_drawsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs cbIO_coverG4P)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutE2 (ApSE2 apSE2_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (apSE_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnE (hAl_SE2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)

section IOS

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

/-- **`hcIO` AT S'S BLOCK `k`, ORACLE `G`, at a window prover whose log EXTENDS the block prover's** (twin of
`SWIoS.cbIO_coverS4` through `SWIoP.cbIO_coverG4P`; the prefix premise `hlog` and the absorption facts `hRt`, `hJr`). -/
theorem cbIO_coverSE (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (k : ℕ) (hk : k < blocks) (fH : (HIn → Dig) → BlockSrc → FirstBlock FirstRungP)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    (G : QB Lq → Dig) (Xb : ℕ → K)
    (hXs : xJ (cut4 cfg.key cfg.domain hs hL 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
      (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G) = Xb)
    {ιw : Type} {st : ιw → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    {hk' : Ks cfg.key} {off : Option Dig → UInt64} {o : UInt64} {Wf : UInt64 → ℕ} {hW : ∀ k, 0 < Wf k}
    {hW64 : ∀ k, Wf k ≤ 2 ^ 64} {Zh : JOut → List Link.Stp} {sH eI : ℕ} {W α : Type}
    {Wd : Wins W ιw (ItF Rw Ks Lq) (QB Lq) Dig α} {Ap : OC (QB Lq) Dig α} {f : α → JOut} {w : W}
    {sk : ℕ → List CSk} {εmax : ℝ≥0∞} (hoff : off cfg.key = o)
    (hWr : ∀ k', (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrSq ≤ k' → k' < (prMS cfg sJ k hk (jpS cfg sJ k) rfl).cM
      + (2 * (prMS cfg sJ k hk (jpS cfg sJ k) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o) = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).W (UInt64.ofNat k'))
    (hw : IsBUWinRB Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
      ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI st
      cfg.domain hL 1
      (fun _ => sqAt U (ioSqS Lq cfg sJ U xJ RD hs hL k hk) (Ap.bind (fun a => OC.ret (f a))))
      sk εmax Wd f w)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (hrun : (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G = f (Ap.run G))
    (V : List (QB Lq × Dig)) (hlog : (Ap.runLog G).2 = ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2 ++ V)
    (hRt : RtAbs (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2 (rootsOf ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.run G).2))
    (hJr : ∀ x, jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G = some x →
      ∃ e ∈ ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2, absOfC (chainEncB cfg.key cfg.domain hs Lq hL) e.1 = some x)
    (hok : GoodOJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) Lq (f (Ap.run G)) →
      Link.fullSq (jpS cfg sJ k).P 0 (f (Ap.run G)).2.slots = Link.shapeSq (jpS cfg sJ k).P 0 (jpS cfg sJ k).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k hk (jpS cfg sJ k) rfl) (f (Ap.run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k hk (jpS cfg sJ k) rfl) cfg.key hk' off o Wf hW hW64 Zh sH
        ((prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1) eI
        (f (Ap.run G)))
    (hev : evIOG (laterChainR lrV2) U cfg.key cfg.domain hs hL (piB K) jcIxJ k
      (jcAtH ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH G) Xb G) :
    evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs w G := by
  have hdr := jpS_drawsS cfg sJ k
  have hsl := bS_hsl Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 k
  have hA : ∀ G', ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G).A.run G'
      = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G')).run G') :=
    fun G' => b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G'
  have hks : ∀ j ∈ [21, 22], j < (jpS cfg sJ k).P.geom.slots.length := by
    intro j hj
    have hsl' : (jpS cfg sJ k).P.geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := hsl
    rw [hsl']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> decide
  have hdr1 : ∀ j ∈ [21, 22], 0 < (jpS cfg sJ k).P.draws j := by
    intro j hj
    rw [hdr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> decide
  exact cbIO_coverG4P U (laterChainR lrV2) lrV2 cfg.key cfg.domain hs hL k
    ((bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).atG cfg.key cfg.domain hs hL G) fH
    (prMS cfg sJ k hk (jpS cfg sJ k) rfl) rfl hL20 hL64 (SBIs.hL81S Lq hL20)
    (SBHs2.prS_hPm cfg sJ k hk (jpS cfg sJ k) rfl) (SBPar.jpS_hgt cfg sJ k)
    (SBIs.hgeomLS Lq cfg sJ hL20 k _ rfl) Rw Ks G
    (bS_hdec Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES)
      (XE4Sk Lq cfg sJ xJ) Rm msX h64 hL2 e2 h0 (laterChainR lrV2) fH k G)
    (SBIs.hsqS1 Lq cfg sJ decOut d0 o0 P hL20 hd0 h0 k hk _ hA rfl rfl (laterChainR lrV2) fH G)
    (fun l _ _ => hRw l) 9 (SBIs.hjposS cfg sJ k) (nD c0)
    (shieldU1_draws_21 0 0 _ (jpS_drawsS cfg sJ k)) (shieldU1_draws_22 0 0 _ (jpS_drawsS cfg sJ k))
    (aInS Lq cfg sJ U xJ RD k) (aOutS Lq cfg sJ U xJ RD k)
    (fun cu c4 jr rt => bInS Lq cfg sJ U xJ RD k c4 jr cu rt)
    (fun cu c4 jr rt => bOutS Lq cfg sJ U xJ RD k c4 jr cu rt)
    (piB K) jcIxJ posS
    (fun _ _ => xJ (cut4 cfg.key cfg.domain hs hL 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G)
      (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k).A G))
    (SBId.hAS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k)
    (SBId.hBS Lq cfg sJ U xJ RD hio k _ _)
    (SBId.hvIOS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hs hL h0 hlin k hk fH G)
    Xb hXs hoff hWr hw hks hdr1 chs hrun V hlog hRt hJr hok hev

/-- **THE RESTATED FIELD `hcIO` AT A WINDOW PROVER WHOSE LOG EXTENDS THE BLOCK PROVERS'** (mismatch M2; restates
`SWIoS.hcIO_SS4`): every premise is `hcIO_SS4`'s except `hlog`, now the PREFIX premise `∃ V, Ap log = bSS k log ++ V`
(at `OpnOutE2.ApSE2` it holds, `hlog_SE2`); the absorption facts are discharged on the accepted run (`SWRtS`). -/
theorem hcIO_SE (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (X : (QB Lq → Dig) → ℕ → K)
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P)
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P)
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) blocks
        (aSg P) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) (P.bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) (aSg P) G)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) {α : Type} (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig α) (Ap : OC (QB Lq) Dig α)
    (chs : α → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → ℕ → List CSk) (εmax : Fin blocks → ℝ≥0∞) (fk : Fin blocks → α → JOut)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k'
      → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW
      hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
        + 1) (eI k) st cfg.domain hL 1
      (fun _ => sqAt U (ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2) (Ap.bind (fun a => OC.ret (fk k a))))
      (sk k) (εmax k) Wd (fk k) (.inr (k, .io)))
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
      evIOG (laterChainR lrV2) U cfg.key cfg.domain hs hL (piB K) jcIxJ k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SSw Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD
          (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64
          hL2 e2) G k.1) (fHS cfg sJ) G) (X G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd Ap chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G := by
  intro k G hacc hev
  have hacc' := hacc
  unfold aF at hacc'
  have hcut := SBIe.xJ_cut4S Lq hL20 cfg hhf sJ decOut d0 o0 P
    (fun k => bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k) xJ hs hL
    (P.bind (vOCS Lq cfg sJ decOut d0 o0))
    (fun k G => b4SSw_log Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G)
    (fun _ => rfl)
    (fun k G => b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
      (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G)
    G hacc' k.1 k.2
  have hXs : xJ (cut4 cfg.key cfg.domain hs hL 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A G)
      (jr4 9 (bSS Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 k.1).A G) = X G :=
    hcut.trans (hX G hacc).symm
  obtain ⟨V, hV⟩ := hlog k G
  have hA := b4SSw_run Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hlA := b4SSw_log Lq cfg sJ decOut d0 o0 P U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k.1 G
  have hRt := SWRtS.hRt_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL hL64 h0 k.1 k.2 _ G hA hlA hacc
  have hJr := SWRtS.hJr_S Lq hL20 cfg hhf sJ decOut d0 o0 P hs hL k.1 k.2 _ G hA hlA hacc
  exact Or.inl (cbIO_coverSE Lq cfg sJ decOut d0 o0 P U xJ hR RD Rm msX h64 hL2 e2 hU hbij hL20 hL64 hs hL hd0 h0 hio
    hlin k.1 k.2 (fHS cfg sJ) Rw hRw Ks G (X G) hXs (hoff k) (hWr k) (hw k) chs (hrun k G) V hV hRt hJr (hok k G) hev)

/-! ## 2. At the final window prover `OpnOutE2.ApSE2` -/

section Fin

variable (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)

/-- **`hrun` at `ApSE2`** with `fk k := fOutT o0 k` (the pass extension keeps the collected `JOut`s, `outE_js`). -/
theorem hrun_SE2 (k : ℕ) (G : QB Lq → Dig) :
    (bSS Lq cfg sJ decOut d0 o0 (aProj s0 A) U xJ hR RD Rm msX h64 hL2 e2 k).A.run G
      = fOutT o0 k ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G) := by
  rw [b4SSw_run Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G,
    apSE2_run, apSE_run, show (runP (aProj s0 A) (vOCS Lq cfg sJ decOut d0 o0)).run G
      = (vOCS Lq cfg sJ decOut d0 o0 ((aProj s0 A).run G)).run G from OC.run_bind _ _ _]
  rfl

/-- **The PREFIX premise at `ApSE2`**: its log is block `k`'s prover's followed by the pass extension's (`hAl_SE2`,
`SBLs.b4SSw_log`). -/
theorem hlog_SE2 (k : ℕ) (G : QB Lq → Dig) :
    ∃ V, ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).runLog G).2
      = ((bSS Lq cfg sJ decOut d0 o0 (aProj s0 A) U xJ hR RD Rm msX h64 hL2 e2 k).A.runLog G).2 ++ V := by
  obtain ⟨V, hV⟩ := hAl_SE2 Lq R cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A G
  refine ⟨V, ?_⟩
  rw [hV, b4SSw_log Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut)
    (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64 hL2 e2 k G]

/-- **THE RESTATED FIELD AT THE FINAL INSTANCE**: `hcIO_SE` at `P := aProj s0 A`, the window prover `ApSE2`,
`fk k := fOutT o0 k` (`hrun`, `hlog` discharged by `hrun_SE2`, `hlog_SE2`). The remaining premises are
`hcIO_SS4`'s (the window `hw`: J7's `BatIo.hwIO_BJ` at `ApSE2`; `hok`; the public facts). -/
theorem hcIO_SE2F (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
      + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (hd0 : d0.2.1.length = 111 ∧ d0.2.2.length = 45) (h0 : o0.1.1 = [])
    (hio : 32 ≤ cfg.P₀.ioIn ∧ 32 ≤ cfg.P₀.ioOut) (hlin : ∀ k cu rt, MLin U (msX k cu rt) (Rm k cu rt) 512)
    (X : (QB Lq → Dig) → ℕ → K)
    (hX : ∀ G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks
        (aSg (aProj s0 A)) G →
      X G = jcXW xJ (absOfC (chainEncB cfg.key cfg.domain hs Lq hL)) ((aProj s0 A).bind (vOCS Lq cfg sJ decOut d0 o0))
        (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A)) (aSg (aProj s0 A)) G)
    -- the window system (owner J7)
    (Rw : List UInt8 → Bool) (hRw : ∀ l, Rw l = false) (Ks : Option Dig → Prop) [DecidablePred Ks]
    {ιw : Type} (st : ιw → QB Lq) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hk' : Ks cfg.key) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Wd : Wins JWin5 ιw (ItF Rw Ks Lq) (QB Lq) Dig OutS)
    (chs : OutS → List (ιw × List (ItF Rw Ks Lq)))
    (o : Fin blocks → UInt64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    (sk : Fin blocks → ℕ → List CSk) (εmax : Fin blocks → ℝ≥0∞)
    (hoff : ∀ k, off cfg.key = o k)
    (hWr : ∀ (k : Fin blocks) k', (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrSq ≤ k'
      → k' < (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).cM + (2 * (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).S + 67) →
      Wf (UInt64.ofNat k' + o k) = (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).W (UInt64.ofNat k'))
    (hw : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW
      hW64 (Zh k) (sH k)
      ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
        + 1) (eI k) st cfg.domain hL 1
      (fun _ => sqAt U (ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2) ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).bind (fun a => OC.ret (fOutT o0 k.1 a))))
      (sk k) (εmax k) Wd (fOutT o0 k.1) (.inr (k, .io)))
    (hok : ∀ (k : Fin blocks) G, GoodOJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) Lq (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)) →
      Link.fullSq (jpS cfg sJ k.1).P 0 (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)).2.slots
        = Link.shapeSq (jpS cfg sJ k.1).P 0 (jpS cfg sJ k.1).P.geom.slots →
      (∀ t ∈ opItems 0 (Link.stpsOps (vSJ (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))),
        ¬ ZK60.B6b.TowerExec.rekeyShaped Rw t) →
      OKRB (L := Lq) Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
        ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
          + 1) (eI k) (fOutT o0 k.1 ((ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A).run G)))
    (Xw : JWin5 → (QB Lq → Dig) → Prop) :
    ∀ (k : Fin blocks) G, RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks
        (aSg (aProj s0 A)) G →
      evIOG (laterChainR lrV2) U cfg.key cfg.domain hs hL (piB K) jcIxJ k.1
        (jcAtH (jb4At cfg.key cfg.domain hs hL (b4SSw Lq cfg sJ decOut d0 o0 (aProj s0 A) U jcsEv xJ hR RD
          (fun _ => rES cfg.P₀.ioIn cfg.P₀.ioOut) (fun _ => QES) (XE4Sk Lq cfg sJ xJ) Rm cfg.P₀.ioIn cfg.P₀.ioOut msX h64
          hL2 e2) G k.1) (fHS cfg sJ) G) (X G) G →
      evWin (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64) Wd (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs (.inr (k, .io)) G
        ∨ Xw (.inr (k, .io)) G :=
  hcIO_SE Lq cfg sJ decOut d0 o0 (aProj s0 A) U xJ hR RD Rm msX h64 hL2 e2 hU hbij hL20 hL64 hhf hs hL hd0 h0 hio hlin
    X hX Rw hRw Ks st hinj hst hk' off Wf hW hW64 Wd (ApSE2 Lq cfg sJ decOut d0 o0 nE kO nT dT dA dP s0 A) chs o Zh sH eI sk εmax
    (fun k => fOutT o0 k.1) hoff hWr hw (fun k G => hrun_SE2 Lq cfg sJ decOut d0 o0 U xJ hR RD Rm msX h64 hL2 e2 nE kO nT dT dA dP
      s0 A k.1 G) (fun k G => hlog_SE2 Lq cfg sJ decOut d0 o0 U xJ hR RD Rm msX h64 hL2 e2 nE kO nT dT dA dP s0 A k.1 G)
    hok Xw

end Fin

end IOS

/-! ## Non-vacuity -/

/-- Premises: the tail is nonempty. Honest: the log is a prefix of its extension (the new `hlog`), and the extension is
not equal to it (the old equality premise fails; failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ × List ℕ
  premises f := f.2 ≠ []
  honestAccepts f := f.1 <+: f.1 ++ f.2 ∧ f.1 ++ f.2 ≠ f.1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(([1], [2]) : List ℕ × List ℕ), by dsimp only [nonVacuitySpec]; simp,
    by dsimp only [nonVacuitySpec]; exact ⟨List.prefix_append _ _, by simp⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoE
