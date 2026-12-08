/-
Profile J v2 (D109), the S bundle's IN-C covers and IN-C side event AT A GENERIC WINDOW PROVER (ruling J7-rep1 (a):
the final instance's pass is the second prefix extension `RDSe2.vOCSE2`; the coordinator's ruling: restate the
`SWPassE.ApSE` pieces ONCE at a window prover whose log extends `ApSS`'s, then instantiate at `ApSE` and at the
`vOCSE2` prover `OpnOutE2.ApSE2`).

The window prover is a parameter `Ap : OC (QB Lq) Dig OutS` with two facts, each met at both final provers:
* `hAl`: at every oracle `Ap`'s log is `ApSS`'s followed by something (`SWPassE.apSE_log`, `OpnOutE2.apSE2_log`);
* `hAr` (run transfers only): at every oracle `Ap`'s output is `ApSE`'s (`rfl`; `OpnOutE2.apSE2_run`).

* **`hX_XfG`**, **`win_log_G`**, **`closeIn_winG`**, **`zeroIn_winG`**, **`jOpsS_winG`**, **`tokA_winG`**,
  **`wLog_ApG`**: `SWInSE`'s transfers at `Ap` from `hAl` (J's matrix is read at the log cut at the decoded root, which
  `ApSS`'s log absorbs, `SWInSE.jcXW_ext` / `SWInSE.vOCS_rootMem`);
* **`lkInG`**, **`XinSdG`**, **`hcInSd_G`**: `SWInSE.lkInSE`, `XinSdSE`, `hcInSd_SE` at `Ap` (same proof, same named
  inputs);
* **`bindRet_run_of`**, **`hopsA_G`**: the IN-C reader's `hopsA` at `Ap` from `SWOpsI.hopsA_SE` through `hAr`;
* **`inTrueStepG`**, **`xinSdG_mem`**, **`xinSdG_bound`**: item 3's IN-C half, `Pr[XinSdG … Ap …] ≤ OpnInBS.epsInS …
  qa` at S's numbers (`rH = (icsDS hL20 cfg sJ0).pH.rows`, `S = (pDS cfg).S`), from the reduction lane's
  `OpnInW.jcsOpenBndInW` at the window prover `Ap.bind (ret ∘ f)` (its `hlogE` from `hAl`); constant unchanged.

Named inputs, none a conclusion: `hAl` / `hAr` (facts about the prover, discharged at both final provers in `SWGnE`);
otherwise those of the `ApSE` statements. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the run transfer on a concrete
prover pair; failure control: two provers with different outputs disagree after the projection.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInSE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTruS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpsI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStSDWin EvStLkJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW cbW_runLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS sshΦICG stgFstICG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam (jcsi_ΛIG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWStg (CbInXG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp (epUxVS endpointClaimS endpointClaimS_spec endpointClaimS_loc
  hXIS_at_pre0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCP (cbInSd_coverTP cbInSd_coverZSP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWNum
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog (win_log_S h143S zD zT decNone advSg advSg_log)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS ZeroInJS)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogSJ (own_closeInJS own_zeroInJS own_epxOpsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jcLg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS jRtIVL pubAt_inputS decOS iRL_decodeIn iRL_pos
  keySepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS hX_XfS inPreD_split vOCS_eqD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS RtSS_hdr ApSS xJSS epSS jcXr_wLog_bind jcXW_congr runAcc_aF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ApSE ropsS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInSE (jcXW_ext vOCS_rootMem)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTru (jcspi_inc_trueAtCG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTruS (inTrueStepT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen (JcsOpenInOkG StInOpenFailG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnIS (jcsOpenEvInG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnISp (cbInG_mem cbInG_open_boundP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (TrIS epsInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInW (jcsOpenBndInW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (qRIS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VLogF (runLog_bindRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (hIv_cfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpsI (opsIS hopsA_SE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBGrd (gOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (KsT)

/-! ## 1. Generic: a prover with the same run projects to the same run -/

section Gen

variable {L : ℕ}

/-- Two provers with the same output at `G` give the same projected output at `G`. -/
theorem bindRet_run_of {α β' : Type} (Ap Ap' : OC (QB L) Dig α) (h : ∀ G : QB L → Dig, Ap.run G = Ap'.run G)
    (f : α → β') (G : QB L → Dig) :
    (Ap.bind (fun a => OC.ret (f a))).run G = (Ap'.bind (fun a => OC.ret (f a))).run G := by
  rw [OC.run_bind, OC.run_bind, h]

end Gen

/-! ## 2. At S: the transfers to a window prover `Ap` whose log extends `ApSS`'s -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hhf in
/-- **`hX` AT `Ap`**: on every accepted run the bundle's matrix `XfS … (PreOCS kc)` is J's matrix read at the window
prover's log. -/
theorem hX_XfG (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (U : K) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig)
    (hacc : RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G) :
    XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A G
      = jcXW (xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)) (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          Ap (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
          (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A)) (aSg (aProj s0 A)) G := by
  obtain ⟨V, hV⟩ := hAl G
  rw [hX_XfS Lq hL20 cfg sJ0 decOut d0 o0 hhf kc U s0 A hs hL G hacc]
  exact (jcXW_ext _ _ (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) Ap _ _ _ G V hV
    (vOCS_rootMem Lq hL20 R cfg hhf hs hL sJ0 decOut d0 o0 (aProj s0 A) G hacc)).symm

/-- **the window prover `Ap`'s log extends the common log** at the prover's statement's header. -/
theorem win_log_G (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig) :
    ∃ Rx : List (QB Lq × Dig),
      (Ap.runLog G).2
        = jcLg4 cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G)) zD zT zT decNone (advSg Lq s0 A) G ++ Rx := by
  obtain ⟨V, hV⟩ := hAl G
  obtain ⟨Rx, hRx⟩ := win_log_S Lq R cfg sJ0 decOut d0 o0 s0 A G
  have hRx' : ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2
      = jcLg4 cfg.domain cfg.key (clsHdrOf cfg.hw (sOfA Lq s0 A G)) zD zT zT decNone (advSg Lq s0 A) G ++ Rx := hRx
  exact ⟨Rx ++ V, by rw [hV, hRx', List.append_assoc]⟩

/-- **`CloseInJS` AT the window prover `Ap`'S LOG IS `ClA`.** -/
theorem closeIn_winG (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig) :
    CloseInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) (Ap.runLog G).2
      ↔ ClA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_G Lq R cfg sJ0 decOut d0 o0 s0 A Ap hAl G
  have h := own_closeInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **`ZeroInJS` AT the window prover `Ap`'S LOG IS `ZA`.** -/
theorem zeroIn_winG (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig) :
    ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (sOfA Lq s0 A G) (Ap.runLog G).2
      ↔ ZA Lq hL20 R cfg hs hL s0 A G := by
  obtain ⟨Rx, hRx⟩ := win_log_G Lq R cfg sJ0 decOut d0 o0 s0 A Ap hAl G
  have h := own_zeroInJS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone
    (advSg Lq s0 A) G _ Rx hRx
  rw [advSg_log] at h
  exact h

/-- **The salted extraction at the window prover `Ap`'s log is the one at the prover's own log.** -/
theorem jOpsS_winG (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig) :
    jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (Ap.runLog G).2 (sOfA Lq s0 A G)
      = jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key
        cfg.domain hs hL (A.runLog G).2 (sOfA Lq s0 A G) := by
  obtain ⟨Rx, hRx⟩ := win_log_G Lq R cfg sJ0 decOut d0 o0 s0 A Ap hAl G
  have h := own_epxOpsS cfg.P₀.stageTag (le64_of_le20S hL20) cfg.key cfg.domain hs hL (keySepS cfg)
    (h143S Lq hL20) cfg.hw (sOfA Lq s0 A G) zD zT zT decNone (advSg Lq s0 A) G _ Rx hRx 11 6 (2 ^ 11)
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
  rw [advSg_log] at h
  exact h

/-- **The token words at the window prover `Ap`'s log are `tokA`.** -/
theorem tokA_winG (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (G : QB Lq → Dig) (t : shieldS0.Tok) :
    jEpW (Hdr := Hdr) cfg.P₀.stageTag (jOpsS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20)
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) cfg.key cfg.domain hs hL
        (Ap.runLog G).2 (sOfA Lq s0 A G)) t
      = tokA Lq hL20 R cfg hs hL s0 A G t := by
  rw [jOpsS_winG Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A Ap hAl G]
  rfl

/-- **IN-C's LogUp event at S, at the window prover `Ap`** (the bundle's `lkIn`): `WinStL.EvStLkJ` at S's verifier, stage header `12`, the LogUp
predicate `SWLam.jcsi_ΛIG` at S's extractor and J's matrix reading, root position `9`, at the window prover. -/
def lkInG (U : K) (Ap : OC (QB Lq) Dig OutS) (cIn : ℕ) (tl : List ℕ) (eI s2 : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) :
    (QB Lq → Dig) → Prop := fun G =>
  EvStLkJ U (fun _ => false) cfg.key cfg.domain hs hL 0 (wRunJ cIn tl)
    (fun ch => (viDS cfg).bp (incCtx (viDS cfg).pub ch)) 15 12 (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2
    (Ap.bind (fun a => OC.ret (f a))) ops G

/-- **IN-C's union window's side event at S, at the window prover `Ap`** (the bundle's `Xw (.inl .inSd)`): `SWStg.CbInXG` at S's extractor,
endpoint, closeness `ClA`, verifier and families at the prover's statement, S's schedule there. -/
def XinSdG (U : K) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS) (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  CbInXG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
    (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) (pDS cfg) n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
    (Ap.bind (fun a => OC.ret (f a))) ops G

/-- The window prover's projected log is its own. -/
theorem wLog_ApG (Ap : OC (QB Lq) Dig OutS) {β' : Type}
    (f : OutS → β') (G : QB Lq → Dig) :
    wLog (Ap.bind (fun a => OC.ret (f a))) G
      = (Ap.runLog G).2 :=
  cbW_runLog _ f G

include hhf in
/-- **`hcInSd` AT S, AT A WINDOW PROVER `Ap` WHOSE LOG EXTENDS `ApSS`'s.** At every oracle: an accepted run at S's families read at the prover's statement, the census
true of the bundle's matrix `XfS … (PreOCS kc)`, IN-C's relation `InSatA` refused and no IN-C LogUp event give the
union window's event at the window prover or the side event `XinSdS`. -/
theorem hcInSd_G (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    -- public facts
    (hPV : cfg.P₀.statement.inp.Valid) (hVV : cfg.P₀.statement.inp.V = 131072)
    (hEF : cfg.P₀.embeddingFold = embFoldL cfg.P₀.statement.inp)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    -- parameters
    (n0 rH S eI : ℕ) (hn0 : n0 ≤ 32)
    -- the window system's
    (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB Lq) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks cfg.key) (off : Option Dig → UInt64)
    (hoff : off cfg.key = 0) (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (s1 s2 emax : ℕ) (hs1 : s1 < 34) (h2 : s2 ≤ 34)
    {W β' : Type} {Wd : Wins W ι (ItF (fun _ => false) Ks Lq) (QB Lq) Dig OutS} (f : OutS → β')
    (ops : β' → List Op) (w : W)
    (hwd : IsStSDWin U (fun _ => false) Ks st cfg.key hk cfg.domain hs hL off 0 (wRunJ cIn tl) (P0S cfg) 15 12
      stgHostIn
      (sshΦICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (viDS cfg) n0 12 15 ogStage.lc
        ogStage.h ogStage.Q ogStage.e 41 rH (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      sshDgI
      (stgFstICG U hbij (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (P0S cfg) (vdWin (viDS cfg)) n0 12 15
        ogStage.lc ogStage.h ogStage.Q ogStage.e 41 rH S
        (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) 9 (epSS Lq hL20 R cfg hs hL U)))
      s1 emax Wd (Ap) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq)))
    (hopsA : ∀ (G : QB Lq → Dig)
      (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops ((Ap.bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hsqA : ∀ G : QB Lq → Dig,
      sqN (ops ((Ap.bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822) :
    ∀ G : QB Lq → Dig,
      RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G →
      CensusOK (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) U jcsEv
        (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G →
      ¬ InSatA Lq hL20 R cfg hs hL (Exec.Block.Join.W16.piB K) s0 A (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G →
      ¬ lkInG Lq hL20 R cfg hs hL U Ap cIn tl eI s2 f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst) (stepsF (fun _ => false) Ks Lq off (wRunJ cIn tl) hW hW64)
          Wd (Ap) chs w G
        ∨ XinSdG Lq hL20 R cfg hhf hs hL U s0 A Ap n0 rH S f ops G := by
  intro G hacc hcen hIn hlk
  have hcl : ClA Lq hL20 R cfg hs hL s0 A G := by
    by_contra h
    exact hIn (Or.inr h)
  -- the census at the covers' form (J7c-4: `SBX.hX_XfS`)
  have hX := hX_XfG Lq hL20 R cfg hhf hs hL sJ0 decOut d0 o0 kc U s0 A Ap hAl G hacc
  have hcen' : CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
      (jcXW (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (Ap) (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (aSg (aProj s0 A))) G := by
    intro T
    have h := hcen T
    rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl] at h
    exact h
  -- the decoded IN-C core is canonical (`hcan` at S's decoder)
  have hcanT : ∀ T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G),
      Block.CoreCanon T.inSeg.1.core := by
    intro T
    have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.raw0
      ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).state T.tr0) ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).pos T.tr0)
    exact hcan (sOfA Lq s0 A G) G _ _ _ _ (e1.symm.trans T.hdecIn)
  have h8 := RtSS_hdr Lq hL20 R cfg hhf (sOfA Lq s0 A G)
  have hacc' := runAcc_aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  by_cases hrel : jcsInRel R (Exec.Block.Join.W16.piB K) jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A)
      (XfS Lq hL20 R cfg U (PreOCS Lq cfg kc) s0 A) G
  · -- the zero branch
    have hZ : ¬ ZA Lq hL20 R cfg hs hL s0 A G := fun h => hIn (Or.inl ⟨hrel, h⟩)
    have hZw : ¬ ZeroInJS Hdr cfg.P₀.stageTag Lq (le64_of_le20S hL20) (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
        cfg.key cfg.domain hs hL (sOfA Lq s0 A G)
        (wLog (Ap.bind (fun a => OC.ret (f a))) G) := by
      rw [wLog_ApG]
      exact fun h => hZ ((zeroIn_winG Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A Ap hAl G).1 h)
    exact cbInSd_coverZSP (key := cfg.key) (domain := cfg.domain) (hs := hs) (hL := hL) (hL20 := hL20)
      (hL64 := hL64) (U := U) (hbij := hbij) (hU := hU) (tag := cfg.P₀.stageTag) (h64 := le64_of_le20S hL20)
      (hrS := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) (xE := cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20))
      (Rp := cfg.P₀.statement) (P0 := P0S cfg) (Vi := viDS cfg) (p := pDS cfg) (cx0 := rcCx0)
      (Epad := shdEpad cfg.P₀.statement.inp) (n0 := n0) (rA := 41) (rH := rH) (S := S) (hrA := rfl)
      (xJ := xJSS Lq hL20 R cfg U)
      (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (R := sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (B := sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (BT := sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (JT := sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (l := blocks) (segs := aSg (aProj s0 A))
      (G := G) (hIv := SWTr.hIv_cfgS cfg (sOfA Lq s0 A G)) (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
      (hw := cfg.hw) (s := sOfA Lq s0 A G) (hhdr := rfl) (hin := fun _ => rfl)
      (hm := hmI_S cfg) (hP := hP_S cfg) (hgt := hgt_S cfg hL20) (hgeomS := hgeomS_S cfg hL20) (hhost := hhost_S cfg)
      (h3 := h3_S cfg) (hd1 := hd1_S cfg) (hd2 := hd2_S cfg) (hN := hN_S cfg) (hN64 := hN64_S cfg)
      (hti := hti_S cfg) (hvoc := hvoc_S cfg) (htB := htB_S cfg) (hbIn := hbIn_S cfg) (hGb := hGb_S cfg)
      (hlt := hlt_S cfg) (hlt12 := hlt12_S cfg) (hlc := hlc_S cfg) (hbos := hbos_S cfg hPV) (hkap := hkap_S cfg hPV)
      (hns := hns_S cfg) (hVV := hVV) (hEmb := hEmb_S cfg U hU hPV hEF) (hvP := hvP_S cfg hVV) (hV := hV_S cfg hVV)
      (htok := htok_S cfg) (hcq := hcq_S cfg) (hep := hep_S cfg) (hpow := hpow_S cfg) (hlw8 := hlw8_S cfg)
      (hn0 := by rw [h8]; omega) (eI := eI) (Rk := fun _ => false) (Ks := Ks) (st := st) (hinj := hinj) (hst := hst)
      (hk := hk) (off := off) (hoff := hoff) (cIn := cIn) (tl := tl) (h64c := h64c) (hW := hW) (hW64 := hW64)
      (s1 := s1) (s2 := s2) (emax := emax) (hs1 := by rw [h8]; omega) (h2 := by rw [h8]; omega)
      (Cl := ClA Lq hL20 R cfg hs hL s0 A) (Ap := Ap) (f := f) (ops := ops) (w := w)
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hZw hlk
  · -- the relation branch
    have hnot : ¬ jcsInRel cfg.P₀.statement (Exec.Block.Join.W16.piB K) jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A)
        (jcXr (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (wLog (Ap.bind (fun a => OC.ret (f a))))
          (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
          (aSg (aProj s0 A))) G := by
      intro h
      apply hrel
      unfold jcsInRel at h ⊢
      rw [cfg.hStmt₀, jcXr_wLog_bind] at h
      rw [hX, jcXW_congr _ _ _ (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
        (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) _ G rfl rfl]
      exact h
    exact cbInSd_coverTP (key := cfg.key) (domain := cfg.domain) (hs := hs) (hL := hL) (hL20 := hL20)
      (hL64 := hL64) (U := U) (hbij := hbij) (hU := hU) (xE := cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20))
      (Rp := cfg.P₀.statement) (hPV := hPV) (P0 := P0S cfg) (Vi := viDS cfg) (p := pDS cfg) (cx0 := rcCx0)
      (Epad := shdEpad cfg.P₀.statement.inp) (hE := shdEpad_hE cfg.P₀.statement.inp) (n0 := n0) (rA := 41)
      (rH := rH) (S := S) (hrA := rfl) (xJ := xJSS Lq hL20 R cfg U)
      (E := sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (R := sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (B := sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (I := sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (BT := sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (JT := sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (l := blocks) (segs := aSg (aProj s0 A))
      (G := G) (hIv := SWTr.hIv_cfgS cfg (sOfA Lq s0 A G)) (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
      (hin := fun _ => rfl)
      (hm := hmI_S cfg) (hP := hP_S cfg) (hgt := hgt_S cfg hL20) (hgeomS := hgeomS_S cfg hL20) (hhost := hhost_S cfg)
      (h3 := h3_S cfg) (hd0 := hd0_S cfg) (hd1 := hd1_S cfg) (hd2 := hd2_S cfg) (hN := hN_S cfg) (hN64 := hN64_S cfg)
      (hti := hti_S cfg) (hvoc := hvoc_S cfg) (htB := htB_S cfg) (hbIn := hbIn_S cfg) (hGb := hGb_S cfg)
      (hlt := hlt_S cfg) (hlt12 := hlt12_S cfg) (hlc := hlc_S cfg) (hbos := hbos_S cfg hPV) (hkap := hkap_S cfg hPV)
      (hns := hns_S cfg) (hVV := hVV) (hEmb := hEmb_S cfg U hU hPV hEF) (hvP := hvP_S cfg hVV) (hV := hV_S cfg hVV)
      (htok := htok_S cfg) (hcq := hcq_S cfg) (hbosP := hbosP_S cfg) (hTP := hTP_S cfg) (hkP := hkP_S cfg)
      (hep := hep_S cfg) (hpow := hpow_S cfg) (hlw8 := hlw8_S cfg)
      (hn0 := by rw [h8]; omega) (eI := eI) (Rk := fun _ => false) (Ks := Ks) (st := st) (hinj := hinj) (hst := hst)
      (hk := hk) (off := off) (hoff := hoff) (cIn := cIn) (tl := tl) (h64c := h64c) (hW := hW) (hW64 := hW64)
      (s1 := s1) (s2 := s2) (emax := emax) (hs1 := by rw [h8]; omega) (h2 := by rw [h8]; omega)
      (epX := epSS Lq hL20 R cfg hs hL U)
      (XI := epUxVS (K := K) cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 6
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20))
      (hepX := endpointClaimS_spec cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) U)
      (hepL := fun _ hn => endpointClaimS_loc cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) U hn)
      (tokX := tokA Lq hL20 R cfg hs hL s0 A) (Cl := ClA Lq hL20 R cfg hs hL s0 A)
      (Ap := Ap) (f := f) (ops := ops) (w := w)
      (hXIp := fun T rest hclG t hr hc => by
        rw [wLog_ApG]
        exact (hXIS_at_pre0 (K := K) (tag := cfg.P₀.stageTag) (L := Lq) (h64 := le64_of_le20S hL20) (key := cfg.key)
          (domain := cfg.domain) (hs := hs) (hL := hL) (hrS := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
          (hw := cfg.hw) (s := sOfA Lq s0 A G) (lg := (Ap.runLog G).2)
          (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (hhdr := rfl) (tailOps := rest) (G := G) (T := T)
          (hcl := (closeIn_winG Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A Ap hAl G).2 hclG) t hr hc).trans
          (congrArg (algebraMap GF K) (tokA_winG Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A Ap hAl G t)))
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hnot hlk

/-- **IN-C'S CENSUS-TO-`StgTrueAtC` STEP AT S, AT `Ap`** (`SWTruS.inTrueStepS` at a generic window prover) (`OpnIS.InTrueStepG`'s implication, at every oracle `G`, at the objects
`XinSdS` reads there: S's families and schedule at the prover's statement, S's salted extractor and endpoint, the
window prover). Inputs: the IN-C decoder's canonicity `hcan` and the window system's `hopsA` (both those of
`SWInCS.hcInSd_S`). -/
theorem inTrueStepG (U : K) (hU : U ^ 2 = algebraMap GF K 7) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsA : ∀ (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops ((Ap.bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest) :
    RunAcc (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
        (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) G →
    CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
        (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
        (jcXr (xJSS Lq hL20 R cfg U) (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (wLog (Ap.bind (fun a => OC.ret (f a))))
          (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
          (aSg (aProj s0 A))) G →
    JcsOpenInOkG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
      (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc ogStage.h ogStage.Q ogStage.e 41
      rH S G ((Ap.bind (fun a => OC.ret (f a))).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) →
    ¬ StInOpenFailG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs
      hL (viDS cfg) n0 ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) 41 rH S
      (jCsIOI U jcsEv (xJSS Lq hL20 R cfg U) (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).rootPos
        (epSS Lq hL20 R cfg hs hL U)) G
      ((Ap.bind (fun a => OC.ret (f a))).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := by
  refine inTrueStepT U hU (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key
    cfg.domain hs hL hL20 (viDS cfg) (pDS cfg) rcCx0 n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (hIv_cfgS cfg (sOfA Lq s0 A G)) (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (fun _ => rfl) (hmI_S cfg)
    (hgt_S cfg hL20) (Ap.bind (fun a => OC.ret (f a))) ops G ?_ hopsA
  intro T
  have e1 := iRL_decodeIn lrV2OC (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G T.raw0
    ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).state T.tr0) ((sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G).pos T.tr0)
  exact hcan (sOfA Lq s0 A G) G _ _ _ _ (e1.symm.trans T.hdecIn)

/-- **IN-C'S SIDE EVENT AT S, AT `Ap`, IS INSIDE IN-C'S OPENING EVENT AT THE OBJECTS READ AT EACH ORACLE** (`OpnISp.cbInG_mem`
with `inTrueStepS`). -/
theorem xinSdG_mem (U : K) (hU : U ^ 2 = algebraMap GF K 7) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsA : ∀ (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops ((Ap.bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hX : XinSdG Lq hL20 R cfg hhf hs hL U s0 A Ap n0 rH S f ops G) :
    jcsOpenEvInG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
      (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) ((RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)).hdr.length + 4) ogStage.lc
      ogStage.h ogStage.Q ogStage.e 41 rH S
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      (Ap.bind (fun a => OC.ret (f a))) ops G :=
  cbInG_mem U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
    (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) (pDS cfg) n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (Ap.bind (fun a => OC.ret (f a)))
    ops G (inTrueStepG Lq hL20 R cfg hhf hs hL U hU s0 A Ap hcan n0 rH S f ops G hopsA) hX

/-- **(f) AT `Ap`: `Pr[XinSdG] ≤ epsInS`** at S's numbers `rH = (icsDS hL20 cfg sJ0).pH.rows`, `S = (pDS cfg).S`, from
the reduction lane's (C) at the window prover `Ap.bind (ret ∘ f)` (`OpnInW.jcsOpenBndInW`; its `hlogE` is `hAl` through
`VLogF.runLog_bindRet`). Constant unchanged. -/
theorem xinSdG_bound (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAl : ∀ G : QB Lq → Dig, ∃ V, (Ap.runLog G).2 = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 ++ V)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (n0 : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops ((Ap.bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (XinSdG Lq hL20 R cfg hhf hs hL U s0 A Ap n0 (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S f ops)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  cbInG_open_boundP _ _ _
    (fun G hX => xinSdG_mem Lq hL20 R cfg hhf hs hL U hU s0 A Ap (fun s G r b x y h => (hcan s G r b x y h).1) n0
      _ _ f ops G (hopsA G) hX)
    (jcsOpenBndInW Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A hcan
      (Ap.bind (fun a => OC.ret (f a))) ops
      (fun G => by
        obtain ⟨V, hV⟩ := hAl G
        exact ⟨V, by rw [runLog_bindRet]; exact hV⟩)
      hopsA qa hA hq)

include hhf in
/-- **The IN-C reader's `hopsA` at `Ap`** (`SWOpsI.hopsA_SE` through `hAr`: `Ap`'s output is `ApSE`'s). -/
theorem hopsA_G (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (Ap : OC (QB Lq) Dig OutS)
    (hAr : ∀ G : QB Lq → Dig, Ap.run G = (ApSE Lq cfg sJ0 decOut d0 o0 nE s0 A).run G)
    (kO : Dig) (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (hW : ∀ k, 0 < WfS cIn gO kr m2 wB lat k)
    (hW64 : ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64) (hk : KsT cfg.key kO cfg.key) (N M : ℕ)
    (hL64 : Lq < 2 ^ 64) (hkey : cfg.key ≠ some kO) (h64c : cIn + 1091 < 2 ^ 64)
    (hc : (jIncPart (pDS cfg)).sq ≤ cIn + 822) (hM : M = 10 + (jIncPart (pDS cfg)).len) (hN : M ≤ N)
    (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G) :
    ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
      gOps (fun _ => false) (KsT cfg.key kO) Lq (offS kO cIn gO) (WfS cIn gO kr m2 wB lat) hW hW64 cfg.key hk N
        (opsIS M cIn) ((Ap.bind (fun a => OC.ret (id a))).run G)
        = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest := by
  rw [bindRet_run_of Ap _ hAr id G]
  exact hopsA_SE Lq hL20 R cfg hhf sJ0 decOut d0 o0 s0 A kO cIn gO kr m2 wB lat hW hW64 hk N M nE hL64 hkey h64c hc
    hM hN G T

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Premises: two provers with the same output (`ret 1`, `ret 1`) project to the same output (`bindRet_run_of`).
Failure control: provers with different outputs (`ret 1`, `ret 2`) project to different outputs, so `hAr` is
load-bearing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := ((OC.ret n : OC (QB 64) Dig ℕ).bind (fun a => OC.ret (a + 1))).run (fun _ => zeroDig)
    = ((OC.ret n : OC (QB 64) Dig ℕ).bind (fun a => OC.ret (a + 1))).run (fun _ => zeroDig)
  honestAccepts n := ((OC.ret n : OC (QB 64) Dig ℕ).bind (fun a => OC.ret (a + 1))).run (fun _ => zeroDig)
    ≠ ((OC.ret (n + 1) : OC (QB 64) Dig ℕ).bind (fun a => OC.ret (a + 1))).run (fun _ => zeroDig)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), bindRet_run_of _ _ (fun _ => rfl) _ _, fun h => absurd h (by decide : (2 : ℕ) ≠ 3)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWGnI
