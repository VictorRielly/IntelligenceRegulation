/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 26: **`hcInSd` AT S** (the bundle field
`BundleSG.J7DataTQS.hcInSd` at S's families read at the prover's statement, `FinASJ.aF … (aProj s0 A)`, the bundle's
matrix `FinalCSJ2.XfS … (SBX.PreOCS kc) s0 A`, its IN-C relation `FinalSJ.InSatA`, and the window prover
`AsmInst.runP (aProj s0 A) (SBHBr.vOCS …)`).

At each oracle `G`, with `s := FinalSJ.sOfA … G` (the prover's statement) and S's schedule `RtSS … s`
(`FarDepSJ.jRtIVL lrV2`, header `8`, so stage header `12` and root position `9` for every statement):
* `¬ InSatA` gives `ClA` and (`¬ jcsInRel` or `¬ ZA`);
* the census at `XfS` is the census at `jcXW (SBX.xJB …) …` (`SBX.hX_XfS`, J7c-4);
* the closeness, zero condition and token words at the window prover's log are the bundle's (`SWLog`);
* `SWInCP.cbInSd_coverTP` (the `¬ jcsInRel` branch) and `cbInSd_coverZSP` (the `¬ ZA` branch), with every verifier
  number from `SWNum`, give the union window's event or **`XinSdS`** (the side event `SWStg.CbInXG` at S's objects at
  the prover's statement).

Definitions: `RtSS`, `ApSS`, `xJSS` (`SBX.xJB`), `epSS` (`SWEp.endpointClaimS`), `lkInS` (the IN-C LogUp event, the
bundle's `lkIn`), `XinSdS` (the bundle's `Xw (.inl .inSd)`). Theorem: **`hcInSd_S`**.

Named inputs, none a conclusion: public facts (`hL20`, `hL64`, `hs`, `hL`, the header fit `hhf`, the decoder canonicity
`hcan` (`FinalCSJ3`'s), `hPV`, `hVV`, the fold pin `hEF`); the window system's (the window lane's): `hwd`
(`IsStSDWin` at exactly the arguments posted on the log, stage header `12`), `hopsA` / `hsqA` (the window prover's
operations start with the run's prefix before block `0`, at most `cIn + 822` squeezes), `hs1`, `h2`; the parameters
`n0 ≤ 32`, `rH`, `S`, `eI`, `emax`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration the schedule's stage header is `12` for every
statement and the window premise's root position is `9`; control: not `13`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWInCP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWLog
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWNum
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLog (closeIn_win zeroIn_win tokA_win)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S shdP_hrS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (ZeroInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (CloseInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS jRtIVL pubAt_inputS decOS iRL_decodeIn iRL_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA tokA ZA ClA InSatA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ (fit64S fitRS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalCSJ2 (XfS tgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (xJB PreOCS hX_XfS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)

section Gen

variable {K : Type} {L : ℕ} {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **J's matrix read at a projected prover's log is the one read at the prover's own log.** -/
theorem jcXr_wLog_bind (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    {α β : Type} (W : OC (QB L) Dig α) (f : α → β)
    (E : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) :
    jcXr xJ absOf (wLog (W.bind (fun a => OC.ret (f a)))) E R segs G = jcXW xJ absOf W E R segs G := by
  simp only [jcXW, jcXr, CBIO.jcLgW, wLog, cbW_runLog]

/-- **J's matrix depends on the run's entry and steps at the oracle only.** -/
theorem jcXW_congr (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    {α : Type} (W : OC (QB L) Dig α)
    (E E' : (QB L → Dig) → ZK60.J.Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R R' : (QB L → Dig) → ZK60.J.RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) (hE : E G = E' G) (hR : R G = R' G) :
    jcXW xJ absOf W E R segs G = jcXW xJ absOf W E' R' segs G := by
  simp only [jcXW, jcXr, hE, hR]

/-- **Acceptance at the families read at the prover's statement is acceptance at that statement's families.** -/
theorem runAcc_aF {Hdr : Type} {Sg : ZK60.J.Sig} (fE : ClsStmt Hdr → (QB L → Dig) → ZK60.J.Entry Sg)
    (fR : ClsStmt Hdr → (QB L → Dig) → ZK60.J.RunSteps Sg) (fB : ClsStmt Hdr → (QB L → Dig) → ZK60.J.BlockSteps Sg)
    (fI : ClsStmt Hdr → (QB L → Dig) → ZK60.J.StageSteps Sg)
    (fBT : ClsStmt Hdr → (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (fJT : ClsStmt Hdr → (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (P : OC (QB L) Dig (ClsStmt Hdr × JFrames)) (l : ℕ) (segs : (QB L → Dig) → List Sg.Bytes) (G : QB L → Dig)
    (h : RunAcc (aF fE P) (aF fR P) (aF fB P) (aF fI P) (aF fBT P) (aF fJT P) l segs G) :
    RunAcc (fE (P.run G).1) (fR (P.run G).1) (fB (P.run G).1) (fI (P.run G).1) (fBT (P.run G).1) (fJT (P.run G).1)
      l segs G := h

end Gen

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **S's run schedule at a statement** (`FarDepSJ.jRtIVL lrV2` at the deployed configuration). -/
noncomputable def RtSS (s : ClsStmt Hdr) :=
  jRtIVL lrV2 cfg.key cfg.domain cfg.hw s (hhf s) hL20 (cfg.pubAt s) (viDS cfg) (pubAt_inputS cfg s)
    (icsDS hL20 cfg s) rcCx0 cfg.baseEntry

include hhf in
/-- S's header is eight operations at every statement. -/
theorem RtSS_hdr (s : ClsStmt Hdr) : (RtSS Lq hL20 R cfg hhf s).hdr.length = 8 := clsHdrOps_length _ _ _

/-- **The window prover at S.** -/
noncomputable abbrev ApSS (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) :
    OC (QB Lq) Dig OutS :=
  runP (aProj s0 A) (vOCS Lq cfg sJ0 decOut d0 o0)

/-- **J's matrix reading at S** (`SBX.xJB`, the reading of `SBX.hX_XfS`). -/
noncomputable abbrev xJSS (U : K) : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K :=
  xJB U (tgS cfg) (fit64S hL20) (fitRS hL20)

/-- **IN-C's input endpoint semantics at S.** -/
noncomputable abbrev epSS (U : K) : StgVw Lq → Block.ZClaim → K :=
  endpointClaimS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
    (shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20) U

/-- **IN-C's LogUp event at S** (the bundle's `lkIn`): `WinStL.EvStLkJ` at S's verifier, stage header `12`, the LogUp
predicate `SWLam.jcsi_ΛIG` at S's extractor and J's matrix reading, root position `9`, at the window prover. -/
def lkInS (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (cIn : ℕ) (tl : List ℕ) (eI s2 : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) :
    (QB Lq → Dig) → Prop := fun G =>
  EvStLkJ U (fun _ => false) cfg.key cfg.domain hs hL 0 (wRunJ cIn tl)
    (fun ch => (viDS cfg).bp (incCtx (viDS cfg).pub ch)) 15 12 (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
    (jcsi_ΛIG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.P₀.statement.inp (viDS cfg).pub
      (shdEpad cfg.P₀.statement.inp) 12 (xJSS Lq hL20 R cfg U) 9) s2
    ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

/-- **IN-C's union window's side event at S** (the bundle's `Xw (.inl .inSd)`): `SWStg.CbInXG` at S's extractor,
endpoint, closeness `ClA`, verifier and families at the prover's statement, S's schedule there. -/
def XinSdS (U : K) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (n0 rH S : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  CbInXG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) (epSS Lq hL20 R cfg hs hL U) cfg.key cfg.domain hs hL
    (ClA Lq hL20 R cfg hs hL s0 A) (viDS cfg) (pDS cfg) n0 41 rH S (xJSS Lq hL20 R cfg U)
    (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
    (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
    (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G))
    ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

/-- The window prover's projected log is its own. -/
theorem wLog_ApSS (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) {β' : Type}
    (f : OutS → β') (G : QB Lq → Dig) :
    wLog ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) G
      = ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2 :=
  cbW_runLog _ f G

include hhf in
/-- **`hcInSd` AT S.** At every oracle: an accepted run at S's families read at the prover's statement, the census
true of the bundle's matrix `XfS … (PreOCS kc)`, IN-C's relation `InSatA` refused and no IN-C LogUp event give the
union window's event at the window prover or the side event `XinSdS`. -/
theorem hcInSd_S (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)
    (kc : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List ZK60.B6b.TowerExec.SiteJ × ZK60.B6b.TowerExec.LaterP))
    (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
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
      s1 emax Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) f ops w)
    (chs : OutS → List (ι × List (ItF (fun _ => false) Ks Lq)))
    (hopsA : ∀ (G : QB Lq → Dig)
      (T : ZK60.J.RunTrace (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) G) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G)
        (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G) G) blocks (aSg (aProj s0 A) G)),
      ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (hsqA : ∀ G : QB Lq → Dig,
      sqN (ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822) :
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
      ¬ lkInS Lq hL20 R cfg hs hL U sJ0 decOut d0 o0 s0 A cIn tl eI s2 f ops G →
      evWin (forestJ (fun _ => false) Ks Lq st hinj hst) (stepsF (fun _ => false) Ks Lq off (wRunJ cIn tl) hW hW64)
          Wd (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) chs w G
        ∨ XinSdS Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 s0 A n0 rH S f ops G := by
  intro G hacc hcen hIn hlk
  have hcl : ClA Lq hL20 R cfg hs hL s0 A G := by
    by_contra h
    exact hIn (Or.inr h)
  -- the census at the covers' form (J7c-4: `SBX.hX_XfS`)
  have hX := hX_XfS Lq hL20 cfg sJ0 decOut d0 o0 hhf kc U s0 A hs hL G hacc
  have hcen' : CensusOK (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G)) (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A)) U jcsEv
      (jcXW (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
        (ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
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
        (wLog ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))) G) := by
      rw [wLog_ApSS]
      exact fun h => hZ ((zeroIn_win Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A G).1 h)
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
      (Cl := ClA Lq hL20 R cfg hs hL s0 A) (Ap := ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) (f := f) (ops := ops) (w := w)
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hZw hlk
  · -- the relation branch
    have hnot : ¬ jcsInRel cfg.P₀.statement (Exec.Block.Join.W16.piB K) jcsPix0 (tokA Lq hL20 R cfg hs hL s0 A)
        (jcXr (xJSS Lq hL20 R cfg U) (Exec.Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
          (wLog ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))))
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
      (Ap := ApSS Lq R cfg sJ0 decOut d0 o0 s0 A) (f := f) (ops := ops) (w := w)
      (hXIp := fun T rest hclG t hr hc => by
        rw [wLog_ApSS]
        exact (hXIS_at_pre0 (K := K) (tag := cfg.P₀.stageTag) (L := Lq) (h64 := le64_of_le20S hL20) (key := cfg.key)
          (domain := cfg.domain) (hs := hs) (hL := hL) (hrS := shdP_hrS (Hdr := Hdr) cfg.P₀.stageTag hL20)
          (hw := cfg.hw) (s := sOfA Lq s0 A G) (lg := ((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).runLog G).2)
          (Rt := RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) (hhdr := rfl) (tailOps := rest) (G := G) (T := T)
          (hcl := (closeIn_win Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A G).2 hclG) t hr hc).trans
          (congrArg (algebraMap GF K) (tokA_win Lq hL20 R cfg hs hL sJ0 decOut d0 o0 s0 A G t)))
      (hwd := hwd) (chs := chs) (hcanT := hcanT) (hopsA := hopsA G) (hsqA := hsqA G) (hlabA := fun _ _ _ => rfl)
      hcl hacc' hcen' hnot hlk

end AtS

/-! ## Non-vacuity -/

section NonVacS

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fx_hhfS)

/-- Premises: S's deployed header fits `2^20` at the statement. Honest: S's schedule at the deployed configuration has
stage header `12` and root position `9` (the window premise's arguments); control: the stage header is not `13`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises s := 64 + ((fxCfgS.hw s.hdr).shape.length + (fxCfgS.hw s.hdr).params.length
    + (fxCfgS.hw s.hdr).chunk.length + 84) ≤ 2 ^ 20
  honestAccepts s := (RtSS (2 ^ 20) (le_refl _) _ fxCfgS fx_hhfS s).hdr.length + 4 = 12
    ∧ JRt.rootPos (RtSS (2 ^ 20) (le_refl _) _ fxCfgS fx_hhfS s) = 9
    ∧ (RtSS (2 ^ 20) (le_refl _) _ fxCfgS fx_hhfS s).hdr.length + 4 ≠ 13

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨(), zeroDig, 0⟩, fx_hhfS _, ?_, ?_, ?_⟩
  · rw [RtSS_hdr]
  · unfold JRt.rootPos
    rw [RtSS_hdr]
  · rw [RtSS_hdr]
    decide

end NonVacS

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS
