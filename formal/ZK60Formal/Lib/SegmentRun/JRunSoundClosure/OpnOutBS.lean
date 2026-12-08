/-
Profile J v2 (D109), D105's own-query route (3), step (c), OUT-C's opening (C) piece (f) (`OpnOutBS`): **OUT-C's
opening event at the window prover is rare** (the OUT-C twin of `OpnInBS.opnIC_mem` / `jcsOpenBndInS`).

At S the OUT-C verifier is `OutShS.voS cfg v` at the prover's verdict `v`, which varies with the oracle. The kinds
must be statement-free (`BndOutS.bndOutS` bounds one fixed kind), and OUT-C's slot reader reads the verifier's
`define`, which reads the verdict; so the kinds data `OpnClOS.jsoDOS` reads the verifier off the transcript's header
(`RunVerdictW.vdWout (voS cfg)`, the verdict byte, FINDING J7c-6's reader). The byte is the verdict only when the
verdict is below `256` (`SWOutSdS.vd_clsHdr`), so the event bounded here carries `v < 256` (J7c's side event has
`v ≤ 1` from the refused relation).

* objects at S: `pAO`, `pHO` (S's OUT-C contracts), `rowsAO` (`76`), `rowsHO` (`38`), `kMO` (`14`), `DOS` (the kinds
  data at S, statement-free) and **`DOS_valid`**; the kinds `KBO`, `KMO`, `KAO` (`Kinds2.jsoKB2`, `rtKM`,
  `Kinds2.jsoKA2`), their event `KEvO` (`BndOutS.bndOutS`'s); `RXO` (`OpnOXS.sOutRepTXS` at the prover's statement),
  `XAO`, `XHO`, `XMO` (the three salted extraction events, rows `76`, `38`, `20`);
* **`opnOC_mem`**: on every oracle where `v < 256`, S's run accepts and OUT-C's opening facts at `cxS` fail at the
  window prover's log and transcript (`OpnOS.jcsOpenEvOutG` at `voS cfg v`, header `hlS cfg sJ0 + 2`, `rA = 76`,
  `rH = 38`, `S = 8`), one of the three extraction events or one of the three kinds' events holds;
* **`epsOutS`**, **`jcsOpenBndOutS`**: `Pr ≤ 3·u126 (qa + qROS) 2 + Σ bndB K qa qROS 56`.

Inputs (none carries a conclusion): public `hhf`, `hs`, `hL`, `hL64`, `hK`, `hv` (OUT-C's profile is valid); `hdecO`
(OUT-C's decoder returns canonical cores: J7c's `hdecO`); `hopsO` (the window system's: the window prover's operations
are the run's prefix, OUT-C's part steps, then more; J7c's). Constant: `SideFitS3`'s `εO` terms.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): each extraction term is below `1` at `q = 2^64`, and the header-read
reader returns the verifier at the header's verdict byte (`vd_clsHdr`); failure control: the event's `v < 256`
conjunct fails at `v = 256`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnClOS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOXS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnOLg
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutSdS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV IncV StageSeg OutcPub OutcGeo outcAGroups outcHGroups outcLay)
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds2 (jsoKB2 jsoKA2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS le64_of_le20S)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpXCSJ (RkPcsAtL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt (cxS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOS (jcsOpenEvOutG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnXS (XOpS xOpS_u126 xokS_AH xokS_M RhXOkS RhXMOkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (MaskOkL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnClOS (jsoDOS jso_DOS_valid jso_coverOS jso_clmOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnAlOS (jso_outc_opAS jso_outc_opHS jso_outc_MS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOXS (sOutRepTXS sOutRepTXS_bounded sOutRepTXS_trace bindXO_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOLg (logO_eqS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (rcPcsAtR_stage runAcc_aF_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutShS (voS oPubS pAG pHG pOS pO_eqG h15S hOutS stagePub_outCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutCntS (hlS hqS TrS W0S w0S_len w0S_sq w0S_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (sOutRepS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndOutS (qROS bndOutS hlS_const hqS_const)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS (atStmt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS icsDS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS decOutS_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aF aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj aProj_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (ApSS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS rtSJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBTrace (jst_opsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBPar (jpS_hM jpS_hgeom sRS_hdecS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutSdS (vd_clsHdr)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open scoped ENNReal

/-! ## 1. S's OUT-C objects -/

section Obj

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's OUT-C `A` contract at verdict `v`. -/
noncomputable abbrev pAO (v : ℕ) := pAG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) v
/-- S's OUT-C `H` contract at verdict `v`. -/
noncomputable abbrev pHO (v : ℕ) := pHG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) v

theorem rowsAO (v : ℕ) : (pAO cfg v).rows = 76 := by
  change (outcLay (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) 14).aRows = 76
  exact (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).1

theorem rowsHO (v : ℕ) : (pHO cfg v).rows = 38 := by
  change (outcLay (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) 14).hRows = 38
  exact (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).2.1

theorem kMO (v : ℕ) : (voS cfg v).lay.nFunctionals = 14 := by
  change (outcLay (shdP_outcPub cfg.P₀.statement cfg.P₀.weightsDigest) 14).nFunctionals = 14
  exact (shdP_outcLay_nums cfg.P₀.statement cfg.P₀.weightsDigest).2.2.1

theorem pAO_stage {K : Type} [Field K] [Algebra GF K] (U : K) (v : ℕ) :
    RkPcsAtL U cfg.P₀.stageTag lrV2 ogStage (pAO cfg v) :=
  rcPcsAtR_stage U cfg.P₀.stageTag lrV2 _ _ _ (fun _ _ _ _ _ _ => rfl) (by norm_num) (h15S cfg) rfl

theorem pHO_stage {K : Type} [Field K] [Algebra GF K] (U : K) (v : ℕ) :
    RkPcsAtL U cfg.P₀.stageTag lrV2 ogStage (pHO cfg v) :=
  rcPcsAtR_stage U cfg.P₀.stageTag lrV2 _ _ _ (fun _ _ _ _ _ _ => rfl) (by norm_num) (h15S cfg) rfl

theorem rowsAO_v (v : ℕ) : (pAO cfg v).rows = (pAO cfg 0).rows := by rw [rowsAO, rowsAO]

theorem rowsHO_v (v : ℕ) : (pHO cfg v).rows = (pHO cfg 0).rows := by rw [rowsHO, rowsHO]

theorem lscO_v (v : ℕ) : (voS cfg 0).lay.logupSumClaim = (voS cfg v).lay.logupSumClaim := rfl

/-- `pOS`'s single phase at the verifier of every verdict. -/
theorem preO_v (v : ℕ) : (jIncPart (pOS cfg)).pre = 11 + shapeLen (voS cfg v).bp 0 (voS cfg v).bp.geom.slots := by
  have h := pO_eqG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) v
  unfold pOS
  rw [← h]
  show 14 + shapeLen (voS cfg v).bp 0 (voS cfg v).bp.geom.slots - 3 = _
  omega

theorem wAO_v (v : ℕ) : (pOS cfg).wA = 29 + (pAO cfg v).rows ∧ (pOS cfg).mA = (pAO cfg v).m
    ∧ (pOS cfg).wH = 10 + (pHO cfg v).rows ∧ (pOS cfg).mH = (pHO cfg v).m := by
  have h := pO_eqG cfg.P₀.stageTag (oPubS cfg) (shdP_outcGeo cfg.P₀.outRow) (h15S cfg) v
  unfold pOS
  rw [← h]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Obj

/-! ## 2. The kinds, the replay with its segment, the events -/

section Ev

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hL20 in
theorem hrAO : 32 + 8 * (pAO cfg 0).rows ≤ Lq := by
  rw [rowsAO]; exact le_trans (by norm_num) hL20

include hL20 in
theorem hr76 : 32 + 8 * 76 ≤ Lq := le_trans (by norm_num) hL20

include hL20 in
theorem hr38 : 32 + 8 * 38 ≤ Lq := le_trans (by norm_num) hL20

include hL20 in
theorem hr20 : 32 + 8 * (2 * 8 + 4) ≤ Lq := le_trans (by norm_num) hL20

/-- **S's OUT-C kinds data** (statement-free: the verifier read off the transcript's header). -/
noncomputable abbrev DOS (U : K) (sJ0 : ClsStmt Hdr) :=
  jsoDOS U cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (vdWout (voS cfg))
    (voS cfg 0).lay.logupSumClaim (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) 14 (pAO cfg 0).rows (pHO cfg 0).rows 29 10
    (hrAO Lq hL20 cfg)

/-- **It is valid** (`OpnClOS.jso_DOS_valid` at S's contracts). -/
theorem DOS_valid (U : K) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid) :
    (DOS Lq hL20 cfg hs hL U sJ0).Valid (Block.absOfC (chainEncB cfg.key cfg.domain hs Lq hL))
      (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)) :=
  jso_DOS_valid U cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (voS cfg 0) (vdWout (voS cfg))
    (voS cfg 0).lay.logupSumClaim 8 29 10 outcAGroups outcHGroups (pAO cfg 0) (pHO cfg 0) (pAO_stage cfg U 0)
    (pHO_stage cfg U 0) (hlS cfg sJ0) (hqS cfg sJ0) 14 (hrAO Lq hL20 cfg) hv hK (by norm_num)

/-- S's OUT-C `opB` kind (two openings). -/
noncomputable abbrev KBO (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr) (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid) :=
  jsoKB2 cfg.key cfg.domain hs Lq hL (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
    (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) id) hL64 hv U hbij (DOS Lq hL20 cfg hs hL U sJ0)
    (DOS_valid Lq hL20 cfg hs hL U hK sJ0 hv)

/-- S's OUT-C `M` kind. -/
noncomputable abbrev KMO (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr) (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid) :=
  rtKM cfg.key cfg.domain hs Lq hL (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
    (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) id) hL64 hv U hbij (DOS Lq hL20 cfg hs hL U sJ0)
    (DOS_valid Lq hL20 cfg hs hL U hK sJ0 hv)

/-- S's OUT-C `opA` kind (two openings). -/
noncomputable abbrev KAO (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr) (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid) :=
  jsoKA2 cfg.key cfg.domain hs Lq hL (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
    (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) id) hL64 hv U hbij (DOS Lq hL20 cfg hs hL U sJ0)
    (DOS_valid Lq hL20 cfg hs hL U hK sJ0 hv)

/-- A kind's event at OUT-C's stage prover on S's accepted runs (`BndOutS.bndOutS`'s event). -/
def KEvO (d0 : BlockSrc × List Fp2 × List Fp2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr)
    (Kd : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
      (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) id))) : (QB Lq → Dig) → Prop := fun G =>
  RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) (aF (sRS cfg (icsDS hL20 cfg)) (aProj s0 A))
      (aF (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A))
      (aF (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A)) blocks (aSg (aProj s0 A)) G
    ∧ Kd.toFirstKind.Ev ((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))) G

/-- OUT-C's replay with its segment, read at the prover's statement. -/
noncomputable abbrev RXO (d0 : BlockSrc × List Fp2 × List Fp2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (sJ0 : ClsStmt Hdr) :=
  (aProj s0 A).bind (atStmt fun s => sOutRepTXS Lq cfg s s d0 (pOS cfg) (hlS cfg sJ0) (hqS cfg sJ0))

/-- The decoded OUT-C segment's `A` root. -/
def rtAO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : Option Dig := o.2.map fun x => x.1.core.aRoot
/-- Its `A` columns. -/
def clAO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : List Block.Column :=
  (o.2.map fun x => x.1.core.aOpen.columns).getD []
/-- Its `H` root. -/
def rtHO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : Option Dig := o.2.map fun x => x.1.core.hRoot
/-- Its `H` columns. -/
def clHO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : List Block.Column :=
  (o.2.map fun x => x.1.core.hOpen.columns).getD []
/-- Its mask root. -/
def rtMO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : Option Dig := o.2.map fun x => x.1.core.maskRoot
/-- Its mask columns. -/
def clMO {X Y : Type} (o : List Op × Option (StageSeg × X × Y)) : List Block.Column :=
  (o.2.map fun x => x.1.core.maskOpen.columns).getD []

/-- `A`'s salted extraction event at OUT-C's replay with its segment. -/
def XAO (d0 : BlockSrc × List Fp2 × List Fp2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) :
    (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq 76 (le64_of_le20S hL20) (hr76 Lq hL20) (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtAO
    clAO (RXO Lq cfg d0 s0 A sJ0)

/-- `H`'s salted extraction event. -/
def XHO (d0 : BlockSrc × List Fp2 × List Fp2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) :
    (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq 38 (le64_of_le20S hL20) (hr38 Lq hL20) (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtHO
    clHO (RXO Lq cfg d0 s0 A sJ0)

/-- The mask's salted extraction event. -/
def XMO (d0 : BlockSrc × List Fp2 × List Fp2) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq) (sJ0 : ClsStmt Hdr) :
    (QB Lq → Dig) → Prop :=
  XOpS cfg.P₀.stageTag Lq (2 * 8 + 4) (le64_of_le20S hL20) (hr20 Lq hL20) (absD (chainEncB cfg.key cfg.domain hs Lq hL))
    rtMO clMO (RXO Lq cfg d0 s0 A sJ0)

/-- **OUT-C's opening event at S** (the window prover, the verifier at the prover's verdict, below `256`). -/
def JOvS (U : K) (sJ0 : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr)
    (A : AdvS Hdr Lq) {β' : Type} (f : OutS → β') (ops : β' → List Op) : (QB Lq → Dig) → Prop := fun G =>
  (sOfA Lq s0 A G).verdict < 256
    ∧ jcsOpenEvOutG U (cxS cfg.P₀.stageTag Lq (le64_of_le20S hL20)) cfg.key cfg.domain hs hL
      (voS cfg (sOfA Lq s0 A G).verdict) (hlS cfg sJ0 + 2) ogStage.lc ogStage.h ogStage.Q ogStage.e 76 38 8
      (sES (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) (sRS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G))
      (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G))
      (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg (sOfA Lq s0 A G)) blocks (aSg (aProj s0 A))
      ((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))) ops G

end Ev

/-! ## 3. (C) at the window prover -/

section Bnd

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

include hhf in
/-- **OUT-C'S OPENING EVENT AT THE WINDOW PROVER LIES IN SIX EVENTS**: where the verdict is below `256`, S's run
accepts and OUT-C's opening facts at `cxS` fail at the window prover's log and transcript, one of the three salted
extraction events of OUT-C's replay with its segment (`A`, `H`, `M`) holds, or one of the three kinds (`opB`, `M`,
`opA`) has its event at OUT-C's stage prover on an accepted run. -/
theorem opnOC_mem (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hdecO : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig) (y : StageSeg × List UInt8 × Dig),
      (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
        Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core)
    {β' : Type} (f : OutS → β') (ops : β' → List Op) (G : QB Lq → Dig)
    (hopsO : ∀ T : TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G,
      ∃ rest : List Op,
        ops (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
            (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ rest)
    (hG : JOvS Lq hL20 cfg hs hL U sJ0 d0 o0 s0 A f ops G) :
    XAO Lq hL20 cfg hs hL d0 s0 A sJ0 G ∨ XHO Lq hL20 cfg hs hL d0 s0 A sJ0 G ∨ XMO Lq hL20 cfg hs hL d0 s0 A sJ0 G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G
      ∨ KEvO Lq hL20 cfg d0 s0 A sJ0 (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv) G := by
  obtain ⟨hv256, hacc, hnot⟩ := hG
  have hAF := runAcc_aF_of (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) (sRS cfg (icsDS hL20 cfg))
    (sBS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg)
    (sBTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (sJTS (Vi := viDS cfg) (prt := pDS cfg) cfg) (aProj s0 A) blocks
    (aSg (aProj s0 A)) G hacc
  obtain ⟨T⟩ : Nonempty (TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G) :=
    ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  -- the replay's segment and operations on the trace; the header is a prefix of the run's prefix
  obtain ⟨hseg, hrunR, hpfx⟩ := sOutRepTXS_trace Lq hL20 cfg hhf (sJ := sOfA Lq s0 A G) (s := sOfA Lq s0 A G)
    (l := blocks) (segs := aSg (aProj s0 A)) (G := G) d0 (pOS cfg) T
  rw [← hlS_const cfg sJ0 (sOfA Lq s0 A G), ← hqS_const cfg sJ0 (sOfA Lq s0 A G)] at hseg
  obtain ⟨rest, hops⟩ := hopsO T
  -- OUT-C's acceptance at the run's prefix
  have hst : (T.st ZK60.J.blocks).1
      = runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (W0S Lq hL20 cfg hhf T) :=
    jst_opsG (Rt := rtSJ Lq hL20 cfg hhf (sOfA Lq s0 A G)) (mS := fun _ => 23) (hM := jpS_hM cfg (sOfA Lq s0 A G))
      (hgeom := jpS_hgeom cfg (sOfA Lq s0 A G))
      (hdecS := fun G' k raw b' p' fr fin h => sRS_hdecS cfg (icsDS hL20 cfg) (sOfA Lq s0 A G) (sOfA Lq s0 A G) G' k
        raw b' p' fr fin h) T ZK60.J.blocks le_rfl
  have hacc0 := stagePub_outCS (H := liftH G) (V := cfg.pubAt (sOfA Lq s0 A G)) T.houtC
  rw [hst] at hacc0
  obtain ⟨hcan, hsh⟩ := hdecO (sOfA Lq s0 A G) G T.rawO _ _ _ T.hdecOut
  -- the profile's goodness at the run's prefix
  have hg : RtGood Lq (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
      (W0S Lq hL20 cfg hhf T, [rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg]) := by
    refine ⟨?_, ?_, w0S_fit Lq hL20 cfg hhf T, List.Forall₂.cons (hOutS Lq hL20 cfg T) List.Forall₂.nil⟩
    · show (W0S Lq hL20 cfg hhf T).length = hlS cfg sJ0
      rw [w0S_len, hlS_const cfg (sOfA Lq s0 A G) sJ0]
    · show sqN (W0S Lq hL20 cfg hhf T) = hqS cfg sJ0
      rw [w0S_sq, hqS_const cfg (sOfA Lq s0 A G) sJ0]
  -- the profile's transcript at the window prover and at the replay
  have hτW := jso_rtTr_I Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) cfg.key cfg.domain ops G
    (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G) _ _ rest hops hg
  have hrunR' : (id : List Op → List Op)
      (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).run G)
      = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
          (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ [] := by
    rw [List.append_nil, OC.run_bind]
    exact hrunR
  have hτR := jso_rtTr_I Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) cfg.key cfg.domain (id : List Op → List Op) G
    (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).run G) _ _ [] hrunR' hg
  -- the logs: the window prover's is the stage prover's, which is the replay with its segment's
  have hd0 : (decOS Lq cfg (sOfA Lq s0 A G) T.raw0
      (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G))))
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
        (clsHdrOf cfg.hw (sOfA Lq s0 A G)))).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    have ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw (sOfA Lq s0 A G)) = T.tr0 :=
      (jHdr_start cfg.domain cfg.key cfg.hw (sOfA Lq s0 A G) (liftH G) T.tr0 T.htr0).symm
    have hdec : (iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).decodeIn T.raw0
        ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).state T.tr0)
        ((iRL lrV2 (cfg.pubAt (sOfA Lq s0 A G)) (icsDS hL20 cfg (sOfA Lq s0 A G)) G).pos T.tr0)
        = some (T.inSeg, T.root, T.end0) := T.hdecIn
    rw [iRL_decodeIn (lrV2OC (L := Lq)), iRL_state, iRL_pos] at hdec
    rw [ht0]
    exact hdec
  have hlogW : ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
      = ((RXO Lq cfg d0 s0 A sJ0).runLog G).2 := by
    rw [logO_eqS Lq R cfg hs hL (le_trans (by norm_num) hL20) sJ0 d0 o0 s0 A (pOS cfg) f G T.raw0 T.hraw0 _ hd0]
    exact (bindXO_log Lq hL20 cfg hhf sJ0 d0 (aProj s0 A) G T).symm
  have hlogR : (((aProj s0 A).bind (atStmt fun s => sOutRepS Lq cfg s s d0 (pOS cfg))).runLog G).2
      = ((RXO Lq cfg d0 s0 A sJ0).runLog G).2 := (bindXO_log Lq hL20 cfg hhf sJ0 d0 (aProj s0 A) G T).symm
  -- the replay's segment
  have hseg' : ((RXO Lq cfg d0 s0 A sJ0).run G).2.map Prod.fst = some T.outSeg := by
    rw [OC.run_bind]
    exact hseg
  obtain ⟨y, hy, hy1⟩ := Option.map_eq_some_iff.mp hseg'
  have hrtA : rtAO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.aRoot := by
    simp only [rtAO, hy, Option.map_some, hy1]
  have hclA : clAO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.aOpen.columns := by
    simp only [clAO, hy, Option.map_some, Option.getD_some, hy1]
  have hrtH : rtHO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.hRoot := by
    simp only [rtHO, hy, Option.map_some, hy1]
  have hclH : clHO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.hOpen.columns := by
    simp only [clHO, hy, Option.map_some, Option.getD_some, hy1]
  have hrtM : rtMO ((RXO Lq cfg d0 s0 A sJ0).run G) = some T.outSeg.core.maskRoot := by
    simp only [rtMO, hy, Option.map_some, hy1]
  have hclM : clMO ((RXO Lq cfg d0 s0 A sJ0).run G) = T.outSeg.core.maskOpen.columns := by
    simp only [clMO, hy, Option.map_some, Option.getD_some, hy1]
  by_cases hXA : XAO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inl hXA
  by_cases hXH : XHO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inr (Or.inl hXH)
  by_cases hXM : XMO Lq hL20 cfg hs hL d0 s0 A sJ0 G
  · exact Or.inr (Or.inr (Or.inl hXM))
  refine Or.inr (Or.inr (Or.inr ?_))
  -- the extraction facts at the window prover's log
  have hxA : ∀ hd : List (TItem × Dig), Block.absAt hd (hlS cfg sJ0 + 2) = some T.outSeg.core.aRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (pAO cfg (sOfA Lq s0 A G).verdict).rows (hlS cfg sJ0 + 2))
        ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd
        T.outSeg.core.aOpen T.outSeg.core.aRoot := by
    intro hd habs
    rw [hlogW]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 76 (hr76 Lq hL20) rtAO clAO
      (RXO Lq cfg d0 s0 A sJ0) G _ (rowsAO cfg _) _ _ hXA hrtA hclA (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxH : ∀ hd : List (TItem × Dig), Block.absAt hd (hlS cfg sJ0 + (2 + (4 + 2))) = some T.outSeg.core.hRoot.toList →
      RhXOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL
        (rkAt ogStage (pHO cfg (sOfA Lq s0 A G).verdict).rows (hlS cfg sJ0 + (2 + (4 + 2))))
        ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd
        T.outSeg.core.hOpen T.outSeg.core.hRoot := by
    intro hd habs
    rw [hlogW]
    exact xokS_AH cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 38 (hr38 Lq hL20) rtHO clHO
      (RXO Lq cfg d0 s0 A sJ0) G _ (rowsHO cfg _) _ _ hXH hrtH hclH (by norm_num [rkAt, ogStage])
      (by norm_num [rkAt, ogStage]) hd habs
  have hxM : ∀ (hd : List (TItem × Dig)) (tM tA : Tr) (fs : List MaskFunctional),
      MaskOkL lrV2 (liftH G) cfg.P₀.stageTag (rootFp 9) (rootFp 12) T.outSeg.core.maskRoot (pOS cfg).S fs
        (toMO T.outSeg.core.maskOpen) tM tA →
      Block.absAt hd (hlS cfg sJ0 + (2 + 3)) = some T.outSeg.core.maskRoot.toList →
      RhXMOkS cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL (pOS cfg).S (hlS cfg sJ0 + (2 + 3))
        ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2) G hd tM
        T.outSeg.core.maskOpen := by
    intro hd tM tA fs hok habs
    rw [hlogW]
    exact xokS_M cfg.P₀.stageTag Lq (le64_of_le20S hL20) cfg.key cfg.domain hs hL 8 (hr20 Lq hL20) rtMO clMO
      (RXO Lq cfg d0 s0 A sJ0) G _ _ hXM hrtM hclM _ hd tM tA fs hok habs
  -- the verifier read off the header at the single phase's end
  have hW : vdWout (voS cfg) ((rtTr cfg.key cfg.domain Lq (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg))
      (jsoRdI Lq (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg) ops) G
      (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)).take
        (hlS cfg sJ0 + (jIncPart (pOS cfg)).pre)) = voS cfg (sOfA Lq s0 A G).verdict := by
    have h8 : 8 ≤ hlS cfg sJ0 := by unfold hlS; omega
    have h6 : 6 < hlS cfg sJ0 + (jIncPart (pOS cfg)).pre := by omega
    rw [hτW]
    obtain ⟨r0, hr0⟩ := hpfx
    rw [← hr0, List.append_assoc]
    exact vd_clsHdr (liftH G) _ (cfg.hw (sOfA Lq s0 A G).hdr) (sOfA Lq s0 A G).inRoot (sOfA Lq s0 A G).verdict _ _
      h6 hv256 (voS cfg)
  -- the cover at the window prover
  obtain ⟨hwA, hmA, hwH, hmH⟩ := wAO_v cfg (sOfA Lq s0 A G).verdict
  have hD := DOS_valid Lq hL20 cfg hs hL U hK sJ0 hv
  have hcnt : ∀ (H : HIn → Dig) (core : Block.Core) (t : Tr) (ch : List Fp2) (recs : List Block.SlotRec)
      (acc : Block.Acc) (t4 : Tr), StageFS.stageSlots H (voS cfg (sOfA Lq s0 A G).verdict).bp 2 OutcV.bga core t
        = .ok (ch, recs, acc, t4) → core.slots.length = (voS cfg (sOfA Lq s0 A G).verdict).bp.geom.slots.length →
        acc.claims.a.length = 29 ∧ (acc.claims.h ++ [(voS cfg (sOfA Lq s0 A G).verdict).lay.logupSumClaim]).length = 10 :=
    fun H core t ch recs acc t4 h hsl => by
      obtain ⟨hA, hH, -, -⟩ := rc_outcSlots_counts H (voS cfg (sOfA Lq s0 A G).verdict) core t ch recs acc t4 h hsl
      exact ⟨hA, hH⟩
  have hgeomO : ∀ k, k < (voS cfg (sOfA Lq s0 A G).verdict).bp.geom.slots.length →
      1 ≤ (Block.slotShape (voS cfg (sOfA Lq s0 A G).verdict).bp k).2.2 :=
    fun k hk => (rc_outcBounds (voS cfg (sOfA Lq s0 A G).verdict) k hk).1
  have hcov := jso_coverOS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL
    (voS cfg (sOfA Lq s0 A G).verdict) (pOS cfg) 29 10 (pAO cfg (sOfA Lq s0 A G).verdict)
    (pHO cfg (sOfA Lq s0 A G).verdict) 14 (hlS cfg sJ0) (hqS cfg sJ0) (pAO cfg 0).rows (pHO cfg 0).rows
    (hrAO Lq hL20 cfg) (vdWout (voS cfg)) (voS cfg 0).lay.logupSumClaim hv hD ops G
    (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
    (W0S Lq hL20 cfg hhf T) T.outSeg rest hops hg _ _ _ hacc0 hsh hcan
    ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
    hwA hmA hwH hmH hcnt hgeomO rfl (kMO cfg _) (pAO_stage cfg U _) (pHO_stage cfg U _) hW
    (lscO_v cfg _) (rowsAO_v cfg _) (rowsHO_v cfg _) (preO_v cfg _) hxA hxH hxM
  rcases hcov with hB | hM | hA | ⟨hnM, hnA⟩
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hB
    exact Or.inl ⟨hAF, (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hB.1 hB.2⟩
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hM
    exact Or.inr (Or.inl ⟨hAF, (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hM.1 hM.2⟩)
  · rw [hτW, hlogW, ← hlogR, ← hτR] at hA
    exact Or.inr (Or.inr ⟨hAF, (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).ev_of_parts _ G hA.1 hA.2⟩)
  · exfalso
    have hclm := jso_clmOS U hU hbij cfg.P₀.stageTag (le64_of_le20S hL20) hL64 cfg.key cfg.domain hs hL
      (voS cfg (sOfA Lq s0 A G).verdict) (pOS cfg) 29 10 (pAO cfg (sOfA Lq s0 A G).verdict)
      (pHO cfg (sOfA Lq s0 A G).verdict) 14 (hlS cfg sJ0) (hqS cfg sJ0) (pAO cfg 0).rows (pHO cfg 0).rows
      (hrAO Lq hL20 cfg) (vdWout (voS cfg)) (voS cfg 0).lay.logupSumClaim hv hD ops G
      (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
      (W0S Lq hL20 cfg hhf T) T.outSeg rest hops hg _ _ _ hacc0 hsh hcan
      ((((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).runLog G).2)
      hwA hmA hwH hmH hcnt hgeomO rfl (kMO cfg _) (pAO_stage cfg U _) (pHO_stage cfg U _) hW
      (lscO_v cfg _) (rowsAO_v cfg _) (rowsHO_v cfg _) (preO_v cfg _) (rc_outcGeom_gt _) hxA hxH hxM hnM hnA
    rw [rowsAO, rowsHO] at hclm
    exact hnot hclm

end Bnd

/-! ## 4. The bound -/

section Eps

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **(C)'s bound for OUT-C** at an adversary of `qa` queries: three salted extraction terms at OUT-C's replay with
its segment (`qa + qROS` queries) and the three opening kinds' terms (`BndOutS.bndOutS`). -/
noncomputable def epsOutS (hL64 : Lq < 2 ^ 64) (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr) (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (qa : ℕ) : ℝ≥0∞ :=
  u126 (qa + qROS) 2 + (u126 (qa + qROS) 2 + (u126 (qa + qROS) 2
    + (bndB (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56
      + (bndB (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56
        + bndB (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56))))

include hhf in
/-- **(C) FOR OUT-C: OUT-C'S OPENING EVENT AT THE WINDOW PROVER IS RARE** (`JOvS`: the verdict below `256` and
`OpnOS.jcsOpenEvOutG` at S's objects read at each oracle's statement, the window prover `(ApSS … (decOutS Lq cfg)
…).bind (ret ∘ f)`, header `hlS cfg sJ0 + 2`, `rA = 76`, `rH = 38`, `S = 8`): `Pr ≤ epsOutS … qa`, for an adversary
of `qa` queries with `qa + qROS + 1 ≤ 2^102`. Inputs: the public facts, the decoder's `hdecO` (J7c's) and the window
system's `hopsO`. -/
theorem jcsOpenBndOutS (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2) (sJ0 : ClsStmt Hdr)
    (hv : (jsoPfI (hlS cfg sJ0) (hqS cfg sJ0) (pOS cfg)).Valid)
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hdecO : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) (raw : List UInt8) (a c : Dig) (y : StageSeg × List UInt8 × Dig),
      (sRS cfg (icsDS hL20 cfg) s G).decodeOut raw a c = some y →
        Block.CoreCanon y.1.core ∧ StageFS.SlotsShape (voS cfg s.verdict).bp.geom y.1.core)
    {β' : Type} (f : OutS → β') (ops : β' → List Op)
    (hopsO : ∀ (G : QB Lq → Dig) (T : TrS Lq hL20 cfg (sOfA Lq s0 A G) (sOfA Lq s0 A G) blocks (aSg (aProj s0 A)) G),
      ∃ rest : List Op,
        ops (((ApSS Lq R cfg sJ0 (decOutS Lq cfg) d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = W0S Lq hL20 cfg hhf T ++ stpsOps (rtPartStps (jIncPart (pOS cfg))
            (rtOutcData (voS cfg (sOfA Lq s0 A G).verdict) T.outSeg)) ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + qROS + 1 ≤ 2 ^ 102) :
    prH (JOvS Lq hL20 cfg hs hL U sJ0 d0 o0 s0 A f ops)
      ≤ epsOutS Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv qa := by
  have hP := aProj_bounded s0 hA
  have hRX : (RXO Lq cfg d0 s0 A sJ0).Bounded (qa + qROS) :=
    hP.bind (k := atStmt fun s => sOutRepTXS Lq cfg s s d0 (pOS cfg) (hlS cfg sJ0) (hqS cfg sJ0))
      (fun b => sOutRepTXS_bounded Lq cfg b.1 b.1 d0 (pOS cfg) (hlS cfg sJ0) (hqS cfg sJ0) b.2)
  have bA := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr76 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtAO clAO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have bH := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr38 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtHO clHO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have bM := xOpS_u126 cfg.P₀.stageTag Lq _ (le64_of_le20S hL20) (hr20 Lq hL20)
    (absD (chainEncB cfg.key cfg.domain hs Lq hL)) rtMO clMO (qa + qROS) hq (RXO Lq cfg d0 s0 A sJ0) hRX
  have kB : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KBO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have kM : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KMO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have kA : prH (KEvO Lq hL20 cfg d0 s0 A sJ0 (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv))
      ≤ bndB (KAO Lq hL20 cfg hs hL hL64 U hbij hK sJ0 hv).toFirstKind qa qROS 56 :=
    bndOutS Lq hL20 cfg hs hL hhf sJ0 d0 _ rfl (l := blocks) (aProj s0 A) qa hP
  have h5 := (prH_or_le _ _).trans (add_le_add kM kA)
  have h4 := (prH_or_le _ _).trans (add_le_add kB h5)
  have h3 := (prH_or_le _ _).trans (add_le_add bM h4)
  have h2 := (prH_or_le _ _).trans (add_le_add bH h3)
  have h1 := (prH_or_le _ _).trans (add_le_add bA h2)
  refine le_trans (prH_mono ?_) h1
  intro G hG
  exact opnOC_mem Lq hL20 cfg hhf hs hL hL64 U hU hbij hK sJ0 hv d0 o0 s0 A hdecO f ops G (hopsO G) hG

end Eps

/-! ## Non-vacuity -/

section NonVac

/-- Premises (failure control): the event's verdict conjunct fails at verdict `256`. Honest: each salted extraction
term evaluates below `1` at `q = 2^64`, and the header-read reader returns the verifier at the header's verdict byte
(`SWOutSdS.vd_clsHdr`) for every header, verdict below `256` and rest. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (256 : ℕ) < 256
  honestAccepts _ := u126 (2 ^ 64) 2 < 1
    ∧ ∀ (F : ℕ → OutcV) (v : ℕ), v < 256 → ∀ (w : ClsHdrW) (r : Dig) (H : HIn → Dig) (t0 : Tr) (rest : List Op),
      vdWout F ((opTrace H t0 (clsHdrOps w r v ++ rest)).take 7) = F v

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), (by omega : ¬ (256 : ℕ) < 256), ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 2 (by norm_num),
    fun F v hv w r H t0 rest => vd_clsHdr H t0 w r v rest 7 (by norm_num) hv F⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OpnOutBS
