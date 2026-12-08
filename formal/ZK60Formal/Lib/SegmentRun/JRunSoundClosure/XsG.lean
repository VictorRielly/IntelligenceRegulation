/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane: **the hashing steps by queries at the adapted
records** (`SigAd.SigJ`), generic in the public instance (the twin of `QLVerify.vStepsOC` / `vStepsOC_runs` /
`QLVerifyC.vBoundedBy` at the records `FamLJ.iRL`, `RelInst.iB`, `RelInst.iI`, `FamLJ.iBTL`, `FamLJ.iJTL`).

* **`XJ lo V Pb …`**: the components by queries at the instance `V` and the block parameters `Pb`: the shaped IN-C
  decoder `InNdSJ.decInJS`, the frame decoder `QLVerify.vDecFrameOC`, OUT-C's decoder with the attachment handed on as
  bytes, IN-C on the shaped segment, the joint tower decoding the attachment's bytes first (`jointJ`, as
  `SigAd.adaptJT`); the other components are `QLVerify.vStepsOC`'s;
* **`XJ_runs`**: they run as the adapted rule-`lr` records at every oracle, when the block verifiers' parameters are
  `Pb` (`hPb`), their revision is `2` and their source shapes are `jSrcAV2` / `jSrcHV2`, and the stage and block mask
  checks are the rule's (`QLVerify.vStepsOC_runs`'s `hMi`, `hPi`, `hEi`, `hMo`, `hPo`, `hMb`);
* **`cJ`** (the components' budgets, `QLVerifyC.vCosts` retyped: IN-C's shape is the segment type's, so `PIn` is
  `True`) and **`XJ_bounded`**: the components keep `cJ`, given the IN-C decoder's budget `hdB`, `V.input = Vi`
  (`hVi`) and the block verifiers' source evaluator (`hsE`);
* `jInSeg_slots`: a shaped IN-C segment has the stage geometry's slot count.

No premise carries a conclusion: every hypothesis is a field equation of the instance or a component's budget.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the joint step refuses the empty attachment with no query (the failure
control), and the generic budget's position cost is `2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVerifyC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTopB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RelInst
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.XsG

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jCfgV2 jSrcAV2 jSrcHV2)
open ZK60.B6b.TowerExec (BlockSrc JointGeo decodeJoint SiteJ)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt Costs BoundedBy pureR pureB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVComp
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (decodeOutOC decodeOutOC_run decodeOutOC_bounded opsB outGrpB decBlkB
  decodeBlockOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC incVerifyOC_run incVerifyOC_bounded incVB outcVerifyOC
  outcVerifyOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStageB (outcVerifyOC_bounded outcVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run maskFieldOC_bounded maskVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC towerVerifyOC_run towerVerifyOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockC (nT towerVBn towerVB_eq)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (jointVB)
open ZK60.Lib.SegmentRun.JPrivacy.QLDriveB (bindJB_projected jointVBn)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerify (vDecFrameOC vPureB)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyB (vDecFrameOC_slots)
open ZK60.Lib.SegmentRun.JPrivacy.QLVerifyC (nSlotsG vDecFrameOC_bounded vSourceClaims_len decodeOutOC_slots)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR wireBlockTowerR wireJointTowerR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC jcSlotsLoopOC_run jcSlotsLoopOC_bounded jcSlotsB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn adaptJT adaptJT_verify)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InNdSJ (decInJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (iRL_pos iRL_decodeIn)

/-! ## 1. The components by queries -/

section Steps

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **The joint tower on bytes by queries**: decode the attachment from the bytes, then `QLVComp.jointAttOC`; an
undecodable attachment is refused with no query. -/
def jointJ (V : PublicInstance PB) (outer : Tr) (root : Dig) (wc : List SiteJ) (pf : List UInt8) :
    OC (QB L) Dig (Option Tr) :=
  match decodeJoint OutWire.shield3bOutJointGeo pf with
  | some (f, tl) =>
    jointAttOC lo V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog) outer root wc ⟨pf, f, tl⟩
  | none => .ret none

/-- **THE HASHING STEPS BY QUERIES AT THE ADAPTED RECORDS** (instance `V`, block parameters `Pb`, the stage and block
PCS parameters). -/
noncomputable def XJ (V : PublicInstance PB) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ) (otag : MTag)
    (olr oq : ℕ) (btag : MTag) : StepsOC (SigJ PB Vi p) (QB L) Dig where
  pos t := posOC t
  decodeIn b d s := decInJS lo Vi p V.maskTag (gIn V) V.tokenRoot b d s
  bindRoot b r t := jOpsOC t (jBindOps (V.stmtDigest b) r)
  decodeFrame k b d s := vDecFrameOC lo V Pb k b d s
  absorbStage k t := jOpsOC t (jStageOps k (V.blockDigest k))
  decodeOut b d s := (decodeOutOC lo V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
    OutWire.shield3bOutJointGeo b d s).bind fun o => .ret (o.map fun r => (r.1, r.2.1.bytes, r.2.2))
  absorbA _ fr t := absSrcOC labA fr.1.aRoot jSrcAV2 t
  absorbM fr t := absMOC fr.1.maskRoot t
  challenges t := chalOC t
  absorbH _ fr t := absSrcOC labH fr.1.hRoot jSrcHV2 t
  slots k _ fr ch t := (jcSlotsLoopOC (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind fun x => .ret
    (match x with
      | .ok (_, acc, ios, t') => some (t', ios, acc)
      | .error _ => none)
  maskVerify k fr acc t :=
    if (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals then
      (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).bind fun x => .ret x.toOption
    else .ret none
  tower a h sc pf t := towerVerifyOC lo V.tags (TowerBackend.blockFirstGeometry V.blockKey V.nttLog)
    (jCfgV2 V.blockKey V.nttLog) sc.1 t a h sc.2.1 sc.2.2 pf
  inC s t := (incVerifyOC lo V.input itag ilr iq ielr ieq V.tokenRoot s.1 t).bind fun x => .ret
    ((x.toOption).map fun r => (r.2, r.1.1, r.1.2, s.1.bRoot))
  outC s t := (outcVerifyOC lo V.output otag olr oq s t).bind fun x => .ret
    ((x.toOption).map fun r => (r.2, r.1.1, r.1.2))
  joint root wc pf t := jointJ lo V t root wc pf

end Steps

/-! ## 2. The components run as the adapted records -/

section Runs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **The frame decoder by queries runs as the rule-`lr` record's**, when the block verifiers' parameters are `Pb`
and their revision is `2`. -/
theorem vDecFrameOC_runV (G : QB L → Dig) (V : PublicInstance PB) (Pb : ℕ → BlockParams)
    (hPb : ∀ k, (V.blocksAt k).P = Pb k) (hrev : ∀ k, (V.blocksAt k).revision2 = true) (k : ℕ)
    (bytes : List UInt8) (binding start : Dig) :
    (vDecFrameOC lo V Pb k bytes binding start).run G = (runStepsR lr (liftH G) V).decodeFrame k bytes binding start := by
  unfold vDecFrameOC runStepsR
  dsimp only
  cases hl : V.layoutOk k with
  | false => rfl
  | true =>
    by_cases hk : k < blocks
    · simp only [hk, ↓reduceDIte, ↓reduceIte, OC.run_bind, decodeBlockOC_run, OC.run, hPb k, hrev k]
      cases ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun.decodeInstalledJBlockR lr (liftH G) V.maskTag (Pb k).geom true ⟨k, hk⟩ binding start bytes <;>
        rfl
    · simp only [hk, ↓reduceDIte, ↓reduceIte]
      rfl

/-- **The joint tower on bytes by queries runs as the adapted rule-`lr` joint tower.** -/
theorem jointJ_run (G : QB L → Dig) (V : PublicInstance PB) (outer : Tr) (root : Dig) (wc : List SiteJ)
    (pf : List UInt8) :
    (jointJ lo V outer root wc pf).run G
      = ZK60.B6b.jointVerify (adaptJT OutWire.shield3bOutJointGeo (wireJointTowerR lr (liftH G) V)) root wc pf
          outer := by
  unfold jointJ
  cases hd : decodeJoint OutWire.shield3bOutJointGeo pf with
  | none =>
    unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify adaptJT
    dsimp only
    rw [hd]
    cases (wireJointTowerR lr (liftH G) V).bind outer root wc <;> rfl
  | some ft =>
    obtain ⟨f, tl⟩ := ft
    dsimp only
    rw [jointAttOC_run, adaptJT_verify OutWire.shield3bOutJointGeo _ root wc ⟨pf, f, tl⟩ outer hd]
    rfl

/-- **THE COMPONENTS RUN AS THE ADAPTED RULE-`lr` RECORDS** at every oracle `G`. -/
theorem XJ_runs (G : QB L → Dig) (V : PublicInstance PB) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag)
    (hPb : ∀ k, (V.blocksAt k).P = Pb k) (hrev : ∀ k, (V.blocksAt k).revision2 = true)
    (hsA : ∀ k, (V.blocksAt k).srcA = jSrcAV2) (hsH : ∀ k, (V.blocksAt k).srcH = jSrcHV2)
    (hMi : V.input.maskVerify = maskFieldR lr itag 4)
    (hPi : ∀ H cm root cl o t, V.input.pcsVerify H cm root cl o t = pcsAtR lr itag V.input.lay.logN ilr iq H root
      (match cm with | .a => V.input.lay.aRows | _ => V.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, V.input.epVerify H root cl o t
      = pcsAtR lr itag V.input.pub.epLogN ielr ieq H root V.input.geo.epRows cl o t)
    (hMo : V.output.maskVerify = maskFieldR lr otag 8)
    (hPo : ∀ H cm root cl o t, V.output.pcsVerify H cm root cl o t = pcsAtR lr otag V.output.lay.logN olr oq H root
      (match cm with | .a => V.output.lay.aRows | _ => V.output.lay.hRows) cl o t)
    (hMb : ∀ k, (Pb k).maskVerify = maskFieldR lr btag 23) :
    RunsAt G (iRL lr V Ic G) (iB (Vi := Vi) (p := p) V G) (iI (Vi := Vi) (p := p) V G)
      (iBTL (Vi := Vi) (p := p) lr V G) (iJTL (Vi := Vi) (p := p) lr V G)
      (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag) where
  pos t := (iRL_pos V Ic G t).symm
  decodeIn b d s := (iRL_decodeIn lo V Ic G b d s).symm
  bindRoot b r t := by
    show (jOpsOC t _).run G = _
    rw [jOpsOC_run]
    exact (jBindRootC_ops _ _ _ _ _).symm
  decodeFrame k b d s := vDecFrameOC_runV lo G V Pb hPb hrev k b d s
  absorbStage k t := by
    show (jOpsOC t _).run G = _
    rw [jOpsOC_run]
    exact (jStageAbsC_ops _ _ _ _).symm
  decodeOut b d s := by
    show ((decodeOutOC lo V.maskTag _ _ b d s).bind _).run G = _
    rw [OC.run_bind, decodeOutOC_run]
    rfl
  absorbA k fr t := by
    show (absSrcOC labA fr.1.aRoot jSrcAV2 t).run G = some (ZK60.J.Blk.absorbSource (liftH G) t labA fr.1.aRoot (V.blocksAt k).srcA)
    rw [absSrcOC_run, hsA k]
  absorbM fr t := absMOC_run G _ _
  challenges t := chalOC_run G t
  absorbH k fr t := by
    show (absSrcOC labH fr.1.hRoot jSrcHV2 t).run G = some (ZK60.J.Blk.absorbSource (liftH G) t labH fr.1.hRoot (V.blocksAt k).srcH)
    rw [absSrcOC_run, hsH k]
  slots k blk fr ch t := by
    show ((jcSlotsLoopOC (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind _).run G = _
    rw [OC.run_bind, jcSlotsLoopOC_run, ← hPb k]
    rfl
  maskVerify k fr acc t := by
    by_cases hn : (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals
    · have e1 : (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).bind
              fun x => .ret x.toOption := if_pos hn
      have hn' : (acc.fs ++ acc.hostFs).length = (V.blocksAt k).P.nFunctionals := by rw [hPb k]; exact hn
      have e2 : (iB (Vi := Vi) (p := p) V G).maskVerify k fr acc t
          = ((V.blocksAt k).P.maskVerify (liftH G) fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).toOption :=
        if_pos hn'
      rw [e1, e2, OC.run_bind, maskFieldOC_run, hPb k, hMb k]
      rfl
    · have e1 : (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = .ret none := if_neg hn
      have hn' : ¬ (acc.fs ++ acc.hostFs).length = (V.blocksAt k).P.nFunctionals := by rw [hPb k]; exact hn
      have e2 : (iB (Vi := Vi) (p := p) V G).maskVerify k fr acc t = none := if_neg hn'
      rw [e1, e2]
      rfl
  tower a h sc pf t := by
    obtain ⟨src, va, vh⟩ := sc
    show (towerVerifyOC lo _ _ _ src t a h va vh pf).run G
      = ZK60.B6b.towerVerify (wireBlockTowerR lr (liftH G) V) a h (src, va, vh) pf t
    rw [towerVerifyOC_run]
    unfold wireBlockTowerR
    rw [jBlockTowerR_verify]
    rfl
  inC s t := by
    show ((incVerifyOC lo V.input itag ilr iq ielr ieq V.tokenRoot s.1 t).bind _).run G = _
    rw [OC.run_bind, incVerifyOC_run lo G V.input itag ilr iq ielr ieq hMi hPi hEi]
    rfl
  outC s t := by
    show ((outcVerifyOC lo V.output otag olr oq s t).bind _).run G = _
    rw [OC.run_bind, outcVerifyOC_run lo G V.output otag olr oq hMo hPo]
    rfl
  joint root wc pf t := jointJ_run lo G V t root wc pf

end Runs

/-! ## 3. The budgets -/

section Budget

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **A shaped IN-C segment has the stage geometry's slot count.** -/
theorem jInSeg_slots (d : JInSeg Vi p) : d.1.core.slots.length = nSlotsG (InWire.jInStageGeom Vi) := by
  have h1 : d.1.core.slots.length = Vi.geom.slots.length := d.2.1.1
  show _ = (Vi.geom.slots.zip Vi.geom.terms).length
  rw [List.length_zip, h1, ← ZK60.ProtocolClassify.rc_incGeom_gt Vi, Nat.min_self]

/-- **The components' budgets at the adapted records** (`QLVerifyC.vCosts` retyped; the IN-C decoder's budget `dB`;
the stage inputs `Vin`, `Vout`, the block parameters `Pb`, the tower keys `bk`, `jk` and NTT log `nl`). -/
def cJ (bd : ℕ) (Vin : IncV) (Vout : OutcV) (Pb : ℕ → BlockParams) (bk : Dig) (nl : ℕ) (jk : Dig) (dB : ℕ)
    (ilr iq ielr ieq olr oq : ℕ) : Costs (SigJ PB Vi p) where
  pos := 2
  decIn := dB
  bindRoot := 2
  inC := incVB bd Vin (nSlotsG (InWire.jInStageGeom Vin)) ilr iq ielr ieq + 0
  frame k := decBlkB bd (Pb k).geom + 0
  stage _ := 2
  absA _ := 6 + 0
  absM _ := 1
  chal _ := 1 + (1 + (1 + 0))
  absH _ := 6 + 0
  slots k := jcSlotsB (Pb k) 0 (Pb k).geom.slots.length + 0
  mask _ := maskVB bd 23 + 0 + 0
  tower _ := towerVBn bd (TowerBackend.blockFirstGeometry bk nl) (jCfgV2 bk nl) nT
  decOut := opsB (outGrpB bd (OutWire.jOutStageGeom Vout.pub Vout.geo.bLogN Vout.blk)) 0 3 + 0 + 0
  outC := outcVB bd Vout (nSlotsG (OutWire.jOutStageGeom Vout.pub Vout.geo.bLogN Vout.blk)) olr oq + 0
  joint := jointVBn bd (InstalledProducer.attachmentCfg jk nl) sites
  PIn _ := True
  POut s := s.core.slots.length = nSlotsG (OutWire.jOutStageGeom Vout.pub Vout.geo.bLogN Vout.blk)
  PF k fr := fr.1.slots.length = (Pb k).geom.slots.length

/-- **THE COMPONENTS KEEP `cJ`** at the oracle-free parts of the adapted records (at any oracle `G0`). -/
theorem XJ_bounded (G0 : QB L → Dig) (V : PublicInstance PB)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag) (dB : ℕ)
    (hdB : ∀ b d s, (decInJS lo Vi p V.maskTag (gIn V) V.tokenRoot b d s).Bounded dB)
    (hVi : V.input = Vi) (hsE : ∀ k, (V.blocksAt k).srcEval = BlockSources.mapShieldClaims) :
    BoundedBy (pureR (iRL lr V Ic G0)) (pureB (iB (Vi := Vi) (p := p) V G0))
      (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag)
      (cJ (Vi := Vi) (p := p) lo.bd V.input V.output Pb V.blockKey V.nttLog V.jointKey dB ilr iq ielr ieq olr oq) where
  pos t := posOC_bounded t
  decodeIn b d s := hdB b d s
  decodeInP b d s := allRet_mono (fun _ _ _ _ => trivial) (allRet_true _)
  bindRoot b r t := jOpsOC_bounded _ _ 2 le_rfl
  inC s t _ := by
    have hs : s.1.core.slots.length = nSlotsG (InWire.jInStageGeom V.input) := by
      rw [hVi]; exact jInSeg_slots s
    exact OC.Bounded.bind (incVerifyOC_bounded lo V.input itag ilr iq ielr ieq V.tokenRoot s.1 t _ hs) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0
  decodeFrame k b d s := vDecFrameOC_bounded lo V Pb k b d s
  decodeFrameP k b d s := vDecFrameOC_slots lo V Pb k b d s
  absorbStage k t := jOpsOC_bounded _ _ 2 le_rfl
  absorbA k fr t := absSrcOC_bounded _ _ _ _
  absorbM k fr t := absMOC_bounded _ _
  challenges k t := chalOC_bounded t
  absorbH k fr t := absSrcOC_bounded _ _ _ _
  slots k blk fr ch t hF := by
    show ((jcSlotsLoopOC (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind _).Bounded _
    refine OC.Bounded.bind ((jcSlotsLoopOC_bounded (Pb k) k _ _ _ _ _ _ _ _ _).mono (le_of_eq ?_)) fun _ =>
      ret_bounded (I := QB L) (O := Dig) _ 0
    rw [hF]
  maskVerify k fr acc t := by
    by_cases hn : (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals
    · have e1 : (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).bind
              fun x => .ret x.toOption := if_pos hn
      rw [e1]
      exact OC.Bounded.bind (maskFieldOC_bounded lo _ _ _ _ _ _) fun _ => ret_bounded (I := QB L) (O := Dig) _ 0
    · have e1 : (XJ lo (Vi := Vi) (p := p) V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = .ret none := if_neg hn
      rw [e1]
      trivial
  tower k ac hc sc hsc a h pf t := by
    obtain ⟨src, va, vh⟩ := sc
    have hsc' : (vPureB (PublicBlock := PB) Pb).sourceClaims k ac hc = some (src, va, vh) := by
      have e : (pureB (iB (Vi := Vi) (p := p) V G0)).sourceClaims k ac hc
          = jSourceClaims (V.blocksAt k) ac hc := rfl
      rw [e] at hsc
      unfold jSourceClaims at hsc
      rw [hsE k] at hsc
      exact hsc
    refine (towerVerifyOC_bounded lo _ _ _ src t a h va vh pf).mono (le_of_eq ?_)
    show _ = towerVBn lo.bd (TowerBackend.blockFirstGeometry V.blockKey V.nttLog) (jCfgV2 V.blockKey V.nttLog) nT
    rw [towerVB_eq, show va.length + vh.length = nT from vSourceClaims_len Pb k ac hc _ hsc']
  decodeOut b d s := OC.Bounded.bind (decodeOutOC_bounded lo _ _ _ _ _ _) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0
  decodeOutP b d s := by
    refine allRet_bind (decodeOutOC_slots lo _ _ _ _ _ _) fun r hr => allRet_ret fun v hv => ?_
    cases r with
    | none => cases hv
    | some r' =>
      cases hv
      exact hr r' rfl
  outC s t hs := OC.Bounded.bind (outcVerifyOC_bounded lo V.output otag olr oq s t _ hs) fun _ =>
    ret_bounded (I := QB L) (O := Dig) _ 0
  joint c c' wc _ hwc root pf t := by
    show (jointJ lo V t root wc pf).Bounded _
    unfold jointJ
    split
    · refine (jointAttOC_bounded lo _ _ t root wc _).mono (le_of_eq ?_)
      show jointVB lo.bd _ wc = jointVBn lo.bd _ sites
      unfold jointVB jointVBn
      rw [bindJB_projected c' wc hwc]
    · trivial

end Budget

/-! ## Non-vacuity -/

section NonVac

/-- **Failure control**: the joint step refuses the empty attachment with no query. -/
theorem jointJ_empty {PB : Type} (V : PublicInstance PB) (outer : Tr) (root : Dig) (wc : List SiteJ) :
    jointJ (lrV2OC (L := 64)) V outer root wc [] = .ret none := by
  have hd : decodeJoint OutWire.shield3bOutJointGeo [] = none := by
    unfold decodeJoint
    simp only [List.length_nil, SigAd.jw_ne0.symm, ↓reduceIte]
  unfold jointJ
  rw [hd]

/-- Honest: the generic budget's position cost is `2` at every instance; control: the empty attachment is refused. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := (cJ (PB := Unit) (Vi := ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cIncV) (p := default) 1
      ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cIncV ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cOutcV (fun _ => ZK60.Lib.SegmentRun.JPrivacy.QLTopB.cBlkP)
      zeroDig 21 zeroDig 0 2 256 3 256 2 256).pos = n
    ∧ ∀ (V : PublicInstance Unit) (outer : Tr) (root : Dig) (wc : List SiteJ),
      jointJ (lrV2OC (L := 64)) V outer root wc [] = .ret none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, rfl, fun V outer root wc => jointJ_empty V outer root wc⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.XsG
