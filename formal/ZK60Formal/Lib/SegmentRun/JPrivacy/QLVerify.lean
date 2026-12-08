/-
The shared query-log model of the honest prover, part 41: the receipt verifier `verifyReceiptR lr` by queries.

* **`vStepsOC`**: the hashing steps of `runStepsR lr`, `jBlockSteps` and the stage verifiers by queries, read from the
  public instance's oracle-free fields and the block parameters `Pb k` (never from `V.blocksAt`, whose verifiers carry
  the oracle);
* **`vStepsOC_runs`**: they run as the steps at the instance `vInst lr G V Pb` (`V` with `blocksAt := fun k =>
  blockVerifierR lr (liftH G) … (Pb k) …`), when the three stage checks and the block mask check are the rule's;
* `vPureR`, `vPureB`: the non-hashing steps (oracle-free), equal to `pureR`/`pureB` of the deployed steps at every
  oracle (`pureR_vInst`, `pureB_vInst`);
* **`verifyOC`** (`QLVAcc.acceptOC` at these components, the entry a runtime value) with **`verifyOC_run`**: its run
  is `verifyReceiptR lr (liftH G) (vInst lr G V Pb)` when the entry is `V`'s.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the frame decoder by queries refuses an unscheduled block layout with
no query (the failure control), and its run is then the deployed decoder's refusal.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVComp
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLVerify

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jCfgV2 jCoreOf JParams jSrcAV2 jSrcHV2)
open ZK60.B6b.TowerExec (Role BlockSrc FirstRungP)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open private stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt PureR PureB pureR pureB acceptOC acceptOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLVComp
open ZK60.Lib.SegmentRun.JPrivacy.QLVDec (decodeBlockOC decodeBlockOC_run decodeInOC decodeInOC_run decodeOutOC
  decodeOutOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLVStage (incVerifyOC incVerifyOC_run outcVerifyOC outcVerifyOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskFieldOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (towerVerifyOC towerVerifyOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule maskFieldR pcsAtR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (blockVerifierR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR wireBlockTowerR wireJointTowerR verifyReceiptR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotsLoopOC jcSlotsLoopOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_run)

variable {PublicBlock : Type}

/-! ## 1. The components -/

section Steps

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The frame decoder by queries (`runStepsR`'s `decodeFrame` at the block parameters `Pb k`). -/
def vDecFrameOC (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) : OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)) :=
  if V.layoutOk k = true then
    if hk : k < blocks then
      (decodeBlockOC lo V.maskTag (Pb k).geom true ⟨k, hk⟩ binding start bytes).bind fun x => .ret
        (match x.toOption with
          | some (dec, ending) => some ((jCoreOf dec, some dec.tower), ending)
          | none => none)
    else .ret none
  else .ret none

/-- **The hashing steps of the receipt verifier by queries.** -/
def vStepsOC (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) : StepsOC (Layout PublicBlock) (QB L) Dig where
  pos t := posOC t
  decodeIn b d s := decodeInOC lo V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot b d s
  bindRoot b r t := jOpsOC t (jBindOps (V.stmtDigest b) r)
  decodeFrame k b d s := vDecFrameOC lo V Pb k b d s
  absorbStage k t := jOpsOC t (jStageOps k (V.blockDigest k))
  decodeOut b d s := decodeOutOC lo V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
    OutWire.shield3bOutJointGeo b d s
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
  inC s t := (incVerifyOC lo V.input itag ilr iq ielr ieq V.tokenRoot s t).bind fun x => .ret
    ((x.toOption).map fun r => (r.2, r.1.1, r.1.2, s.bRoot))
  outC s t := (outcVerifyOC lo V.output otag olr oq s t).bind fun x => .ret
    ((x.toOption).map fun r => (r.2, r.1.1, r.1.2))
  joint root wc pf t := jointAttOC lo V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog) t root wc pf

end Steps

/-! ## 2. The instance the verifier by queries runs at -/

section Inst

variable (lr : LeafRule)

/-- `V` with its block verifiers at the oracle `G` and the block parameters `Pb`. -/
def vInst {L : ℕ} (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) :
    PublicInstance PublicBlock :=
  { V with blocksAt := fun k =>
      (blockVerifierR lr (liftH G) V.tags V.blockKey V.nttLog (Pb k) BlockSources.mapShieldClaims) }

/-- The non-hashing run steps (oracle-free). -/
def vPureR (V : PublicInstance PublicBlock) : PureR (Layout PublicBlock) :=
  ⟨Tr.state, V.load, V.passed, V.stageOk, V.inputLayoutOk, V.outputLayoutOk, true, true, fun t => t.key.isSome,
    V.layoutOk, WideExec.projectWide⟩

/-- The non-hashing block steps (oracle-free). -/
def vPureB (Pb : ℕ → BlockParams) : PureB (Layout PublicBlock) :=
  ⟨fun _ => true,
   fun k _ fr => (Pb k).preChecks.toBool && fr.2.isSome && ZK60.J.Blk.legacyEmpty fr.1.aOpen
     && ZK60.J.Blk.legacyEmpty fr.1.hOpen && (pathsDepth "M" (Pb k).maskPath 0 fr.1.maskOpen.columns).toBool && true,
   fun fr => fr.1.aRoot, fun fr => fr.1.hRoot,
   fun k acc => (acc.claims.a, acc.claims.h ++ [(Pb k).logupSumClaim], acc.claims.inp, acc.claims.out),
   fun _ fr => fr.2,
   fun _ ac hc => do
     let (hs, bal) ← ZK60.J.Blk.splitLast hc
     guard (ZK60.J.Blk.balanceOk bal = true)
     let sc ← BlockSources.mapShieldClaims ac hs bal
     pure (sc, ac.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero])⟩

theorem pureR_vInst (H : HIn → Dig) (W : PublicInstance PublicBlock) : pureR (runStepsR lr H W) = vPureR W := rfl

theorem pureB_vInst {L : ℕ} (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) :
    pureB (jBlockSteps (liftH G) (vInst lr G V Pb).blocksAt) = vPureB (PublicBlock := PublicBlock) Pb := by
  unfold pureB jBlockSteps vPureB vInst jSourceClaims
  simp only [QLBlock.bvR_P, QLBlock.bvR_rev2, QLBlock.bvR_tow, QLBlock.bvR_srcEval]

end Inst

/-! ## 3. The components run as the steps -/

section Runs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

theorem vDecFrameOC_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (k : ℕ)
    (bytes : List UInt8) (binding start : Dig) :
    (vDecFrameOC lo V Pb k bytes binding start).run G
      = (runStepsR lr (liftH G) (vInst lr G V Pb)).decodeFrame k bytes binding start := by
  unfold vDecFrameOC runStepsR vInst
  dsimp only
  cases hl : V.layoutOk k with
  | false => rfl
  | true =>
    by_cases hk : k < blocks
    · simp only [hk, ↓reduceDIte, ↓reduceIte, OC.run_bind, decodeBlockOC_run, OC.run, QLBlock.bvR_P,
        QLBlock.bvR_rev2]
      cases LeafRuleRun.decodeInstalledJBlockR lr (liftH G) V.maskTag (Pb k).geom true ⟨k, hk⟩ binding start bytes <;>
        rfl
    · simp only [hk, ↓reduceDIte, ↓reduceIte]
      rfl

/-- **The components run as the steps** at `vInst lr G V Pb`, when the stage checks and the block mask check are the
rule's. -/
theorem vStepsOC_runs (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag)
    (hMi : V.input.maskVerify = maskFieldR lr itag 4)
    (hPi : ∀ H cm root cl o t, V.input.pcsVerify H cm root cl o t = pcsAtR lr itag V.input.lay.logN ilr iq H root
      (match cm with | .a => V.input.lay.aRows | _ => V.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, V.input.epVerify H root cl o t
      = pcsAtR lr itag V.input.pub.epLogN ielr ieq H root V.input.geo.epRows cl o t)
    (hMo : V.output.maskVerify = maskFieldR lr otag 8)
    (hPo : ∀ H cm root cl o t, V.output.pcsVerify H cm root cl o t = pcsAtR lr otag V.output.lay.logN olr oq H root
      (match cm with | .a => V.output.lay.aRows | _ => V.output.lay.hRows) cl o t)
    (hMb : ∀ k, (Pb k).maskVerify = maskFieldR lr btag 23) :
    RunsAt G (runStepsR lr (liftH G) (vInst lr G V Pb)) (jBlockSteps (liftH G) (vInst lr G V Pb).blocksAt)
      (stageSteps (liftH G) (vInst lr G V Pb)) (wireBlockTowerR lr (liftH G) (vInst lr G V Pb))
      (wireJointTowerR lr (liftH G) (vInst lr G V Pb))
      (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag) where
  pos t := posOC_run G t
  decodeIn b d s := decodeInOC_run lo G _ _ _ _ _ _
  bindRoot b r t := by
    show (jOpsOC t _).run G = _
    rw [jOpsOC_run]
    exact (jBindRootC_ops _ _ _ _ _).symm
  decodeFrame k b d s := vDecFrameOC_run lo G V Pb k b d s
  absorbStage k t := by
    show (jOpsOC t _).run G = _
    rw [jOpsOC_run]
    exact (jStageAbsC_ops _ _ _ _).symm
  decodeOut b d s := decodeOutOC_run lo G _ _ _ _ _ _
  absorbA k fr t := absSrcOC_run G _ _ _ _
  absorbM fr t := absMOC_run G _ _
  challenges t := chalOC_run G t
  absorbH k fr t := absSrcOC_run G _ _ _ _
  slots k blk fr ch t := by
    show ((jcSlotsLoopOC (Pb k) k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t).bind _).run G = _
    rw [OC.run_bind, jcSlotsLoopOC_run]
    rfl
  maskVerify k fr acc t := by
    by_cases hn : (acc.fs ++ acc.hostFs).length = (Pb k).nFunctionals
    · have e1 : (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t
          = (maskFieldOC lo btag 23 fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).bind
              fun x => .ret x.toOption := if_pos hn
      have e2 : (jBlockSteps (liftH G) (vInst lr G V Pb).blocksAt).maskVerify k fr acc t
          = ((Pb k).maskVerify (liftH G) fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).toOption := if_pos hn
      rw [e1, e2, OC.run_bind, maskFieldOC_run, hMb k]
      rfl
    · have e1 : (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag).maskVerify k fr acc t = .ret none :=
        if_neg hn
      have e2 : (jBlockSteps (liftH G) (vInst lr G V Pb).blocksAt).maskVerify k fr acc t = none := if_neg hn
      rw [e1, e2]
      rfl
  tower a h sc pf t := by
    obtain ⟨src, va, vh⟩ := sc
    show (towerVerifyOC lo _ _ _ src t a h va vh pf).run G = _
    rw [towerVerifyOC_run]
    unfold wireBlockTowerR
    rw [jBlockTowerR_verify]
    rfl
  inC s t := by
    show ((incVerifyOC lo V.input itag ilr iq ielr ieq V.tokenRoot s t).bind _).run G = _
    rw [OC.run_bind, incVerifyOC_run lo G V.input itag ilr iq ielr ieq hMi hPi hEi]
    rfl
  outC s t := by
    show ((outcVerifyOC lo V.output otag olr oq s t).bind _).run G = _
    rw [OC.run_bind, outcVerifyOC_run lo G V.output otag olr oq hMo hPo]
    rfl
  joint root wc pf t := jointAttOC_run lo G _ _ _ _ _ _

end Runs

/-! ## 4. The receipt verifier by queries -/

section Verify

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`verifyReceiptR lr` by queries** at the instance `V` (its entry a value) and the block parameters `Pb`. -/
def verifyOC (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag) (ilr iq ielr ieq : ℕ)
    (otag : MTag) (olr oq : ℕ) (btag : MTag) (frames : List (List UInt8)) : OC (QB L) Dig (Option Unit) :=
  acceptOC (vPureR V) (vPureB Pb) (vStepsOC lo V Pb itag ilr iq ielr ieq otag olr oq btag) V.entry blocks frames

/-- **The receipt verifier by queries runs as `verifyReceiptR lr`** at `vInst lr G V Pb`. -/
theorem verifyOC_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (itag : MTag)
    (ilr iq ielr ieq : ℕ) (otag : MTag) (olr oq : ℕ) (btag : MTag)
    (hMi : V.input.maskVerify = maskFieldR lr itag 4)
    (hPi : ∀ H cm root cl o t, V.input.pcsVerify H cm root cl o t = pcsAtR lr itag V.input.lay.logN ilr iq H root
      (match cm with | .a => V.input.lay.aRows | _ => V.input.lay.hRows) cl o t)
    (hEi : ∀ H root cl o t, V.input.epVerify H root cl o t
      = pcsAtR lr itag V.input.pub.epLogN ielr ieq H root V.input.geo.epRows cl o t)
    (hMo : V.output.maskVerify = maskFieldR lr otag 8)
    (hPo : ∀ H cm root cl o t, V.output.pcsVerify H cm root cl o t = pcsAtR lr otag V.output.lay.logN olr oq H root
      (match cm with | .a => V.output.lay.aRows | _ => V.output.lay.hRows) cl o t)
    (hMb : ∀ k, (Pb k).maskVerify = maskFieldR lr btag 23) (frames : List (List UInt8)) :
    (verifyOC lo V Pb itag ilr iq ielr ieq otag olr oq btag frames).run G
      = verifyReceiptR lr (liftH G) (vInst lr G V Pb) frames := by
  have hR : vPureR V = pureR (runStepsR lr (liftH G) (vInst lr G V Pb)) := rfl
  rw [verifyOC, verifyReceiptR, hR, ← pureB_vInst lr G V Pb]
  exact acceptOC_run _ G (vStepsOC_runs lo G V Pb itag ilr iq ielr ieq otag olr oq btag hMi hPi hEi hMo hPo hMb) _ _ _

end Verify

/-! ## 5. Non-vacuity -/

section NonVac

/-- **Failure control.** The frame decoder by queries refuses block index `blocks` (past the schedule) with no query,
whatever the instance. -/
theorem ncDecFrame_past (V : PublicInstance PublicBlock) (Pb : ℕ → BlockParams) (bytes : List UInt8) (b s : Dig) :
    vDecFrameOC (L := 64) lrV2OC V Pb blocks bytes b s = .ret none := by
  unfold vDecFrameOC
  split
  · simp only [Nat.lt_irrefl, ↓reduceDIte]
  · rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises k := k = blocks
  honestAccepts k := ∀ (V : PublicInstance Unit) (Pb : ℕ → BlockParams) (bytes : List UInt8) (b s : Dig),
    vDecFrameOC (L := 64) lrV2OC V Pb k bytes b s = .ret none ∧
    (vDecFrameOC (L := 64) lrV2OC V Pb k bytes b s).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨blocks, rfl, fun V Pb bytes b s => ⟨ncDecFrame_past V Pb bytes b s, by rw [ncDecFrame_past]; trivial⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLVerify
