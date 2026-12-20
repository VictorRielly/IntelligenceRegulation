import SlotEndpointStages
import ZK60Formal.Lib.SegmentRun.JPrivacy.DeployedV2V

set_option autoImplicit false

namespace SlotVerify.Endpoint.Receipt

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Blk (JParams jBlockSlots jBga jHdr jSlotStep jSlotsLoop routeCheck routeOk selected)
open ZK60.J.Run (jBlockSteps jStRoute jStSlotStep)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance Layout)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 jPkR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR verifyReceiptR verifyReceiptHR wireBlockTowerR wireJointTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jPkR_cov)
open SlotVerify.Endpoint.Prover (OnlyRouted)
open SlotVerify.Endpoint.Stages (widthInc widthOutc in_stage_width out_stage_width stage_slot_width)
open private stageSteps from ZK60Formal.Lib.SegmentRun.JHonest.WireVerify

theorem out_layout_width (O : OutcPub) (a b : Nat) (d : Dim) :
    OutWire.jOutStageGeom O a d = OutWire.jOutStageGeom O b d := rfl

theorem in_layout_width (V : IncV) (w : Nat) :
    InWire.jInStageGeom (widthInc V w) = InWire.jInStageGeom V := rfl

private theorem route_success_stage (H : HIn → Dig) (P : BlockParams) (k s : Nat)
    (hist : Hist) (t : Tr) (u : Unit) (h : routeCheck H P k s hist t = .ok u) :
    jStRoute H P (selected k s) s hist t = .ok u := by
  unfold routeCheck at h
  unfold jStRoute
  cases sl : selected k s with
  | none => cases u; rfl
  | some lane =>
    rw [sl] at h
    cases hd : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
    | error e => simp [hd] at h
    | ok df =>
      by_cases pass : routeOk lane df.tabs = true
      · simp only [pass, ↓reduceIte]
      · simp [hd, pass] at h

theorem block_slot_width (H : HIn → Dig) (P : BlockParams) (width k s : Nat)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (routed : ∀ draws df, P.define s hist draws = .ok df → OnlyRouted (selected k s) df.tabs) :
    jSlotStep H (atLog P width) k s hist sp acc t = jSlotStep H P k s hist sp acc t := by
  have eqRoute : routeCheck H (atLog P width) k s hist t = routeCheck H P k s hist t := rfl
  cases route : routeCheck H P k s hist t with
  | error e => simp only [jSlotStep, eqRoute, route, bind, Except.bind]
  | ok u =>
    have staged := route_success_stage H P k s hist t u route
    have sameStaged : jStRoute H (atLog P width) (selected k s) s hist t =
        jStRoute H P (selected k s) s hist t := rfl
    have same := stage_slot_width H P width (selected k s) s hist sp acc t routed
    simpa only [jStSlotStep, sameStaged, staged, jSlotStep, eqRoute, route, bind, Except.bind] using same

theorem block_loop_width (H : HIn → Dig) (P : BlockParams) (width k : Nat)
    (routed : routesEveryDefinition P k) (b g a : Fp2) (rs : List SlotRec) (s : Nat)
    (proofs : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr) :
    jSlotsLoop H (atLog P width) k b g a rs s proofs acc ios t =
      jSlotsLoop H P k b g a rs s proofs acc ios t := by
  induction proofs generalizing rs s acc ios t with
  | nil => rfl
  | cons sp rest ih =>
    simp only [jSlotsLoop, block_slot_width H P width k s (histOf b g a rs) sp acc t
      (fun d df h p hm ln hl => routed s _ d df h (.priv p) hm ln hl)]
    split
    · rfl
    · exact ih _ _ _ _ _

def widthBlock {SrcC FP : Type} (J : JParams SrcC FP) (w : Nat) : JParams SrcC FP :=
  { J with P := atLog J.P w }

theorem width_blockSlots {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP) (width k : Nat)
    (routed : routesEveryDefinition J.P k) (core : Core) (t : Tr) :
    jBlockSlots H (widthBlock J width) k core t = jBlockSlots H J k core t := by
  have bga : jBga H (widthBlock J width) core t = jBga H J core t := rfl
  have header : jHdr H (widthBlock J width) core t = jHdr H J core t := rfl
  unfold jBlockSlots
  rw [bga, header]
  simp only [widthBlock, block_loop_width H J.P width k routed]

/-- The receipt reader enters the block loop only at valid block indices. -/
def widthInstance {PB : Type} (V : PublicInstance PB) (width : Nat) : PublicInstance PB :=
  { V with
    input := widthInc V.input width
    output := widthOutc V.output width
    blocksAt := fun k => if k < blocks then widthBlock (V.blocksAt k) width else V.blocksAt k }

private theorem widthRunSteps {PB : Type} (lr : LeafRule) (H : HIn → Dig)
    (V : PublicInstance PB) (width : Nat) : runStepsR lr H (widthInstance V width) = runStepsR lr H V := by
  have geometry (k : Nat) : ((widthInstance V width).blocksAt k).P.geom = (V.blocksAt k).P.geom := by
    simp only [widthInstance]
    split <;> rfl
  have revision (k : Nat) : ((widthInstance V width).blocksAt k).revision2 = (V.blocksAt k).revision2 := by
    simp only [widthInstance]
    split <;> rfl
  unfold runStepsR
  simp only [geometry, revision]
  rfl

private theorem widthStageSteps {PB : Type} (H : HIn → Dig) (V : PublicInstance PB) (width : Nat) :
    stageSteps H (widthInstance V width) = stageSteps H V := by
  unfold stageSteps
  simp only [widthInstance, in_stage_width, out_stage_width]

private theorem widthBlockSteps {PB : Type} (H : HIn → Dig) (V : PublicInstance PB) (width : Nat)
    (routed : ∀ k < blocks, routesEveryDefinition (V.blocksAt k).P k) :
    (jBlockSteps H (widthInstance V width).blocksAt : BlockSteps (Layout PB)) =
      jBlockSteps H V.blocksAt := by
  have param (k : Nat) :
      (widthInstance V width).blocksAt k =
        if k < blocks then widthBlock (V.blocksAt k) width else V.blocksAt k := rfl
  have slots (k : Nat) (b g a : Fp2) (sp : List SlotProof) (t : Tr) :
      jSlotsLoop H ((widthInstance V width).blocksAt k).P k b g a [] 0 sp {} [] t =
        jSlotsLoop H (V.blocksAt k).P k b g a [] 0 sp {} [] t := by
    rw [param]
    by_cases hk : k < blocks
    · rw [ite_eq_left hk]
      exact block_loop_width H (V.blocksAt k).P width k (routed k hk) b g a [] 0 sp {} [] t
    · rw [ite_eq_right hk]
  unfold jBlockSteps
  simp only [slots]
  congr 1 <;> (funext k; rw [param]; split <;> rfl)

theorem receipt_width {PB : Type} (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB)
    (width : Nat) (routed : ∀ k < blocks, routesEveryDefinition (V.blocksAt k).P k) (frames : List (List UInt8)) :
    verifyReceiptR lr H (widthInstance V width) frames = verifyReceiptR lr H V frames := by
  unfold verifyReceiptR
  rw [widthRunSteps, widthStageSteps, widthBlockSteps H V width routed]
  rfl

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2V (entryAtV)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (withEntry)

private theorem deployedRoutes {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (stmt : ClsStmt Hdr) :
    ∀ k < blocks, routesEveryDefinition ((cfg.pubAt stmt).blocksAt k).P k := by
  intro k hk
  have same : ((cfg.pubAt stmt).blocksAt k).P =
      jPkR lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut cfg.P₀.checkOpening cfg.P₀.statement k := rfl
  obtain ⟨lay, pub, hp⟩ := jPkR_cov lrV2 cfg.P₀.stageTag cfg.P₀.ioIn cfg.P₀.ioOut
    cfg.P₀.checkOpening cfg.P₀.statement k
  apply routed_program _ ⟨k, hk⟩ lay.cnA lay.cnM cfg.P₀.ioIn cfg.P₀.ioOut
  rw [same, hp]
  rfl

theorem deployed_receipt_width {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}
    (cfg : JDeployedConfigS Hdr PB Θ R) (stmt : ClsStmt Hdr) (H : HIn → Dig) (width : Nat)
    (frames : List (List UInt8)) :
    verifyReceiptHR lrV2 H (widthInstance (cfg.pubAt stmt) width)
        (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames =
      verifyReceiptHR lrV2 H (cfg.pubAt stmt)
        (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw stmt) frames := by
  let V := withEntry (cfg.pubAt stmt) (entryAtV cfg.baseEntry cfg.domain cfg.key cfg.hw stmt H)
  change verifyReceiptR lrV2 H (widthInstance V width) frames = verifyReceiptR lrV2 H V frames
  exact receipt_width lrV2 H V width (deployedRoutes cfg stmt) frames

end SlotVerify.Endpoint.Receipt

#print axioms SlotVerify.Endpoint.Receipt.receipt_width
#print axioms SlotVerify.Endpoint.Receipt.deployed_receipt_width
