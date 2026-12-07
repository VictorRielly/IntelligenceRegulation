/-
Model correction to the leaf-generic spine S (coordinator ruling after the privacy-b1 finding): **the block prover
refuses when the block LogUp `α` hits a table value.**

The deployed block prover inverts every table entry's denominator `α − tv[i]` and refuses (`ZERO_DENOMINATOR`) when any
is zero (`hashline/src/private_block/protocol.rs`, `table_helper` and `range_table_helper`). The periodic-table shortcut
inverts only the first `U8_LEN` entries of a table every entry of which equals one of them, so the refused `α` are the
same: exactly the values of the table columns. That refusal depends on `(β, γ, α)` and public data only. The original
spine (`OwnedBlock.prove`, and its twin `LeafRuleRun.ownedBlockProveR` at every leaf rule) never refuses there: the
inverses are field inverses, and the honest arithmetic then fails later. This file adds the refusal at every leaf rule,
leaving the uncorrected twins (and their v1 equalities in `LeafRuleV1Eq`) unchanged:

* `tabBadAt Ly Pb (β, γ, α)`: some entry `i < 2^14` of some of the 16 `export_u1` table columns (bytes, exp, ACT,
  13 range sub-planes; `BlockW16U1TabBase.tabTupU1`, the column the block relation `cTabU1` reads at every cube point,
  padded entries included) folds, in the code's arithmetic (`BlockTabBase.foldWd`), to `α`;
* `jBlkTabBad Rp k`: that test at block `k`'s layer and public data, chosen exactly as the block parameters choose them
  (`LeafRuleExec.shdU1_Pk0R`);
* **`ownedBlockProveRC lr H bad`**: `ownedBlockProveR`'s body with the refusal right after the draws `(β, γ, α)`, before
  the H commitment (where the deployed prover builds the H plane's table helpers);
* the corrected producer chain `makePlanRC`, `produceTraceRC`, `planRC`, `traceRC`, **`shieldPlanRC`**,
  `shieldTraceRC`, `shieldReceiptRC`, **`receiptFromAdmissibleRC`** (the refusal at `jBlkTabBad P.statement`);
* `ownedBlockProveRC_noBad`: with no bad value the corrected prover is the uncorrected one (so the correction is the
  only change, at every leaf rule; at v1 the original has the same gap).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the block `k` refusal predicate that always fires, the corrected prover
refuses every revision-2, pre-checked, tower-ready block (`ownedBlockProveRC_refuses`); failure control: with the empty
predicate it is the uncorrected prover.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleRun
import ZK60Formal.BlockW16U1TabBase

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun hiding nonVacuitySpec nonVacuity
open JRunInterface (State Frame Cursor)

/-! ## 1. The refused `α` values -/

section Bad

open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape zeroPub)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block.Join.W16.Tab (foldWd)
open ZK60.Exec.Block.Join.W16U1.Tab (tabTupU1)

/-- **The deployed zero-denominator test** at a layer and its public data: `α` is the fold of some entry of some table
column (16 columns of `2^14` entries). -/
noncomputable def tabBadAt (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (bga : Fp2 × Fp2 × Fp2) : Bool := by
  classical
  exact decide (∃ t : Fin 16, ∃ i : Fin (2 ^ 14),
    foldWd bga.1 bga.2.1 (tabTupU1 Pb (shieldShape Ly).nG t.val i.val) = bga.2.2)

/-- **Block `k`'s test**, at the layer and public data the block parameters use (`shdU1_Pk0R`). -/
noncomputable def jBlkTabBad (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (k : ℕ) (bga : Fp2 × Fp2 × Fp2) :
    Bool := by
  classical
  exact match shieldExportU1[min k 25]?, Rp.blks[min k 25]? with
    | some Ly, some b =>
        if hcal : b.cal = shieldCal Ly then
          tabBadAt Ly (cast (congrArg (fun cal => BlockPublic (cal.over shieldS0)) hcal) b.pub) bga
        else tabBadAt Ly (zeroPub (shieldShape Ly)) bga
    | _, _ =>
        let Ly0 : ShieldLayer := ⟨7, 7, 16, 8, 20, 848, 1716, 3⟩
        tabBadAt Ly0 (zeroPub (shieldShape Ly0)) bga

theorem tabBadAt_iff (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly)) (bga : Fp2 × Fp2 × Fp2) :
    tabBadAt Ly Pb bga = true ↔ ∃ t : Fin 16, ∃ i : Fin (2 ^ 14),
      foldWd bga.1 bga.2.1 (tabTupU1 Pb (shieldShape Ly).nG t.val i.val) = bga.2.2 := by
  unfold tabBadAt
  exact decide_eq_true_iff

end Bad

/-! ## 2. The corrected block prover -/

section OwnedBlockRC

open ZK60.J.Blk
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock
open private liftLocal asCore from ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock

variable (lr : LeafRule)

/-- **The corrected block prover**: `ownedBlockProveR` with the zero-denominator refusal right after the draws. -/
def ownedBlockProveRC {Source SrcC FP : Type} (H : HIn → Dig) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → Roots) (openers : Fin blocks → Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 →
      SlotData (atLog (J k).P (J k).P.endpointLogN)) : WireRun.LocalBlock Source := fun k before => do
  let v := J k
  let ro := roots k
  if !v.revision2 then .error "joint block requires revision /2" else
    let _ ← v.P.preChecks
    if !v.towerOk then .error "joint block tower configuration refused" else
    let skim := asCore ro.a ro.a ro.m
    let (bga, _) := jBga H v skim before.transcript
    if bad k bga then .error "joint block table denominator is zero" else
    let core := asCore ro.a (ro.h bga) ro.m
    let beforeSlots := jHdr H v core before.transcript
    let st : OwnedSchedule.SlotCursor :=
      ⟨[], {}, [], beforeSlots, before.owner.pairs, before.joint.census⟩
    let (slots, state) ← liftLocal "joint block owned slot failed" (OwnedSchedule.proveLoop H v.P
      (fun _ => v.P.endpointLogN) (selected k.val) (data k) before.owner.sourceSeal.prepared
      (.block k.val) bga.1 bga.2.1 bga.2.2 v.P.geom.slots.length 0 st)
    let native ← jBlockSlots H v k.val { core with slots := slots } before.transcript
    let state ← OwnedEndpoints.readSlots state native.2
    let acc := state.acc
    let fs := acc.fs ++ acc.hostFs
    if fs.length ≠ v.P.nFunctionals then .error "joint block functional count" else
    let maskProof ← (openers k).mask core.maskRoot fs state.tr
    let _ ← pathsDepth "M" v.P.maskPath 0 maskProof.columns
    let afterMask ← v.P.maskVerify H core.maskRoot fs maskProof state.tr
    let csA := acc.claims.a
    let csH := acc.claims.h ++ [v.P.logupSumClaim]
    let (src, va, vh) ← openingInput v.srcEval csA csH
    let towerBytes ← (openers k).tower bga core.aRoot core.hRoot src va vh afterMask
    let ending ← match towerStepR lr H v core.aRoot core.hRoot csA csH towerBytes afterMask with
      | some t => .ok t
      | none => .error "joint block compact opening did not verify"
    if !acc.claims.inp.isEmpty || !acc.claims.out.isEmpty then
      .error "joint block has an unhandled boundary claim"
    else
      .ok (⟨core.aRoot, core.hRoot, core.maskRoot, slots, maskProof, towerBytes⟩,
        state.pairs, state.census, ending)

/-- **With no bad value the corrected prover is the uncorrected one** (at every leaf rule). -/
theorem ownedBlockProveRC_noBad {Source SrcC FP : Type} (H : HIn → Dig) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → Roots) (openers : Fin blocks → Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN)) :
    ownedBlockProveRC (Source := Source) lr H (fun _ _ => false) J roots openers data =
      ownedBlockProveR lr H J roots openers data := rfl

end OwnedBlockRC

/-! ## 3. The corrected producer chain -/

section ProducerRC

open ZK60.J.Blk (JParams)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer

variable (lr : LeafRule) {Ω Source SrcC FP : Type}

/-- `makePlanR` with the corrected block prover. -/
def makePlanRC (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (maskTag : MTag) (tags : Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) : WireRun.Plan Ω Source (List SiteJ) :=
  { makePlanR lr A H maskTag tags stmtD bdig tokenRoot key nttLog with
    makeBlock := fun ω => ownedBlockProveRC lr H bad A.middle (A.blockRoots ω) (A.blockOpen ω) (A.blockSlot ω) }

/-- `produceTraceR` at the corrected plan. -/
def produceTraceRC {Θ : Type} (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig)
    (maskTag : MTag) (tags : Role → MTag) (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig)
    (nttLog : ℕ) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (L : ∀ c, LocalReadyR lr Θ (makePlanRC lr A H maskTag tags stmtD bdig tokenRoot key nttLog bad) c)
    (ω : Ω) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    Option (Trace (WireRun.RunState Source) JRunInterface.Frame) :=
  (start A ω binding t p filler).map (driveR lr (makePlanRC lr A H maskTag tags stmtD bdig tokenRoot key nttLog bad) L ω)

end ProducerRC

section NativeRC

open ZK60.Lib.SegmentRun.JHonest.NativeWiring

variable (lr : LeafRule)

/-- `planR` at the corrected plan. -/
noncomputable def planRC (C : NativeConfig) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) :=
  makePlanRC lr (algorithmsR lr C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog bad

/-- `traceR` at the corrected plan. -/
noncomputable def traceRC (C : NativeConfig) {K Θ : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool)
    (L : ∀ c, LocalReadyR lr Θ (planRC lr C U hbij bad) c) (s : NativeSample) (statementStart : Tr) :
    Option (Trace (WireRun.RunState ProverTower.Committed) JRunInterface.Frame) :=
  produceTraceRC lr (algorithmsR lr C U hbij) C.H C.stageTag C.towerTags C.statementDigest C.blockDigest
    C.tokenRoot C.jointKey C.nttLog bad L s statementStart.state statementStart s.prepared s.unusedJoint

/-- The deployed refusal predicate of an instance: block `k`'s zero-denominator test at the statement's public data. -/
noncomputable def shieldBad (P : ShieldInstance) : Fin blocks → Fp2 × Fp2 × Fp2 → Bool :=
  fun k bga => jBlkTabBad P.statement k.val bga

/-- **The corrected deployed plan** (`shieldPlanR` with the block refusal). -/
noncomputable def shieldPlanRC (P : ShieldInstance) :=
  planRC lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij (shieldBad P)

/-- `shieldTraceR` at the corrected plan. -/
noncomputable def shieldTraceRC {Θ : Type} (P : ShieldInstance)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeSample) (start : Tr) :=
  traceRC lr (shieldConfigR lr P) ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij (shieldBad P) L s start

end NativeRC

section ReceiptRC

open ZK60.Lib.SegmentRun.JHonest.WireVerify
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JHonest.ShieldSample

variable (lr : LeafRule) {PublicBlock : Type}

/-- `shieldReceiptR` at the corrected plan. -/
noncomputable def shieldReceiptRC {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c) (s : NativeWiring.NativeSample) :
    Except Unit (List JRunInterface.Frame) :=
  match R.entry.transcript with
  | none => .error ()
  | some t =>
    match shieldTraceRC lr P L s t with
    | none => .error ()
    | some tr => verifiedPublicViewR lr P.H (shieldPublicR lr P R) tr

/-- **The corrected release** (`receiptFromAdmissibleR` with the block refusal). -/
noncomputable def receiptFromAdmissibleRC {B Θ : Type} (P : NativeWiring.ShieldInstance)
    (R : WireVerify.PublicRunData B) (L : ∀ c, LocalReadyR lr Θ (shieldPlanRC lr P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws) :
    Except Unit (List JRunInterface.Frame) :=
  shieldReceiptRC lr P R L (fromAdmissible P hR hWeights hIn hOut tok hv d)

end ReceiptRC

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.J.Blk
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock

/-- **Refusal fixture**: when the refusal predicate fires, a revision-2, pre-checked, tower-ready block is refused. -/
theorem ownedBlockProveRC_refuses (lr : LeafRule) {Source SrcC FP : Type} (H : HIn → Dig)
    (J : Fin blocks → JParams SrcC FP) (roots : Fin blocks → Roots) (openers : Fin blocks → Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source)
    (h2 : (J k).revision2 = true) (hp : (J k).P.preChecks = .ok ()) (ht : (J k).towerOk = true) :
    ∃ e, ownedBlockProveRC lr H (fun _ _ => true) J roots openers data k before = .error e := by
  refine ⟨"joint block table denominator is zero", ?_⟩
  unfold ownedBlockProveRC
  simp only [h2, hp, ht, Bool.not_true]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := (∀ (H : HIn → Dig) (J : Fin blocks → JParams Unit Unit) (roots : Fin blocks → Roots)
      (openers : Fin blocks → Openers Unit)
      (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
      (k : Fin blocks) (before : WireRun.RunState Unit),
      (J k).revision2 = true → (J k).P.preChecks = .ok () → (J k).towerOk = true →
        ∃ e, ownedBlockProveRC lrV2 H (fun _ _ => b) J roots openers data k before = .error e)
    ∧ ∀ (H : HIn → Dig) (J : Fin blocks → JParams Unit Unit) (roots : Fin blocks → Roots)
      (openers : Fin blocks → Openers Unit)
      (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN)),
      ownedBlockProveRC (Source := Unit) lrV2 H (fun _ _ => false) J roots openers data =
        ownedBlockProveR lrV2 H J roots openers data

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fun H J roots openers data k before h2 hp ht =>
    ownedBlockProveRC_refuses lrV2 H J roots openers data k before h2 hp ht,
    fun H J roots openers data => ownedBlockProveRC_noBad lrV2 H J roots openers data⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC
