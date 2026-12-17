/-
Profile J (D108; D109), lane J7 instance: **J's verifier families at a leaf rule `lr`**, the acceptance link from the
leaf-generic receipt verifier `verifyReceiptHR lr`, and the per-piece equalities with J v1's installed families.

* the shaped IN-C decoder under the leaf-generic IN-C contract `RtIncLJ.RtIncL lr` (the v1 `RtInc` is not available
  at S: its openings are v1's): `decodeJointIn_shapedL`, **`jDecInL`** (twin of `J.Run.jDecIn`; only the contract's
  geometry, slot count and close are read), `jDecInL_shapeIn`, `jDecIn_shapeIn`, **`jDecInL_eq`** (equal to `jDecIn`
  at ANY two contracts: the shape is a proof), `jDecInOC_runL` (`DecIO.jDecInOC` runs to `jDecInL`);
* at the rule-`lr` record (`LeafRuleRun.runStepsR lr`): **`jDecInIL`** (the decoder at `groupReadR lr`),
  **`jDecInIL_map`** (forgetting the shape gives `runStepsR`'s `decodeIn`), **`decodeOutR_joint`** (every attachment
  `runStepsR`'s `decodeOut` returns decodes from its bytes);
* **the families**: `iRL lr V Ic`, `iBTL lr V`, `iJTL lr V` (with `RelInst.iB`, `RelInst.iI`, `WireVerifyH.iEH`, which
  read no leaf);
* **`verifyReceiptR_adaptL`**, **`verifyReceiptHR_adaptL`**: an accepted `verifyReceiptHR lr` is J's `RunAcc` at
  `(iEH eH, iRL lr V Ic, iB V, iI V, iBTL lr V, iJTL lr V)` (`AccT.accept_adapt`, no premise);
* at `lrV1`: **`jDecInIL_eqV1`**, **`iRL_eqV1`**, **`iBTL_eqV1`**, **`iJTL_eqV1`** (from `LeafRuleV1Eq`'s
  `groupReadR_eqV1`, `runStepsR_eqV1`, `wireBlockTowerR_eqV1`, `wireJointTowerR_eqV1`; no whole-run `rfl`).

No premise. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture root `zeroDig`, J's tower of the rule-`lrV2`
family refuses the empty proof bytes at every instance, oracle and state; failure control: the installed joint wire
length is not `0` (so the empty bytes are not a proof).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WireVerifyH
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RtIncLJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockSrc SiteJ decodeJoint jointWireLen)
open ZK60.ProtocolClassify (RtPart RtInc)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupReadR decodeInstalledJInBytesR decodeInstalledJInR runStepsR
  wireBlockTowerR wireJointTowerR verifyReceiptR verifyReceiptHR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (expandOutR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleV1Eq (groupReadR_eqV1 runStepsR_eqV1 wireBlockTowerR_eqV1
  wireJointTowerR_eqV1)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptE adaptR adaptI adaptJT jDecInI gIn jw_ne0
  adaptJT_refuses)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AccT (accept_adapt adaptB_jBlockSteps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iR iB iI iBT iJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (withEntry iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (jDecInOC decodeJointInOC_run ocRun_ret shapeIn shapeIn_ok)

/-! ## 1. The shaped IN-C decoder under the leaf-generic contract -/

section Shape

variable {lr : LeafRule} {L : ℕ}

/-- **The decoder's shape under `RtIncL lr`** (twin of `J.Run.decodeJointIn_shaped`; reads only `hgeo`, `hgt`,
`hclose`). -/
theorem decodeJointIn_shapedL (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (incoming binding start : Dig) (bytes : List UInt8) (seg : StageSeg) (root e : Dig)
    (h : decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes = .ok (seg, root, e)) :
    JIncShaped Vi p seg := by
  obtain ⟨plain, hd⟩ := decodeJointIn_stage Gs geomOk pfx limit segTrailer opDec incoming binding start
    bytes seg root e h
  have hgt' : Gs.g.slots.length = Gs.g.terms.length := by
    rw [Ic.hgeo ()]
    exact Ic.hgt ()
  obtain ⟨-, hshape0, hclz⟩ := ZK60.ProtocolClassify.rt_decodeStage_spec hgt' hd
  obtain ⟨c, hc, hcg⟩ := Ic.hclose ()
  refine ⟨?_, ?_⟩
  · rw [Ic.hgeo ()] at hshape0
    exact hshape0
  · rw [hc] at hclz
    rw [ZK60.ProtocolClassify.rt_closes_head c seg.closes IncV.ozk0 hclz, hcg]

/-- **The shaped IN-C decoder under `RtIncL lr`** (twin of `J.Run.jDecIn`). -/
def jDecInL (Vi : IncV) (p : RtPart) (Gs : StageGeom) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) : Option (JInSeg Vi p × Dig × Dig) :=
  match h : decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes with
  | .ok (seg, root, e) =>
    some (⟨seg, decodeJointIn_shapedL Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming binding
      start bytes seg root e h⟩, root, e)
  | .error _ => none

/-- `jDecInL` is the classical shape reading of `decodeJointIn`. -/
theorem jDecInL_shapeIn (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) :
    jDecInL Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming bytes binding start
      = shapeIn Vi p (decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes) := by
  unfold jDecInL
  split
  · rename_i seg root e hd
    exact ((congrArg (shapeIn Vi p) hd).trans (shapeIn_ok Vi p seg root e
      (decodeJointIn_shapedL Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming binding start bytes seg root e
        hd))).symm
  · rename_i err hd
    rw [hd]
    rfl

/-- `J.Run.jDecIn` is the classical shape reading of `decodeJointIn`. -/
theorem jDecIn_shapeIn (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) :
    jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming bytes binding start
      = shapeIn Vi p (decodeJointIn Gs geomOk pfx limit segTrailer opDec incoming binding start bytes) := by
  unfold jDecIn
  split
  · rename_i seg root e hd
    exact ((congrArg (shapeIn Vi p) hd).trans (shapeIn_ok Vi p seg root e
      (decodeJointIn_shaped Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming binding start bytes seg root e
        hd))).symm
  · rename_i err hd
    rw [hd]
    rfl

/-- **`jDecInL` IS `jDecIn`** at any two contracts (the shape is a proof). -/
theorem jDecInL_eq (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (IcL : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p)
    (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) :
    jDecInL Vi p Gs IcL geomOk pfx limit segTrailer opDec incoming bytes binding start
      = jDecIn Vi p Gs Ic geomOk pfx limit segTrailer opDec incoming bytes binding start := by
  rw [jDecInL_shapeIn, jDecIn_shapeIn]

/-- **`DecIO.jDecInOC` runs to `jDecInL`** at the opening reader `fun i k r => (opOC i k r).run G`. -/
theorem jDecInOC_runL (G : QB L → Dig) (Vi : IncV) (p : RtPart) (Gs : StageGeom)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => Gs) p) (geomOk : Bool) (pfx limit segTrailer : ℕ)
    (opOC : ℕ → List UInt8 → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8)))
    (incoming : Dig) (bytes : List UInt8) (binding start : Dig) :
    (jDecInOC Vi p Gs geomOk pfx limit segTrailer opOC incoming bytes binding start).run G
      = jDecInL Vi p Gs Ic geomOk pfx limit segTrailer (fun i k r => (opOC i k r).run G) incoming bytes binding
        start := by
  unfold jDecInOC
  rw [OC.run_bind, decodeJointInOC_run, ocRun_ret, jDecInL_shapeIn]

end Shape

/-! ## 2. The decoders of the rule-`lr` record -/

section Dec

variable (lr : LeafRule) {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- **The shaped IN-C decoder of the rule-`lr` record**: `jDecInL` at the installed geometry, prefix, limit, trailer
and the rule-`lr` opening reader `groupReadR lr H`. -/
def jDecInIL (H : HIn → Dig) (V : PublicInstance PB) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig) :=
  jDecInL Vi p (gIn V) Ic (InWire.jInWireGeomOk (gIn V)) (InWire.jInWirePrefix (gIn V)) (InWire.jInWireLimit (gIn V))
    32 (groupReadR lr H V.maskTag (gIn V)) V.tokenRoot

/-- **Forgetting the shape gives `runStepsR lr`'s `decodeIn`, exactly.** -/
theorem jDecInIL_map (H : HIn → Dig) (V : PublicInstance PB)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (bytes : List UInt8) (b s : Dig) :
    (jDecInIL lr H V Ic bytes b s).map (fun x => (x.1.1, x.2)) = (runStepsR lr H V).decodeIn bytes b s := by
  show _ = decodeInstalledJInBytesR lr H V.maskTag (gIn V) V.tokenRoot bytes b s
  unfold jDecInIL jDecInL decodeInstalledJInBytesR decodeInstalledJInR
  split
  · rename_i seg root e hd
    refine Eq.trans (b := some (seg, root, e)) rfl ?_
    exact (congrArg Except.toOption hd).symm
  · rename_i err hd
    refine Eq.trans (b := none) rfl ?_
    exact (congrArg Except.toOption hd).symm

/-- **Every attachment `runStepsR lr`'s `decodeOut` returns decodes from its bytes** (`AccT.accept_adapt`'s `hjo`). -/
theorem decodeOutR_joint (H : HIn → Dig) (V : PublicInstance PB) (bytes : List UInt8) (b s : Dig)
    (seg : StageSeg) (att : OutWire.DecodedOutAttachment) (e : Dig)
    (h : (runStepsR lr H V).decodeOut bytes b s = some (seg, att, e)) :
    decodeJoint OutWire.shield3bOutJointGeo att.bytes = some (att.first, att.tail) := by
  change (OutWire.decodeJointOut (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
      OutWire.shield3bOutJointGeo
      (expandOutR lr H V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))
      b s bytes).toOption = some (seg, att, e) at h
  cases hd : OutWire.decodeJointOut (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
      OutWire.shield3bOutJointGeo
      (expandOutR lr H V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))
      b s bytes with
  | error err => rw [hd] at h; cases h
  | ok r =>
    rw [hd] at h
    obtain ⟨seg', att', e'⟩ := r
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, _, _, hj⟩ := OutWire.decodeJointOut_spec _ _ _ b s bytes seg' att' e' hd
    exact hj

end Dec

/-! ## 3. The families at rule `lr` and the acceptance link -/

section Fam

variable (lr : LeafRule) {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- **The rule-`lr` run record at the oracle**, retyped with the shaped IN-C decoder `jDecInIL`. -/
def iRL (V : PublicInstance PB) (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    (QB L → Dig) → RunSteps (SigJ PB Vi p) :=
  fun G => adaptR (runStepsR lr (liftH G) V) (jDecInIL lr (liftH G) V Ic)

/-- **The rule-`lr` block tower at the oracle.** -/
def iBTL (V : PublicInstance PB) :
    (QB L → Dig) → ZK60.B6b.BlockTowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
      (SigJ PB Vi p).SrcClaims (SigJ PB Vi p).TowerProof :=
  fun G => wireBlockTowerR lr (liftH G) V

/-- **The rule-`lr` joint tower at the oracle, on bytes.** -/
def iJTL (V : PublicInstance PB) :
    (QB L → Dig) → ZK60.B6b.TowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
      (SigJ PB Vi p).WideClaims (SigJ PB Vi p).JointProof :=
  fun G => adaptJT OutWire.shield3bOutJointGeo (wireJointTowerR lr (liftH G) V)

/-- **The rule-`lr` receipt verifier accepting implies the adapted rule-`lr` record accepting** (no premise beyond the
contract `Ic` naming the shape). -/
theorem verifyReceiptR_adaptL (H : HIn → Dig) (V : PublicInstance PB)
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (frames : List (List UInt8))
    (h : verifyReceiptR lr H V frames = some ()) :
    Accepts (adaptE V.entry) (adaptR (runStepsR lr H V) (jDecInIL lr H V Ic))
      (jBlockSteps (Bytes := List UInt8) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := PB)
        (WideClaims := List SiteJ) (JointProof := List UInt8) H V.blocksAt)
      (adaptI (stageStepsPub H V)) (wireBlockTowerR lr H V)
      (adaptJT OutWire.shield3bOutJointGeo (wireJointTowerR lr H V)) blocks frames := by
  have h' : ZK60.J.accept V.entry (runStepsR lr H V) (jBlockSteps H V.blocksAt) (stageStepsPub H V)
      (wireBlockTowerR lr H V) (wireJointTowerR lr H V) blocks frames = some () := h
  rw [← adaptB_jBlockSteps]
  exact accept_adapt _ _ _ _ _ _ _ _ _ _ (jDecInIL_map lr H V Ic)
    (fun bytes b s seg att e hd => decodeOutR_joint lr H V bytes b s seg att e hd) h'

/-- **An accepted `verifyReceiptHR lr` is J's `RunAcc`** at the entry computed at the oracle and the rule-`lr`
families. -/
theorem verifyReceiptHR_adaptL (V : PublicInstance PB) (eH : (HIn → Dig) → Entry (Layout PB))
    (Ic : RtIncL lr L (fun _ : Unit => Vi) (fun _ => gIn V) p) (frames : (QB L → Dig) → List (List UInt8))
    (G : QB L → Dig) (h : verifyReceiptHR lr (liftH G) V eH (frames G) = some ()) :
    RunAcc (iEH eH) (iRL lr V Ic) (iB V) (iI V) (iBTL lr V) (iJTL lr V) blocks frames G :=
  verifyReceiptR_adaptL lr (liftH G) (withEntry V (eH (liftH G))) Ic (frames G) h

end Fam

/-! ## 4. At `lrV1`: the installed families -/

section V1

variable {L : ℕ} {PB : Type} {Vi : IncV} {p : RtPart}

/-- At `lrV1` the rule's shaped decoder IS the installed one (any two contracts). -/
theorem jDecInIL_eqV1 (H : HIn → Dig) (V : PublicInstance PB)
    (IcL : RtIncL lrV1 L (fun _ : Unit => Vi) (fun _ => gIn V) p) (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    jDecInIL lrV1 H V IcL = jDecInI H V Ic := by
  funext bytes b s
  unfold jDecInIL jDecInI
  rw [groupReadR_eqV1]
  exact jDecInL_eq Vi p (gIn V) IcL Ic _ _ _ _ _ _ bytes b s

/-- **At `lrV1` the run family IS `RelInst.iR`.** -/
theorem iRL_eqV1 (V : PublicInstance PB) (IcL : RtIncL lrV1 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Ic : RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    iRL lrV1 V IcL = iR V Ic := by
  funext G
  unfold iRL iR
  rw [jDecInIL_eqV1 (liftH G) V IcL Ic, runStepsR_eqV1]
  rfl

/-- **At `lrV1` the block tower family IS `RelInst.iBT`.** -/
theorem iBTL_eqV1 (V : PublicInstance PB) :
    iBTL (L := L) (Vi := Vi) (p := p) lrV1 V = iBT V := by
  funext G
  unfold iBTL iBT
  rw [wireBlockTowerR_eqV1]
  rfl

/-- **At `lrV1` the joint tower family IS `RelInst.iJT`.** -/
theorem iJTL_eqV1 (V : PublicInstance PB) :
    iJTL (L := L) (Vi := Vi) (p := p) lrV1 V = iJT V := by
  funext G
  unfold iJTL iJT
  rw [wireJointTowerR_eqV1]
  rfl

end V1

/-! ## 5. Non-vacuity -/

section NonVac

/-- The component's non-vacuity: at the fixture root, J's tower of the rule-`lrV2` family refuses the empty proof
bytes at every instance, oracle and state; failure control: the installed joint wire length is not `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises r := r = zeroDig
  honestAccepts r := (∀ (Vi : IncV) (p : RtPart) (V : PublicInstance Unit) (G : QB 64 → Dig)
      (st : (SigJ Unit Vi p).CS), (iJTL (L := 64) (Vi := Vi) (p := p) lrV2 V G).rungs st r [] = none)
    ∧ jointWireLen OutWire.shield3bOutJointGeo ≠ 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, rfl, fun _ _ V G st => adaptJT_refuses (wireJointTowerR lrV2 (liftH G) V) st zeroDig jw_ne0, jw_ne0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ
