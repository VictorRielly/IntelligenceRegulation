/-
D102 step 7, lane J7 closure, session 18, option (A) piece 6 (Neon 2026-12-05T06:45:00Z): **the Sig adapter** from the
installed record's types (`WireVerify.Layout PB`: IN-C segment `StageSeg`, J's proof `DecodedOutAttachment`) to the
assembled statement's (`SigJ PB Vi p`: IN-C segment `JInSeg Vi p`, J's proof its bytes `List UInt8`).

* `adaptE`, `adaptR R dIn` (every field the installed one; `decodeIn := dIn`, the SHAPED decoder; `decodeOut` hands on
  the attachment's bytes), `adaptI` (IN-C reads the segment under its shape), `adaptJT Jg JT` (J's tower on bytes:
  decode the attachment, then the installed rungs);
* `adaptJT_verify`: on an attachment whose bytes decode to it (`decodeJoint Jg att.bytes = some (att.first,
  att.tail)`), the adapted tower on its bytes verifies exactly as the installed tower on it;
* at the installed record (`RunPub.runStepsPub H V`): `jDecInI` (the shaped IN-C decoder: `J.Run.jDecIn` at the
  installed geometry and opening reader `InWire.groupRead H`), **`jDecInI_map`** (forgetting the shape gives the
  installed `decodeIn`, exactly), **`adaptR_decodeOut`** (the adapted `decodeOut` IS `OutWire.decodeJointOutBytes` at
  the installed geometry and `expandOut H`: the form of `AsmJF`'s `hRo`), **`decodeOut_joint`** (every attachment the
  installed `decodeOut` returns decodes from its bytes: `adaptJT_verify`'s premise); and the oracle forms
  `jDecInI_OC_run` (`DecIO.jDecInOC` runs to `jDecInI (liftH G)`), `adaptOut_OC_run`.

Acceptance of the adapted run vs the installed `verifyReceipt` is NOT proved here (record, session 18: the next
piece; only `accept installed → accept adapted` is needed for an upper bound).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the adapted record's oracle-free fields are the installed ones at every
hash and instance, and the adapted tower REFUSES bytes that do not decode (`adaptJT_refuses`: the empty attachment at
the installed joint geometry, whose wire length is not `0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecIO
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (BlockSrc SiteJ JointGeo decodeJoint jointWireLen)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_decodeIn runStepsPub_decodeOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecIO (jDecInOC jDecInOC_run groupReadOC groupReadOC_run decOutOC
  decOutOC_run gOut)

/-- The assembled statement's types at the installed block statement `PB`. -/
abbrev SigJ (PB : Type) (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) : Sig :=
  jSig BlockSrc (List UInt8) (JInSeg Vi p) StageSeg PB (List SiteJ) (List UInt8)

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart}

/-- **The entry, retyped** (its only typed field, the transcript, is `Tr` at both). -/
def adaptE (E : Entry (Layout PB)) : Entry (SigJ PB Vi p) where
  rulingsBuilt := E.rulingsBuilt
  tierOk := E.tierOk
  floorBits := E.floorBits
  minBits := E.minBits
  blockCount := E.blockCount
  fitsNtt := E.fitsNtt
  tablesOk := E.tablesOk
  legacyStack := E.legacyStack
  transcript := E.transcript
  isJoint := E.isJoint

/-- **The run record, retyped**: the shaped IN-C decoder `dIn`; J's proof handed on as the attachment's bytes. -/
def adaptR (R : RunSteps (Layout PB)) (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) :
    RunSteps (SigJ PB Vi p) where
  state := R.state
  pos := R.pos
  load := R.load
  passed := R.passed
  stageOk := R.stageOk
  boundary0 := R.boundary0
  boundaryL := R.boundaryL
  decodeIn := dIn
  towerOk := R.towerOk
  wireOk := R.wireOk
  keyed := R.keyed
  bindRoot := R.bindRoot
  layoutOk := R.layoutOk
  decodeFrame := R.decodeFrame
  absorbStage := R.absorbStage
  decodeOut bytes binding start := (R.decodeOut bytes binding start).map fun r => (r.1, r.2.1.bytes, r.2.2)
  evalClaims := R.evalClaims

/-- **The stage record, retyped**: IN-C reads the segment under its shape. -/
def adaptI (I : StageSteps (Layout PB)) : StageSteps (SigJ PB Vi p) where
  inC s t := I.inC s.1 t
  outC := I.outC

/-- **J's tower on bytes**: decode the attachment from the bytes, then the installed rungs. -/
def adaptJT {CS : Type} (Jg : JointGeo) (JT : ZK60.B6b.TowerIface Tr CS Dig (List SiteJ) OutWire.DecodedOutAttachment) :
    ZK60.B6b.TowerIface Tr CS Dig (List SiteJ) (List UInt8) where
  geom := JT.geom
  bind := JT.bind
  rungs st root bytes :=
    match decodeJoint Jg bytes with
    | some (f, t) => JT.rungs st root ⟨bytes, f, t⟩
    | none => none
  absorbTerminal := JT.absorbTerminal

/-- **The adapted tower verifies an attachment's bytes as the installed tower verifies the attachment**, when the
bytes decode to it. -/
theorem adaptJT_verify {CS : Type} (Jg : JointGeo)
    (JT : ZK60.B6b.TowerIface Tr CS Dig (List SiteJ) OutWire.DecodedOutAttachment) (root : Dig) (wc : List SiteJ)
    (att : OutWire.DecodedOutAttachment) (t : Tr) (h : decodeJoint Jg att.bytes = some (att.first, att.tail)) :
    ZK60.B6b.jointVerify (adaptJT Jg JT) root wc att.bytes t = ZK60.B6b.jointVerify JT root wc att t := by
  unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify adaptJT
  dsimp only
  rw [h]

/-! ## At the installed record -/

section Inst

variable {L : ℕ} {PublicBlock : Type}

/-- The installed IN-C stage geometry. -/
def gIn (V : PublicInstance PublicBlock) : StageGeom := InWire.jInStageGeom V.input

/-- **The installed IN-C decoder, shaped**: `J.Run.jDecIn` at the installed geometry, prefix, limit, trailer and
opening reader `InWire.groupRead H`, under the IN-C contract `Ic`. -/
def jDecInI (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig) :=
  jDecIn Vi p (gIn V) Ic (InWire.jInWireGeomOk (gIn V)) (InWire.jInWirePrefix (gIn V)) (InWire.jInWireLimit (gIn V)) 32
    (InWire.groupRead H V.maskTag (gIn V)) V.tokenRoot

/-- **Forgetting the shape gives the installed `decodeIn`, exactly.** -/
theorem jDecInI_map (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (bytes : List UInt8) (b s : Dig) :
    (jDecInI H V Ic bytes b s).map (fun x => (x.1.1, x.2)) = (runStepsPub H V).decodeIn bytes b s := by
  rw [runStepsPub_decodeIn]
  unfold jDecInI jDecIn InWire.decodeInstalledJInBytes InWire.decodeInstalledJIn
  split
  · rename_i seg root e hd
    refine Eq.trans (b := some (seg, root, e)) rfl ?_
    exact (congrArg Except.toOption hd).symm
  · rename_i err hd
    refine Eq.trans (b := none) rfl ?_
    exact (congrArg Except.toOption hd).symm

/-- **The shaped decoder as an oracle computation** (`DecIO.jDecInOC` at the installed reader `groupReadOC`) runs to
`jDecInI (liftH G)`. -/
theorem jDecInI_OC_run (G : QB L → Dig) (V : PublicInstance PublicBlock)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) (bytes : List UInt8) (b s : Dig) :
    (jDecInOC (L := L) Vi p (gIn V) (InWire.jInWireGeomOk (gIn V)) (InWire.jInWirePrefix (gIn V))
      (InWire.jInWireLimit (gIn V)) 32 (groupReadOC V.maskTag (gIn V)) V.tokenRoot bytes b s).run G
      = jDecInI (liftH G) V Ic bytes b s := by
  rw [jDecInOC_run G Vi p (gIn V) Ic]
  unfold jDecInI
  simp only [groupReadOC_run]

/-- **The adapted `decodeOut` IS `OutWire.decodeJointOutBytes`** at the installed geometry and `expandOut H` (the
form of `AsmJF`'s `hRo`). -/
theorem adaptR_decodeOut (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) :
    (adaptR (runStepsPub H V) dIn).decodeOut
      = OutWire.decodeJointOutBytes (gOut V) OutWire.shield3bOutJointGeo
        (RetainedFrontier.expandOut H V.maskTag (gOut V)) := by
  funext bytes binding start
  show ((runStepsPub H V).decodeOut bytes binding start).map _ = _
  rw [runStepsPub_decodeOut]
  unfold OutWire.decodeJointOutBytes
  dsimp only
  split
  · rename_i seg att e hd
    simp only [gOut] at hd
    rw [hd]
    rfl
  · rename_i err hd
    simp only [gOut] at hd
    rw [hd]
    rfl

/-- **Every attachment the installed `decodeOut` returns decodes from its bytes** (`adaptJT_verify`'s premise). -/
theorem decodeOut_joint (H : HIn → Dig) (V : PublicInstance PublicBlock) (bytes : List UInt8) (b s : Dig)
    (seg : StageSeg) (att : OutWire.DecodedOutAttachment) (e : Dig)
    (h : (runStepsPub H V).decodeOut bytes b s = some (seg, att, e)) :
    decodeJoint OutWire.shield3bOutJointGeo att.bytes = some (att.first, att.tail) := by
  rw [runStepsPub_decodeOut] at h
  dsimp only at h
  cases hd : OutWire.decodeJointOut (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
      OutWire.shield3bOutJointGeo
      (RetainedFrontier.expandOut H V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))
      b s bytes with
  | error err => rw [hd] at h; cases h
  | ok r =>
    rw [hd] at h
    obtain ⟨seg', att', e'⟩ := r
    simp only [Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨_, _, _, hj⟩ := OutWire.decodeJointOut_spec _ _ _ b s bytes seg' att' e' hd
    exact hj

/-- **The adapted `decodeOut` as an oracle computation** (`DecIO.decOutOC`, the attachment's bytes handed on). -/
theorem adaptOut_OC_run (G : QB L → Dig) (V : PublicInstance PublicBlock)
    (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (bytes : List UInt8) (b s : Dig) :
    ((decOutOC (L := L) V bytes b s).run G).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = (adaptR (runStepsPub (liftH G) V) dIn).decodeOut bytes b s := by
  rw [decOutOC_run]
  rfl

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- **The adapted tower refuses bytes that do not decode**: the empty attachment at the installed joint geometry. -/
theorem adaptJT_refuses {CS : Type} (JT : ZK60.B6b.TowerIface Tr CS Dig (List SiteJ) OutWire.DecodedOutAttachment)
    (st : CS) (root : Dig) (h0 : jointWireLen OutWire.shield3bOutJointGeo ≠ 0) :
    (adaptJT OutWire.shield3bOutJointGeo JT).rungs st root [] = none := by
  have hd : decodeJoint OutWire.shield3bOutJointGeo [] = none := by
    unfold decodeJoint
    simp only [List.length_nil, h0.symm, ↓reduceIte]
  show (match decodeJoint OutWire.shield3bOutJointGeo [] with
    | some (f, t) => JT.rungs st root ⟨[], f, t⟩
    | none => none) = none
  rw [hd]

/-- The component's non-vacuity (gate convention): the adapted record's position tag, state and frame decoder are the
installed ones at every hash and instance (with any shaped IN-C decoder). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (H : HIn → Dig) (V : PublicInstance Unit)
      (dIn : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)),
    (adaptR (runStepsPub H V) dIn).pos = posTag H ∧ (adaptR (runStepsPub H V) dIn).state = Tr.state
      ∧ (adaptR (runStepsPub H V) dIn).decodeFrame = (runStepsPub H V).decodeFrame)
    ∧ jointWireLen OutWire.shield3bOutJointGeo ≠ 0

/-- The installed joint geometry's wire length is not `0`. -/
theorem jw_ne0 : jointWireLen OutWire.shield3bOutJointGeo ≠ 0 := by decide

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, jw_ne0⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd
