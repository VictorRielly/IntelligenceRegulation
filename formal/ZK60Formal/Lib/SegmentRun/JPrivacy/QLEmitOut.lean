/-
The shared query-log model of the honest prover, part 28: the OUT-C frame writer.

* `nativeRootOC` (`nativeRootR lr`: the first record's payload leaf and its path climb), `packOutOC`
  (`packOutR lr`: the retained group's clear part, its expected root, the compact writer `QLFront.packOCR`);
* **`encodeJOutOC`** (`OutWire.encodeInstalledJOut` at the writer `packOutR lr`): the pure takes, then the `M`, `A`,
  `H` groups' compact writers in that order, then the pure tail.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at index `0` the OUT-C group writer runs to `packOutR lrV2`
(`packOutOC_run`), and at an index past `H` it refuses with no query (`ncPackOut_missing`, the failure control).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLEmit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns)
open private nativeTake rdRecord from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JHonest.OutWire (encodeInstalledJOut jOutWireGeomOk jOutWirePrefix jOutWireLimit
  jOutColumnsLimit)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (packOCR packOCR_run payloadLeafOC payloadLeafOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR payloadLeafR nativeRootR packOutR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC jcFoldPathOC_run)
open ZK60.B6b.TowerExec (JointGeo)

section Out

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`nativeRootR lr` by queries.** -/
def nativeRootOC (tag : MTag) (D : Columns) (native : List UInt8) : OC (QB L) Dig (Except String Dig) :=
  match rdRecord D native with
  | .error e => .ret (.error e)
  | .ok ((i, raw, path), _) =>
    ebind (payloadLeafOC lo tag D raw) fun leaf => (jcFoldPathOC tag leaf i path).bind fun r => .ret (.ok r)

theorem nativeRootOC_run (G : QB L → Dig) (tag : MTag) (D : Columns) (native : List UInt8) :
    (nativeRootOC lo tag D native).run G = nativeRootR lr (liftH G) tag D native := by
  unfold nativeRootOC nativeRootR
  cases rdRecord D native with
  | error e => rfl
  | ok x =>
    obtain ⟨⟨i, raw, path⟩, rest⟩ := x
    simp only [Bind.bind, Except.bind]
    rw [ebind_run, payloadLeafOC_run]
    cases payloadLeafR lr (liftH G) tag D raw with
    | error e => rfl
    | ok leaf =>
      show OC.run G (OC.bind _ _) = _
      rw [OC.run_bind, jcFoldPathOC_run]
      rfl

/-- The pure prefix of `packOutR`: the group's columns, its clear part and its native part. -/
def poPre (g : StageGeom) (i : ℕ) (ordinary : List UInt8) : Except String (Columns × List UInt8 × List UInt8) := do
  let d ← match outColumns g i with
    | some d => .ok d
    | none => .error "unexpected OUT-C retained group"
  let clear := match i with
    | 0 => 2 * g.g.maskVec * 16
    | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
    | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16
  let extent ← jOutColumnsLimit d.count d.rows d.depth
  let (head, native) ← nativeTake clear ordinary
  if native.length ≠ extent then .error "native opening length" else pure (d, head, native)

/-- **`packOutR lr` by queries.** -/
def packOutOC (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match poPre g i ordinary with
  | .error e => .ret (.error e)
  | .ok (d, head, native) =>
    ebind (nativeRootOC lo tag d native) fun root =>
    ebind (packOCR lo tag d root native) fun compact =>
    .ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      .ok (head ++ leBytes 4 compact.length ++ compact))

theorem packOutOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (ordinary : List UInt8) :
    (packOutOC lo tag g i ordinary).run G = packOutR lr (liftH G) tag g i ordinary := by
  unfold packOutOC packOutR poPre
  cases outColumns g i with
  | none => rfl
  | some d =>
    simp only [Bind.bind, Except.bind]
    cases jOutColumnsLimit d.count d.rows d.depth with
    | error e => rfl
    | ok extent =>
      dsimp only
      cases nativeTake (match i with
          | 0 => 2 * g.g.maskVec * 16
          | 1 => (g.g.aGroups + 1) * g.g.blk.vec * 16
          | _ => (g.g.hGroups + 1) * g.g.blk.vec * 16) ordinary with
      | error e => rfl
      | ok p =>
        obtain ⟨head, native⟩ := p
        dsimp only
        by_cases hn : native.length ≠ extent
        · rw [ite_eq_left hn, ite_eq_left hn]
          rfl
        rw [ite_eq_right hn, ite_eq_right hn]
        dsimp only [pure, Except.pure]
        rw [ebind_run, nativeRootOC_run]
        cases nativeRootR lr (liftH G) tag d native with
        | error e => rfl
        | ok root =>
          dsimp only
          show OC.run G (ebind _ _) = _
          rw [ebind_run, packOCR_run]
          cases packR lr (liftH G) tag d root native with
          | error e => rfl
          | ok compact => rfl

/-- The pure prefix of `encodeInstalledJOut`: the leading bytes and the `M` group's take. -/
def ejPre (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) :
    Except String ((List UInt8 × List UInt8) × (List UInt8 × List UInt8)) := do
  if !jOutWireGeomOk g then .error "joint endpoint geometry does not match installed stage" else
  if s.bRoot.isSome || !s.closes.isEmpty then .error "unexpected OUT-C boundary root or close" else
  if jointBytes.length ≠ ZK60.B6b.TowerExec.jointWireLen J then .error "joint attachment extent" else
  let plain := encStage g binding start s endTag
  if plain.length ≠ g.len then .error "ordinary endpoint encoded extent" else
  let leading ← jTake (jOutWirePrefix g) plain
  let m ← jTake g.g.maskLen leading.2
  pure (leading, m)

/-- The pure tail of `encodeInstalledJOut`. -/
def ejPost (g : StageGeom) (J : JointGeo) (jointBytes lead cm ca ch rest : List UInt8) :
    Except String (List UInt8) := do
  let endBytes ← jTake 32 rest
  let out := lead ++ cm ++ ca ++ ch ++ jointBytes ++ endBytes.1
  if !endBytes.2.isEmpty || decide (jOutWireLimit g J < out.length) then .error "joint endpoint encoded extent" else
    pure out

/-- **`encodeInstalledJOut` by queries**, at a group writer computation `opEncOC`. -/
def encodeJOutOC (opEncOC : ℕ → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (g : StageGeom)
    (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match ejPre g J s jointBytes binding start endTag with
  | .error e => .ret (.error e)
  | .ok (leading, m) =>
    ebind (opEncOC 0 m.1) fun cm =>
    match jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
    | .error e => .ret (.error e)
    | .ok a => ebind (opEncOC 1 a.1) fun ca =>
      match jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
      | .error e => .ret (.error e)
      | .ok h => ebind (opEncOC 2 h.1) fun ch => .ret (ejPost g J jointBytes leading.1 cm ca ch h.2)

/-- **The OUT-C frame writer's run is `encodeInstalledJOut`** at the group writer the computation runs to. -/
theorem encodeJOutOC_run (G : QB L → Dig) (opEncOC : ℕ → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (opEnc : ℕ → List UInt8 → Except String (List UInt8)) (hop : ∀ i b, (opEncOC i b).run G = opEnc i b)
    (g : StageGeom) (J : JointGeo) (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) :
    (encodeJOutOC opEncOC g J s jointBytes binding start endTag).run G
      = encodeInstalledJOut g J opEnc s jointBytes binding start endTag := by
  unfold encodeJOutOC encodeInstalledJOut ejPre ejPost
  by_cases h1 : (!jOutWireGeomOk g) = true
  · rw [ite_eq_left h1, ite_eq_left h1]
    rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (s.bRoot.isSome || !s.closes.isEmpty) = true
  · rw [ite_eq_left h2, ite_eq_left h2]
    rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : jointBytes.length ≠ ZK60.B6b.TowerExec.jointWireLen J
  · rw [ite_eq_left h3, ite_eq_left h3]
    rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  dsimp only
  by_cases h4 : (encStage g binding start s endTag).length ≠ g.len
  · rw [ite_eq_left h4, ite_eq_left h4]
    rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  simp only [Bind.bind, Except.bind]
  cases jTake (jOutWirePrefix g) (encStage g binding start s endTag) with
  | error e => rfl
  | ok leading =>
    dsimp only
    cases jTake g.g.maskLen leading.2 with
    | error e => rfl
    | ok m =>
      dsimp only [pure, Except.pure]
      rw [ebind_run, hop]
      cases opEnc 0 m.1 with
      | error e => rfl
      | ok cm =>
        dsimp only
        cases jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2 with
        | error e => rfl
        | ok a =>
          dsimp only
          show OC.run G (ebind _ _) = _
          rw [ebind_run, hop]
          cases opEnc 1 a.1 with
          | error e => rfl
          | ok ca =>
            dsimp only
            cases jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2 with
            | error e => rfl
            | ok h =>
              dsimp only
              show OC.run G (ebind _ _) = _
              rw [ebind_run, hop]
              cases opEnc 2 h.1 with
              | error e => rfl
              | ok ch => rfl

end Out

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: the OUT-C group writer at an index past `H` refuses with no query. -/
theorem ncPackOut_missing (tag : MTag) (g : StageGeom) (ordinary : List UInt8) :
    packOutOC (lrV2OC (L := 64)) tag g 3 ordinary = .ret (.error "unexpected OUT-C retained group") := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises i := i = 0
  honestAccepts i := (∀ (G : QB 64 → Dig) (tag : MTag) (g : StageGeom) (ordinary : List UInt8),
      (packOutOC (lrV2OC (L := 64)) tag g i ordinary).run G
        = packOutR ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 (liftH G) tag g i ordinary)
    ∧ ∀ (tag : MTag) (g : StageGeom) (ordinary : List UInt8),
      packOutOC (lrV2OC (L := 64)) tag g (i + 3) ordinary = .ret (.error "unexpected OUT-C retained group")

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, fun G tag g ordinary => packOutOC_run lrV2OC G tag g 0 ordinary,
    fun tag g ordinary => ncPackOut_missing tag g ordinary⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLEmitOut
