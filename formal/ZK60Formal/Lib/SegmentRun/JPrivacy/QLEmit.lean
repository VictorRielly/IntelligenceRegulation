/-
The shared query-log model of the honest prover, part 26: the IN-C and block frame writers and their emitters.

* `groupPackOC` (`groupPackR lr`: the first column's leaf and path climb give the expected root, then the compact
  writer `QLFront.packOCR`), `writeGroupsOC`, **`encodeInJOC`** (`encodeInstalledJInR lr`);
* `packMaskOC` (`packMaskR lr`), **`encodeBlockJOC`** (`encodeInstalledJBlockR lr`);
* **`emitJInOC`** (`emitJInR lr`) and **`emitBlockOC`** (`emitBlockR lr`), generic in the stage's computation: their
  runs equal the spine's emitters whenever the stage computation's run is the spine's stage prover (`hp`), so the IN-C
  and block stage models of parts 16 and 23 plug in directly.

The emitters' query order: IN-C: the position tag of the incoming transcript (two queries on a clone), the bind
absorbs (statement digest, root), the stage, the frame writer, the position tag of the ending transcript; block: the
position tag of the incoming transcript, the two stage absorbs, the stage, the frame writer, the ending tag.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the group writer with no group at its index refuses with no query
(`ncGroups_missing`), and the empty group list writes nothing and returns its input (`ncGroups_nil`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOutC
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosOC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLEmit

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (State Frame Cursor)
open ZK60.Lib.SegmentRun.JHonest.InWire
open ZK60.J.Run (jTake)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC colLeafOC colLeafOC_run lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (packOCR packOCR_run)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (groupPackR writeGroupsR encodeInstalledJInR packMaskR
  encodeInstalledJBlockR emitJInR emitBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcFoldPathOC jcFoldPathOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_run)

/-! ## 1. The IN-C frame writer -/

section InW

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- The pure prefix of `groupPackR`: the extent, the clear part, the native part and its first column. -/
def gpPre (d : Group) (ordinary : List UInt8) :
    Except String ((List UInt8 × List UInt8) × Column) := do
  let extent ← groupBound d
  let (clear, native) ← jTake d.clear ordinary
  if native.length ≠ extent then .error "native opening length" else
    let (first, _) ← rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth native
    pure ((clear, native), first)

/-- **`groupPackR lr` by queries.** -/
def groupPackOC (tag : MTag) (d : Group) (ordinary : List UInt8) : OC (QB L) Dig (Except String (List UInt8)) :=
  match gpPre d ordinary with
  | .error e => .ret (.error e)
  | .ok (p, first) =>
    (colLeafOC lo tag first.col first.salt).bind fun leaf =>
    (jcFoldPathOC tag leaf first.j first.path).bind fun root =>
    ebind (packOCR lo tag d.columns root p.2) fun compact =>
    .ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      .ok (p.1 ++ leBytes 4 compact.length ++ compact))

theorem groupPackOC_run (G : QB L → Dig) (tag : MTag) (d : Group) (ordinary : List UInt8) :
    (groupPackOC lo tag d ordinary).run G = groupPackR lr (liftH G) tag d ordinary := by
  unfold groupPackOC groupPackR gpPre
  cases hb : groupBound d with
  | error e => rfl
  | ok extent =>
    simp only [Bind.bind, Except.bind]
    cases hj : jTake d.clear ordinary with
    | error e => rfl
    | ok p =>
      obtain ⟨clear, native⟩ := p
      dsimp only
      by_cases hn : native.length ≠ extent
      · rw [ite_eq_left hn, ite_eq_left hn]
        rfl
      rw [ite_eq_right hn, ite_eq_right hn]
      cases hr : rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth native with
      | error e => rfl
      | ok fr =>
        obtain ⟨first, rest⟩ := fr
        dsimp only [pure, Except.pure]
        rw [OC.run_bind, colLeafOC_run, OC.run_bind, jcFoldPathOC_run, ebind_run, packOCR_run]
        cases packR lr (liftH G) tag d.columns
          (foldPath (liftH G) tag (colLeafR lr (liftH G) tag first.col first.salt) first.j first.path) native with
        | error e => rfl
        | ok compact => rfl

/-- The pure prefix of one `writeGroupsR` step: the group, its plain bytes, the rest. -/
def wgPre (g : StageGeom) (i : ℕ) (raw : List UInt8) : Except String (Group × List UInt8 × List UInt8) := do
  let d ← match groupAt g i with
    | some d => .ok d
    | none => .error "unexpected IN-C retained group"
  let extent ← groupBound d
  let (plain, after) ← jTake (d.clear + extent) raw
  pure (d, plain, after)

/-- **`writeGroupsR lr` by queries.** -/
def writeGroupsOC (tag : MTag) (g : StageGeom) :
    List ℕ → List UInt8 → OC (QB L) Dig (Except String (List UInt8 × List UInt8))
  | [], raw => .ret (.ok ([], raw))
  | i :: rest, raw =>
    match wgPre g i raw with
    | .error e => .ret (.error e)
    | .ok (d, plain, after) =>
      ebind (groupPackOC lo tag d plain) fun compact =>
      ebind (writeGroupsOC tag g rest after) fun r => .ret (.ok (compact ++ r.1, r.2))

theorem writeGroupsOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) : ∀ (is : List ℕ) (raw : List UInt8),
    (writeGroupsOC lo tag g is raw).run G = writeGroupsR lr (liftH G) tag g is raw
  | [], raw => rfl
  | i :: rest, raw => by
    rw [writeGroupsOC, writeGroupsR]
    unfold wgPre
    cases groupAt g i with
    | none => rfl
    | some d =>
      simp only [Bind.bind, Except.bind]
      cases groupBound d with
      | error e => rfl
      | ok extent =>
        dsimp only
        cases jTake (d.clear + extent) raw with
        | error e => rfl
        | ok p =>
          obtain ⟨plain, after⟩ := p
          dsimp only [pure, Except.pure]
          rw [ebind_run, groupPackOC_run]
          cases groupPackR lr (liftH G) tag d plain with
          | error e => rfl
          | ok compact =>
            show OC.run G (ebind _ _) = _
            rw [ebind_run, writeGroupsOC_run G tag g rest after]
            cases writeGroupsR lr (liftH G) tag g rest after with
            | error e => rfl
            | ok r => rfl

/-- The pure prefix of `encodeInstalledJInR`: the header, the body and the bytes after them. -/
def eiPre (g : StageGeom) (s : StageSeg) (binding start endTag : Dig) :
    Except String (List UInt8 × List UInt8 × List UInt8) := do
  if !jInWireGeomOk g then .error "joint endpoint geometry does not match installed stage" else
  let _ ← validateStageWireShape g s
  let plain := encStage g binding start s endTag
  if plain.length ≠ g.len then .error "ordinary endpoint encoded extent" else
  let (header, afterHeader) ← jTake ZK60.J.Blk.runHeader plain
  let (body, afterBody) ← jTake (jInWirePrefix g - ZK60.J.Blk.runHeader) afterHeader
  pure (header, body, afterBody)

/-- The pure tail of `encodeInstalledJInR`. -/
def eiPost (g : StageGeom) (root : Dig) (header body : List UInt8) (pk : List UInt8 × List UInt8) :
    Except String (List UInt8) := do
  let (trailer, ending) ← jTake 32 pk.2
  let bytes := inEnvelope header body pk.1 trailer root
  if !ending.isEmpty || decide (jInWireLimit g < bytes.length) then .error "joint endpoint encoded extent"
  else pure bytes

/-- **`encodeInstalledJInR lr` by queries**: the pure prefix, the four groups' writer, the pure tail. -/
def encodeInJOC (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match eiPre g s binding start endTag with
  | .error e => .ret (.error e)
  | .ok (header, body, afterBody) =>
    ebind (writeGroupsOC lo tag g [0, 1, 2, 3] afterBody) fun pk => .ret (eiPost g root header body pk)

theorem encodeInJOC_run (G : QB L → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg) (root binding start endTag : Dig) :
    (encodeInJOC lo tag g s root binding start endTag).run G
      = encodeInstalledJInR lr (liftH G) tag g s root binding start endTag := by
  unfold encodeInJOC encodeInstalledJInR eiPre eiPost
  by_cases hg : (!jInWireGeomOk g) = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    rfl
  rw [ite_eq_right hg, ite_eq_right hg]
  simp only [Bind.bind, Except.bind]
  cases validateStageWireShape g s with
  | error e => rfl
  | ok u =>
    dsimp only
    by_cases hl : (encStage g binding start s endTag).length ≠ g.len
    · rw [ite_eq_left hl, ite_eq_left hl]
      rfl
    rw [ite_eq_right hl, ite_eq_right hl]
    cases jTake ZK60.J.Blk.runHeader (encStage g binding start s endTag) with
    | error e => rfl
    | ok p1 =>
      obtain ⟨header, afterHeader⟩ := p1
      dsimp only
      cases jTake (jInWirePrefix g - ZK60.J.Blk.runHeader) afterHeader with
      | error e => rfl
      | ok p2 =>
        obtain ⟨body, afterBody⟩ := p2
        dsimp only [pure, Except.pure]
        rw [ebind_run, writeGroupsOC_run]
        cases writeGroupsR lr (liftH G) tag g [0, 1, 2, 3] afterBody with
        | error e => rfl
        | ok pk => rfl

end InW

/-! ## 2. The block frame writer -/

section BlkW

open ZK60.Lib.SegmentRun.JHonest.BlockWire
open ZK60.J.Blk (JFrame jMagic jLimit jValidates)

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **`packMaskR lr` by queries.** -/
def packMaskOC (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match retainedMaskExtent g with
  | .error e => .ret (.error e)
  | .ok extent =>
    if (opening.columns.flatMap encColumn).length ≠ extent then .ret (.error "native opening length") else
    ebind (packOCR lo tag (maskColumns g) root (opening.columns.flatMap encColumn)) fun compact =>
    .ret (if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      .ok (encFp2s opening.q ++ encFp2s opening.prox ++ leBytes 4 compact.length ++ compact))

theorem packMaskOC_run (G : QB L → Dig) (tag : MTag) (g : Geom) (root : Dig) (opening : Block.MaskOpening) :
    (packMaskOC lo tag g root opening).run G = packMaskR lr (liftH G) tag g root opening := by
  unfold packMaskOC packMaskR
  cases retainedMaskExtent g with
  | error e => rfl
  | ok extent =>
    simp only [Bind.bind, Except.bind]
    by_cases hn : (opening.columns.flatMap encColumn).length ≠ extent
    · rw [ite_eq_left hn, ite_eq_left hn]
      rfl
    rw [ite_eq_right hn, ite_eq_right hn, ebind_run, packOCR_run]
    cases packR lr (liftH G) tag (maskColumns g) root (opening.columns.flatMap encColumn) with
    | error e => rfl
    | ok compact => rfl

/-- The pure tail of `encodeInstalledJBlockR`. -/
def ebPost (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) (limit : ℕ) (mask : List UInt8) :
    Except String (List UInt8) :=
  let bytes := jMagic ++ binding.toList ++ le64 (UInt64.ofNat segments) ++ le64 (UInt64.ofNat (k.val + 1)) ++
    start.toList ++ f.aRoot.toList ++ f.hRoot.toList ++ f.maskRoot.toList ++ f.slots.flatMap encSlot ++
      mask ++ leBytes 4 f.tower.length ++ f.tower ++ endTag.toList
  if limit < bytes.length then .error "joint classifier block exceeds expected extent" else .ok bytes

/-- **`encodeInstalledJBlockR lr` by queries.** -/
def encodeBlockJOC (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame) (binding start endTag : Dig) :
    OC (QB L) Dig (Except String (List UInt8)) :=
  match jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | .error e => .ret (.error e)
  | .ok limit =>
    if (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true then
      .ret (.error "joint compact block opening shape")
    else ebind (packMaskOC lo tag g f.maskRoot f.maskOpen) fun mask =>
      .ret (ebPost k f binding start endTag limit mask)

theorem encodeBlockJOC_run (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) :
    (encodeBlockJOC lo tag g rev2 k f binding start endTag).run G
      = encodeInstalledJBlockR lr (liftH G) tag g rev2 k f binding start endTag := by
  unfold encodeBlockJOC encodeInstalledJBlockR ebPost
  dsimp only
  cases jLimit g blocks (k.val + 1) rev2 blockTowerCap with
  | error e => rfl
  | ok limit =>
    simp only [Bind.bind, Except.bind]
    by_cases hv : (g.slots.length ≠ g.terms.length || !jValidates g blockTowerCap f) = true
    · rw [ite_eq_left hv, ite_eq_left hv]
      rfl
    rw [ite_eq_right hv, ite_eq_right hv, ebind_run, packMaskOC_run]
    cases packMaskR lr (liftH G) tag g f.maskRoot f.maskOpen with
    | error e => rfl
    | ok mask => rfl

end BlkW

/-! ## 3. The IN-C and block emitters, generic in the stage computation -/

section Emit

open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner BoundIn LocalEndpoint enterJIn)
open private stateAfter from ZK60Formal.Lib.SegmentRun.JHonest.Bookends
open ZK60.J.Blk (JFrame)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (ite_congr')

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {Source : Type}

/-- **`enterJIn` by queries**: the incoming position tag (two queries on a clone), then the bind absorbs. -/
def enterJInOC (stmtD : Dig → Dig) (s : State (Owner Source)) : OC (QB L) Dig (Except String (BoundIn Source)) :=
  if s.cursor = .inC ∧ s.root = none ∧ s.transcript.key.isSome = true then
    (posOC s.transcript).bind fun w =>
    (jOpsOC s.transcript (jBindOps (stmtD s.binding) s.owner.sourceSeal.root)).bind fun t =>
    .ret (.ok ⟨w, ⟨s.cursor, t, s.binding, some s.owner.sourceSeal.root, s.joint, s.owner⟩⟩)
  else .ret (.error "joint input must start unbound at the keyed IN-C cursor")

theorem enterJInOC_run (G : QB L → Dig) (stmtD : Dig → Dig) (s : State (Owner Source)) :
    (enterJInOC (L := L) stmtD s).run G = enterJIn (liftH G) stmtD s := by
  unfold enterJInOC enterJIn
  rw [apply_ite (OC.run G)]
  refine ite_congr' rfl (fun _ => ?_) fun _ => rfl
  rw [OC.run_bind, posOC_run, OC.run_bind, jOpsOC_run, ← jBindRootC_ops]
  rfl

/-- **`emitJInR lr` by queries**, at a stage computation `proveOC`. -/
def emitJInOC (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (before : State (Owner Source)) : OC (QB L) Dig (Except String (State (Owner Source) × Frame)) :=
  ebind (enterJInOC stmtD before) fun opened =>
  ebind (proveOC opened.state) fun r =>
  (posOC r.2.2.2).bind fun endTag =>
  ebind (encodeInJOC lo tag g r.1 opened.state.owner.sourceSeal.root opened.state.binding opened.wireStart endTag)
    fun frame => .ret (.ok (stateAfter opened.state Cursor.inC.next r.2.1 r.2.2.1 r.2.2.2, frame))

/-- **The IN-C emitter's run is `emitJInR lr`** whenever the stage computation's run is the stage prover. -/
theorem emitJInOC_run (G : QB L → Dig) (stmtD : Dig → Dig) (tag : MTag) (g : StageGeom)
    (proveOC : State (Owner Source) → OC (QB L) Dig (Except String (StageSeg × LivePairs × Census × Tr)))
    (prove : LocalEndpoint Source) (hp : ∀ st, (proveOC st).run G = prove st) (before : State (Owner Source)) :
    (emitJInOC lo stmtD tag g proveOC before).run G = emitJInR lr (liftH G) stmtD tag g prove before := by
  unfold emitJInOC emitJInR
  rw [ebind_run, enterJInOC_run]
  cases enterJIn (liftH G) stmtD before with
  | error e => rfl
  | ok opened =>
    show OC.run G (ebind _ _) = _
    rw [ebind_run, hp, QLBlock.hbE]
    dsimp only
    cases prove opened.state with
    | error e => rfl
    | ok r =>
      obtain ⟨seg, pairs, claims, ending⟩ := r
      rw [QLBlock.hbE]
      dsimp only
      show OC.run G (OC.bind _ _) = _
      rw [OC.run_bind, posOC_run, ebind_run, encodeInJOC_run]
      cases encodeInstalledJInR lr (liftH G) tag g seg opened.state.owner.sourceSeal.root opened.state.binding
        opened.wireStart (posTag (liftH G) ending) with
      | error e => rfl
      | ok frame => rfl

/-- **`emitBlockR lr` by queries**, at a block stage computation `proveOC`. -/
def emitBlockOC (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool)
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (k : Fin blocks) (before : WireRun.RunState Source) :
    OC (QB L) Dig (Except String (WireRun.RunState Source × Frame)) :=
  if before.cursor ≠ .block k ∨ before.root ≠ some before.owner.sourceSeal.root then
    .ret (.error "joint block requires its reached cursor and bound root")
  else
  (posOC before.transcript).bind fun start =>
  (jOpsOC before.transcript (jStageOps k.val (bdig k.val))).bind fun t =>
  ebind (proveOC k { before with transcript := t }) fun r =>
  (posOC r.2.2.2).bind fun endTag =>
  ebind (encodeBlockJOC lo tag (geom k) (rev2 k) k r.1 before.binding start endTag) fun bytes =>
  .ret (.ok (⟨(Cursor.block k).next, r.2.2.2, before.binding, before.root, ⟨r.2.1.next, r.2.2.1⟩,
    ⟨before.owner.sourceSeal, r.2.1⟩⟩, bytes))

/-- **The block emitter's run is `emitBlockR lr`** whenever the block stage computation's run is the block prover. -/
theorem emitBlockOC_run (G : QB L → Dig) (tag : MTag) (bdig : ℕ → Dig) (geom : Fin blocks → Geom)
    (rev2 : Fin blocks → Bool)
    (proveOC : Fin blocks → WireRun.RunState Source → OC (QB L) Dig (Except String (JFrame × LivePairs × Census × Tr)))
    (prove : WireRun.LocalBlock Source) (hp : ∀ k st, (proveOC k st).run G = prove k st) (k : Fin blocks)
    (before : WireRun.RunState Source) :
    (emitBlockOC lo tag bdig geom rev2 proveOC k before).run G
      = emitBlockR lr (liftH G) tag bdig geom rev2 prove k before := by
  unfold emitBlockOC emitBlockR
  rw [apply_ite (OC.run G)]
  refine ite_congr' rfl (fun _ => rfl) fun _ => ?_
  rw [OC.run_bind, posOC_run, OC.run_bind, jOpsOC_run, ← jStageAbsC_ops, ebind_run, hp]
  dsimp only
  cases prove k { before with transcript := jStageAbsC (liftH G) bdig k.val before.transcript } with
  | error e => rfl
  | ok r =>
    obtain ⟨f, pairs, census, ending⟩ := r
    rw [QLBlock.hbE]
    dsimp only
    show OC.run G (OC.bind _ _) = _
    rw [OC.run_bind, posOC_run, ebind_run, encodeBlockJOC_run]
    cases encodeInstalledJBlockR lr (liftH G) tag (geom k) (rev2 k) k f before.binding
      (posTag (liftH G) before.transcript) (posTag (liftH G) ending) with
    | error e => rfl
    | ok bytes => rfl

end Emit

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Fixture**: the empty group list writes nothing and returns its input, with no query. -/
theorem ncGroups_nil (tag : MTag) (g : StageGeom) (raw : List UInt8) :
    writeGroupsOC (lrV2OC (L := 64)) tag g [] raw = .ret (.ok ([], raw)) := rfl

/-- **Failure fixture**: a group index with no group refuses with no query. -/
theorem ncGroups_missing (tag : MTag) (g : StageGeom) (raw : List UInt8) :
    writeGroupsOC (lrV2OC (L := 64)) tag g [4] raw = .ret (.error "unexpected IN-C retained group") := rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises raw := raw = [1]
  honestAccepts raw := (∀ (tag : MTag) (g : StageGeom),
      writeGroupsOC (lrV2OC (L := 64)) tag g [] raw = .ret (.ok ([], raw)))
    ∧ ∀ (tag : MTag) (g : StageGeom),
      writeGroupsOC (lrV2OC (L := 64)) tag g [4] raw = .ret (.error "unexpected IN-C retained group")

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[1], rfl, fun tag g => ncGroups_nil tag g [1], fun tag g => ncGroups_missing tag g [1]⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.QLEmit
