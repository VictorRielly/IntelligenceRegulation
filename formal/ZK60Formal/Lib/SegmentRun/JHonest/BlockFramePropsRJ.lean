/-
Order b1 (c) of the J8 lane record (FINDING 12 ruling (a)), blocks, part 3: **the per-block readback at any leaf rule.**

The twins of `BlockFrameProps.encodeBlock_shape`, `blockProve_canon`, `maskFrom_canon`, `emitBlock_census` and
`emitBlock_readback` at the leaf-rule block emitter (`LeafRuleRun.emitBlockR lr`), the corrected block prover
(`LeafRuleRunC.ownedBlockProveRC lr H bad`) and the leaf-rule `M` opener (`LeafRuleProver.maskFromR lr`). Each proof is
its original's with the writer, reader and replay replaced by their twins (`BlockWireRJ`, `ReadbackBlockRJ`) and one
extra branch for the corrected prover's zero-denominator refusal (a completed block passed it). The leaf-free pieces
(`BlockFrameProps.jValidates_shape`, `emptyOZ_canon`, the private `liftedOk`, `SlotCanonLaw.proveLoop_canon`) are used
as they are.

* `encodeBlockR_shape`, `blockProveRC_canon`, `maskFromR_canon`, `emitBlockR_census`;
* **`emitBlockR_readback`**: an emitted corrected block frame decodes through `decodeInstalledJBlockR lr` to the
  produced frame, the frame passes `jBlockVerifyR lr` on the stage-absorbed transcript, and the rows append to the
  census the run records. Premises: public geometry facts (`NoLegacy`, `maskDom`), `DataCanon` of the slot data and the
  `M` opener's canonical words (met at the leaf-rule opener by `maskFromR_canon`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BlockFrameProps`' small frame has `CoreShape` at the small geometry
through `jValidates_shape` (the route `encodeBlockR_shape` takes); failure control: with an empty tower it does not
validate.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockWireRJ
import ZK60Formal.Lib.SegmentRun.JHonest.ReadbackBlockRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLawsRJ

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.BlockFramePropsRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockFrameProps (jValidates_shape emptyOZ_canon)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (maskFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (emitBlockR encodeInstalledJBlockR decodeInstalledJBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (ownedBlockProveRC)
open ZK60.Lib.SegmentRun.JHonest.BlockWireRJ (decodeInstalledJBlockR_of_encode packedMaskFitsR)
open ZK60.Lib.SegmentRun.JHonest.ReadbackBlockRJ (jBlockVerifyR writtenBlockR_replay)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftedOk from ZK60Formal.Lib.SegmentRun.JHonest.BlockFrameProps

/-- `blockProveRC_canon`'s `M` law at the leaf-rule opener (twin of `BlockFrameProps.maskFrom_canon`). -/
theorem maskFromR_canon (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (S : ℕ) (M : ZK60.HonestOpen.MTable) :
    ∀ root fs t m, maskFromR lr H tag U hbij S M root fs t = .ok m → MaskCanon m :=
  fun root fs t m h => (OpenerLawsRJ.maskFromR_laws lr H tag U hbij S M root fs t m h).1

/-- The block writer passed its own check on the frame it wrote. -/
theorem encodeBlockR_shape (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (wire : List UInt8) (hnl : NoLegacy g)
    (h : encodeInstalledJBlockR lr H tag g rev2 k f binding start endTag = .ok wire) :
    g.slots.length = g.terms.length ∧ CoreShape g (jCoreOf f) := by
  unfold encodeInstalledJBlockR at h
  rw [ex_bind_ok_iff] at h
  obtain ⟨lim, -, h⟩ := h
  split at h
  · cases h
  · rename_i hChecks
    have ⟨hgt, hv⟩ : g.slots.length = g.terms.length ∧ jValidates g BlockWire.blockTowerCap f = true := by
      simpa using hChecks
    exact ⟨hgt, jValidates_shape g _ hnl f hv⟩

/-- **The owned block producer's frame has a canonical core** for slot data with canonical words (a law of the data)
and an `M` opener emitting canonical words (a law of the opener). -/
theorem blockProveRC_canon {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (f : JFrame) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (hw : ownedBlockProveRC lr H bad J roots openers data k before = .ok (f, pairs, c, ending)) :
    CoreCanon (jCoreOf f) := by
  unfold ownedBlockProveRC at hw
  dsimp only at hw
  split at hw
  · cases hw
  · rw [ex_bind_ok_iff] at hw
    obtain ⟨u, -, hw⟩ := hw
    cases u
    split at hw
    · cases hw
    · split at hw
      · cases hw
      simp only [ex_bind_ok_iff] at hw
      obtain ⟨⟨slots, produced⟩, hLoop0, native, -, read, -, hw⟩ := hw
      split at hw
      · cases hw
      · simp only [ex_bind_ok_iff] at hw
        obtain ⟨m, hm, u, -, afterM, -, compactData, _, bytes, _, hw⟩ := hw
        cases u
        split at hw
        · simp only [Bind.bind, Except.bind] at hw
          split at hw
          · cases hw
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, -, -, -⟩ := hw
            let v := J k
            let ro := roots k
            let pre : Core := ⟨ro.a, ro.a, ro.m, [], ⟨[], [], []⟩, emptyOZ, emptyOZ⟩
            let bga := (jBga H v pre before.transcript).1
            let hdr : Core := { pre with hRoot := ro.h bga }
            let st : OwnedSchedule.SlotCursor :=
              ⟨[], {}, [], jHdr H v hdr before.transcript, before.owner.pairs, before.joint.census⟩
            have hLoop : OwnedSchedule.proveLoop H v.P (fun _ => v.P.endpointLogN) (selected k.val) (data k)
                before.owner.sourceSeal.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 v.P.geom.slots.length 0 st =
                .ok (slots, produced) := liftedOk _ _ hLoop0
            exact ⟨SlotCanonLaw.proveLoop_canon H _ _ _ _ _ _ _ _ _ hD _ _ _ _ _ hLoop, hM _ _ _ _ hm,
              emptyOZ_canon, emptyOZ_canon⟩
        · simp [Bind.bind, Except.bind] at hw

/-- The emitted block's state cuts, with the census the step records. -/
theorem emitBlockR_census {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (h : emitBlockR lr H tag bdig geom rev2 prove k before = .ok (after, frame)) :
    ∃ f ps cs tr,
      prove k { before with transcript := jStageAbsC H bdig k.val before.transcript } = .ok (f, ps, cs, tr) ∧
      encodeInstalledJBlockR lr H tag (geom k) (rev2 k) k f before.binding
        (posTag H before.transcript) (posTag H tr) = .ok frame ∧
      after.joint.census = cs ∧ after.transcript = tr := by
  unfold emitBlockR at h
  split at h
  · cases h
  · simp only [ex_bind_ok_iff] at h
    obtain ⟨⟨f, ps, cs, tr⟩, hp, raw, he, hf⟩ := h
    cases hf
    exact ⟨f, ps, cs, tr, hp, he, rfl, rfl⟩

/-- **Per-block readback** (EmittedRunAccept piece 2): an emitted owned block frame decodes to the produced frame
with the ending position tag, the produced frame passes the installed decoded-block verifier on the stage-absorbed
transcript, and the routed rows append to the census the run records. Premises: public geometry facts (`NoLegacy`,
`maskDom`), the slot data's canonicity law and the `M` opener's law; no producer-output premise. -/
theorem emitBlockR_readback {Source SrcC FP : Type} (lr : LeafRule) (H : HIn → Dig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hnl : NoLegacy (geom k)) (hdom : (geom k).maskDom ≤ 2 ^ 64)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (h : emitBlockR lr H tag bdig geom rev2 (ownedBlockProveRC lr H bad J roots openers data) k before =
      .ok (after, frame)) :
    ∃ f rows,
      decodeInstalledJBlockR lr H tag (geom k) (rev2 k) k before.binding (posTag H before.transcript) frame =
        .ok (f, posTag H after.transcript) ∧
      jBlockVerifyR lr H (J k) k.val (jCoreOf f) (some f.tower) (jStageAbsC H bdig k.val before.transcript) =
        some (rows, after.transcript) ∧
      pushAll before.joint.census (.block k.val) rows = some after.joint.census := by
  obtain ⟨f, ps, cs, tr, hp, he, hcs, htr⟩ := emitBlockR_census lr H tag bdig geom rev2 _ k before after frame h
  obtain ⟨-, hShape⟩ := encodeBlockR_shape lr H tag (geom k) (rev2 k) k f _ _ _ frame hnl he
  have hCan := blockProveRC_canon lr H bad J roots openers data k _ f ps cs tr hD hM hp
  have hDec := decodeInstalledJBlockR_of_encode lr H tag (geom k) (rev2 k) k f before.binding
    (posTag H before.transcript) (posTag H tr) frame hdom hCan hShape (packedMaskFitsR lr H tag _ f) he
  obtain ⟨rows, hVer, hPush⟩ := writtenBlockR_replay lr H bad J roots openers data k _ f ps cs tr hp
  refine ⟨f, rows, ?_, ?_, ?_⟩
  · rw [htr]; exact hDec
  · rw [htr]; exact hVer
  · rw [hcs]; exact hPush


/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a block frame; premise: it is `BlockFrameProps`' small frame; conclusion: its core has
`CoreShape` at the small geometry through the writer's check (`jValidates_shape`), and (failure control) the same frame
with an empty tower fails the writer's check. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JFrame
  premises f := f = BlockFrameProps.goodFrame
  honestAccepts f := CoreShape BlockFrameProps.smallGeom (jCoreOf f)
    ∧ jValidates BlockFrameProps.smallGeom 4 { f with tower := [] } = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨BlockFrameProps.goodFrame, rfl, jValidates_shape _ 4 BlockFrameProps.smallGeom_noLegacy _
    BlockFrameProps.goodFrame_validates, BlockFrameProps.emptyTower_refused⟩

end ZK60.Lib.SegmentRun.JHonest.BlockFramePropsRJ
