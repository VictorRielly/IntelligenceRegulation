/-
Review note N1 at the block frames (EmittedRunAccept piece 2, per-block readback), with the producer-output premises
of the block decoder discharged from the producer's own work.

1. `jValidates_shape` / `encodeBlock_shape` (route (a), a check the honest producer evaluates on its own output): the
   block writer `BlockWire.encodeInstalledJBlock` runs `jValidates` on the frame it is about to write; when it passes
   (and the geometry has no legacy opening, a public instance fact), the frame's core has `CoreShape`.
2. `blockProve_canon` (route (b), from what the honest producer emits): the owned block producer's frame has a
   canonical core: its slots by `SlotCanonLaw.proveLoop_canon` (a law of the slot data), its `M` opening by the `M`
   opener's law (`OpenerLaws.maskFrom_laws` at the installed opener, `blockProve_canonM`), the legacy openings empty.
3. `emitBlock_readback`: an emitted block frame decodes to the produced frame and the produced frame passes the
   installed decoded-block verifier on the stage-absorbed transcript, with the census append the run records.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotCanonLaw
import ZK60Formal.Lib.SegmentRun.JHonest.EmittedBlockStep

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JHonest.BlockFrameProps

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Circuit (GF)

/-! ## 1. The writer's shape check -/

/-- **The block writer's own check gives the decoder's shape premise** at a geometry with no legacy opening. -/
theorem jValidates_shape (g : Geom) (cap : ℕ) (hnl : NoLegacy g)
    (f : JFrame) (h : jValidates g cap f = true) : CoreShape g (jCoreOf f) := by
  simp only [jValidates, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hsl, hz⟩, hq⟩, hp⟩, hc⟩, hcols⟩, -⟩, -⟩ := h
  obtain ⟨hv, hck, hag, hhg⟩ := hnl
  refine ⟨hsl, ?_, hq, hp, hc, fun col hcol => ?_, ?_, by simp [jCoreOf, emptyOZ, hag],
    by simp [jCoreOf, emptyOZ, hhg], ?_, ?_⟩
  · intro i p s t hpi hs ht
    have hmem : (p, (s, t)) ∈ f.slots.zip (g.slots.zip g.terms) := by
      apply List.mem_of_getElem?
      rw [List.getElem?_zip_eq_some]
      exact ⟨hpi, List.getElem?_zip_eq_some.mpr ⟨hs, ht⟩⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz _ hmem
    exact ⟨h1, h2, h3⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hcols col hcol
    exact ⟨h1, h2, h3⟩
  · intro o ho'
    simp only [jCoreOf, emptyOZ, List.mem_cons, List.not_mem_nil, or_false, or_self] at ho'
    subst ho'
    exact ⟨by rw [hv]; rfl, fun v hv' => by simp at hv', by rw [hck]; rfl, fun c hc' => by simp at hc'⟩
  · intro c hc'
    simp [jCoreOf, emptyOZ] at hc'
  · intro c hc'
    simp [jCoreOf, emptyOZ] at hc'

/-- The block writer passed its own check on the frame it wrote. -/
theorem encodeBlock_shape (H : HIn → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (f : JFrame)
    (binding start endTag : Dig) (wire : List UInt8) (hnl : NoLegacy g)
    (h : BlockWire.encodeInstalledJBlock H tag g rev2 k f binding start endTag = .ok wire) :
    g.slots.length = g.terms.length ∧ CoreShape g (jCoreOf f) := by
  unfold BlockWire.encodeInstalledJBlock at h
  rw [ex_bind_ok_iff] at h
  obtain ⟨lim, -, h⟩ := h
  split at h
  · cases h
  · rename_i hChecks
    have ⟨hgt, hv⟩ : g.slots.length = g.terms.length ∧ jValidates g BlockWire.blockTowerCap f = true := by
      simpa using hChecks
    exact ⟨hgt, jValidates_shape g _ hnl f hv⟩

/-! ## 2. The owned block producer's frame is canonical -/

private theorem liftedOk {A : Type} (x : Except Unit A) (y : A)
    (h : (match x with
      | Except.ok a => Except.ok a
      | Except.error _ => Except.error "joint block owned slot failed") = Except.ok y) :
    x = Except.ok y := by
  cases x with
  | error e => cases h
  | ok a =>
    change Except.ok (ε := String) a = Except.ok y at h
    exact congrArg (Except.ok (ε := Unit)) (Except.ok.inj h)

theorem emptyOZ_canon : HidingCanon emptyOZ :=
  ⟨fun v hv => by simp [emptyOZ] at hv, fun x hx => by simp [emptyOZ] at hx, fun c hc => by simp [emptyOZ] at hc⟩

/-- **The owned block producer's frame has a canonical core** for slot data with canonical words (a law of the data)
and an `M` opener emitting canonical words (a law of the opener). -/
theorem blockProve_canon {Source SrcC FP : Type} (H : HIn → Dig) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before : WireRun.RunState Source) (f : JFrame) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (hw : OwnedBlock.prove H J roots openers data k before = .ok (f, pairs, c, ending)) :
    CoreCanon (jCoreOf f) := by
  unfold OwnedBlock.prove at hw
  dsimp only at hw
  split at hw
  · cases hw
  · rw [ex_bind_ok_iff] at hw
    obtain ⟨u, -, hw⟩ := hw
    cases u
    split at hw
    · cases hw
    · simp only [ex_bind_ok_iff] at hw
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

/-- `blockProve_canon` at the installed `M` opener (`OpeningBackends.maskFrom` at the block's 23 slots, as in
`NativeWiring.algorithms`): the opener's law is `OpenerLaws.maskFrom_laws`. -/
theorem maskFrom_canon (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (S : ℕ) (M : ZK60.HonestOpen.MTable) :
    ∀ root fs t m, OpeningBackends.maskFrom H tag U hbij S M root fs t = .ok m → MaskCanon m :=
  fun root fs t m h => (OpenerLaws.maskFrom_laws H tag U hbij S M root fs t m h).1

/-! ## 3. The per-block readback -/

/-- The emitted block's state cuts, with the census the step records. -/
theorem emitBlock_census {Source : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (prove : WireRun.LocalBlock Source)
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (h : WireRun.emitBlock H tag bdig geom rev2 prove k before = .ok (after, frame)) :
    ∃ f ps cs tr,
      prove k { before with transcript := jStageAbsC H bdig k.val before.transcript } = .ok (f, ps, cs, tr) ∧
      BlockWire.encodeInstalledJBlock H tag (geom k) (rev2 k) k f before.binding
        (posTag H before.transcript) (posTag H tr) = .ok frame ∧
      after.joint.census = cs ∧ after.transcript = tr := by
  unfold WireRun.emitBlock at h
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
theorem emitBlock_readback {Source SrcC FP : Type} (H : HIn → Dig) (tag : MTag) (bdig : ℕ → Dig)
    (geom : Fin blocks → Geom) (rev2 : Fin blocks → Bool) (J : Fin blocks → JParams SrcC FP)
    (roots : Fin blocks → OwnedBlock.Roots) (openers : Fin blocks → OwnedBlock.Openers SrcC)
    (data : (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (J k).P (J k).P.endpointLogN))
    (k : Fin blocks) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hnl : NoLegacy (geom k)) (hdom : (geom k).maskDom ≤ 2 ^ 64)
    (hD : ∀ s x, SlotCanonLaw.DataCanon (data k s x))
    (hM : ∀ root fs t m, (openers k).mask root fs t = .ok m → MaskCanon m)
    (h : WireRun.emitBlock H tag bdig geom rev2 (OwnedBlock.prove H J roots openers data) k before =
      .ok (after, frame)) :
    ∃ f rows,
      BlockWire.decodeInstalledJBlock H tag (geom k) (rev2 k) k before.binding (posTag H before.transcript) frame =
        .ok (f, posTag H after.transcript) ∧
      jBlockVerify H (J k) k.val (jCoreOf f) (some f.tower) (jStageAbsC H bdig k.val before.transcript) =
        some (rows, after.transcript) ∧
      pushAll before.joint.census (.block k.val) rows = some after.joint.census := by
  obtain ⟨f, ps, cs, tr, hp, he, hcs, htr⟩ := emitBlock_census H tag bdig geom rev2 _ k before after frame h
  obtain ⟨-, hShape⟩ := encodeBlock_shape H tag (geom k) (rev2 k) k f _ _ _ frame hnl he
  have hCan := blockProve_canon H J roots openers data k _ f ps cs tr hD hM hp
  have hDec := BlockWire.decodeInstalledJBlock_of_encode H tag (geom k) (rev2 k) k f before.binding
    (posTag H before.transcript) (posTag H tr) frame hdom hCan hShape (EmittedBlockStep.packedMaskFits H tag _ f) he
  obtain ⟨rows, hVer, hPush⟩ := ReadbackBlock.writtenBlock_replay H J roots openers data k _ f ps cs tr hp
  refine ⟨f, rows, ?_, ?_, ?_⟩
  · rw [htr]; exact hDec
  · rw [htr]; exact hVer
  · rw [hcs]; exact hPush

/-! ## Witness and negative control -/

/-- A small no-legacy geometry: one slot of shape `(0, 0, 1)` with one term, one `M` column. -/
def smallGeom : Geom := ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨0, 0, 0, 0⟩, 0, 0, 0, 0, 2 ^ 22⟩

private def zDig : Dig := ⟨List.replicate 32 0, by simp⟩

/-- A frame the writer's check accepts at `smallGeom`. -/
def goodFrame : JFrame :=
  ⟨zDig, zDig, zDig, [⟨Fp2.zero, [], [Fp2.zero]⟩], ⟨[Fp2.zero], [Fp2.zero], [⟨0, [Fp.new 5], zDig, []⟩]⟩, [1]⟩

theorem smallGeom_noLegacy : NoLegacy smallGeom := ⟨rfl, rfl, rfl, rfl⟩

theorem goodFrame_validates : jValidates smallGeom 4 goodFrame = true := by decide

theorem goodFrame_shape : CoreShape smallGeom (jCoreOf goodFrame) :=
  jValidates_shape smallGeom 4 smallGeom_noLegacy goodFrame goodFrame_validates

/-- Negative control: an empty tower fails the writer's check. -/
theorem emptyTower_refused : jValidates smallGeom 4 { goodFrame with tower := [] } = false := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := JFrame
  premises f := f = goodFrame
  honestAccepts f := CoreShape smallGeom (jCoreOf f)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨goodFrame, rfl, goodFrame_shape⟩

end ZK60.Lib.SegmentRun.JHonest.BlockFrameProps
