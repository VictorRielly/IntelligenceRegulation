/-
Installed-record twins of `EndpointWireReadback` (no existing file changed): review notes N4, N2 and N3.

1. N4, adapters to the installed run record (`JRunSoundClosure.RunPub.runStepsPub`):
   `runStepsPub_decodeIn_of_ok` and `runStepsPub_decodeOut_of_ok` turn the IN-C / OUT-C decoders' `.ok` results
   into the record's `decodeIn` / `decodeOut` fields (the `toOption` the installed verifier calls).
2. N2 + N4: `decodeJoint_of_jointVerifyX` (an accepted attached joint tower at `attachmentCfg` decodes under
   `shield3bOutJointGeo`), hence `emitJOut_readbackI`: `EndpointWireReadback.emitJOut_readback` at the installed
   joint geometry WITHOUT the `hJointDec` premise, concluding on `OutWire.decodeJointOut` itself (with the decoded
   attachment), and `emitJOut_readbackPub`: the same on `(runStepsPub H V).decodeOut` at the record's OUT-C geometry
   and stage tag.
3. N3, the installed /2 block tower's mask widths (`TowerBackend.blockFirstGeometry`): `blockGeom_huw` covers H's
   paired first fold (`commitRowsWith` at the union row cube's `uWords`), H's own cube, W2, W3 and W4 (vacuous,
   role `.w4`); corollaries `commitH_total` (H's commitment exists for every layout-checked row set),
   `commit_after_switch_block_w2/_w3/_w4`, and the joint source `commitJointSource_total` (uses the `.src` part of
   `shield3bOutJointGeo_huw`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the installed union cube's mask words are 15, H's own are 13 (so the
paired fold's obligation is a different number from H's own), both within width `2^20`; negative control
`narrowH_violates`: the same union cube over an H of width 8 violates the bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.EndpointWireReadback
import ZK60Formal.Lib.SegmentRun.JHonest.TowerBackend
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunPub

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.EndpointWireReadbackI

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (Role Shp JointGeo decodeJoint jointVerifyX FirstGeo)
open ZK60.J.Blk (shpAV2 shpHV2 laterV2 jCfgV2)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_decodeIn runStepsPub_decodeOut)

/-! ## 1. N4: the decoders' results at the installed run record -/

section Record

variable {PB : Type}

/-- An accepted IN-C decode IS the installed record's `decodeIn` field. -/
theorem runStepsPub_decodeIn_of_ok (H : HIn → Dig) (V : PublicInstance PB) (frame : List UInt8)
    (binding start : Dig) (seg : StageSeg) (root endTag : Dig)
    (h : InWire.decodeInstalledJIn H V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot binding start frame =
      .ok (seg, root, endTag)) :
    (runStepsPub H V).decodeIn frame binding start = some (seg, root, endTag) := by
  rw [runStepsPub_decodeIn]
  unfold InWire.decodeInstalledJInBytes
  rw [h]
  rfl

/-- An accepted OUT-C decode at the record's OUT-C geometry and stage tag IS the installed record's `decodeOut`. -/
theorem runStepsPub_decodeOut_of_ok (H : HIn → Dig) (V : PublicInstance PB) (frame : List UInt8)
    (binding start : Dig) (seg : StageSeg) (att : OutWire.DecodedOutAttachment) (endTag : Dig)
    (h : OutWire.decodeJointOut (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)
      OutWire.shield3bOutJointGeo
      (RetainedFrontier.expandOut H V.maskTag (OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))
      binding start frame = .ok (seg, att, endTag)) :
    (runStepsPub H V).decodeOut frame binding start = some (seg, att, endTag) := by
  rw [runStepsPub_decodeOut]
  dsimp only
  rw [h]
  rfl

end Record

/-! ## 2. N2 + N4: OUT-C readback at the installed joint geometry, `hJointDec` derived -/

/-- An accepted attached joint tower at the installed attachment configuration decodes its bytes under the
installed joint geometry (`jointVerify` decodes first). -/
theorem decodeJoint_of_jointVerifyX (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (t : Tr) (root : Dig) (w : List ZK60.B6b.TowerExec.SiteJ) (bytes : List UInt8) (t' : Tr)
    (h : jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog) t root w bytes = some t') :
    ∃ first tail, decodeJoint OutWire.shield3bOutJointGeo bytes = some (first, tail) := by
  unfold jointVerifyX ZK60.B6b.TowerExec.jointVerify at h
  have hg : (InstalledProducer.attachmentCfg key nttLog).geo = OutWire.shield3bOutJointGeo := rfl
  cases hd : decodeJoint OutWire.shield3bOutJointGeo bytes with
  | none => simp [hg, hd] at h
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- **OUT-C readback at the installed joint geometry, no decoder premise** (twin of
`EndpointWireReadback.emitJOut_readback` with `J := shield3bOutJointGeo`, `hJointDec` dropped): the emitted frame
decodes under `decodeJointOut` to the produced segment, the attached proof bytes WITH their decoded first rung and
tail, and the ending position tag; the stage verifier, census push and attached joint tower accept as before. -/
theorem emitJOut_readbackI {Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (tag : MTag) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (ω : Ω) (g : StageGeom)
    (V : OutcV) (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hEmit : Bookends.emitJOut H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before = .ok out)
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.outc H V roots openings D before = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths V.blk.path seg ∧
      CoreCanon seg.core ∧ CoreShape g.g seg.core ∧
      InWire.FirstColRoot H tag g.g.maskPath seg.core.maskOpen.columns seg.core.maskRoot ∧
      InWire.FirstColRoot H tag g.g.blk.path seg.core.aOpen.columns seg.core.aRoot ∧
      InWire.FirstColRoot H tag g.g.blk.path seg.core.hOpen.columns seg.core.hRoot) :
    ∃ seg rows first tail,
      OutWire.decodeJointOut g OutWire.shield3bOutJointGeo (RetainedFrontier.expandOut H tag g)
        before.binding (posTag H before.transcript) out.frame =
        .ok (seg, ⟨out.finished.proof, first, tail⟩, posTag H out.state.transcript) ∧
      jOutcVerify H V seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg, pairs, claims, ending, hOutc, hWrite⟩ :=
    Bookends.emitJOut_local H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      (OwnedEndpoints.outc H V roots openings D) before out hEmit
  obtain ⟨_, hFin, hEnc, _, _, hEndTr, _, _⟩ :=
    Bookends.writeJOutFrame_cuts H tag g OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω) before seg pairs claims ending out hWrite
  obtain ⟨hCenFin, _, hAfterEp, hAttach⟩ :=
    Bookends.finishJoint_trace WideExec.projectWide
      (InstalledProducer.attachVerified A H tags key nttLog ω)
      before.owner.sourceSeal.source pairs claims ending out.finished hFin
  obtain ⟨hPath, hCan, hSh, hM0, hA0, hH0⟩ := hSegProps seg pairs claims ending hOutc
  obtain ⟨rows, hVer, hPush⟩ :=
    ReadbackEndpoints.writtenOutc_replay H V roots openings D before seg pairs claims ending hPath hOutc
  have hCenEq : out.finished.census = claims := by
    unfold finishCensusProjection censusFinish at hCenFin
    split at hCenFin
    · split at hCenFin
      · exact (Option.some.inj hCenFin).symm
      · simp at hCenFin
    · simp at hCenFin
  have hJVer : jointVerifyX H tags (InstalledProducer.attachmentCfg key nttLog)
      out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
      out.finished.wide out.finished.proof = some out.finished.afterTower := by
    unfold InstalledProducer.attachVerified at hAttach
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hAttach
    obtain ⟨bytes, _, ended, hJv, hEq⟩ := hAttach
    obtain ⟨rfl, rfl⟩ := hEq
    rw [hAfterEp]
    exact hJv
  obtain ⟨first, tail, hJDec⟩ := decodeJoint_of_jointVerifyX H tags key nttLog _ _ _ _ _ hJVer
  have hDec := EndpointWireReadback.decodeJointOut_of_encode H tag g OutWire.shield3bOutJointGeo seg
    out.finished.proof before.binding (posTag H before.transcript) (posTag H out.finished.afterTower) out.frame
    first tail hgt hdom henc hCan hSh hJDec hM0 hA0 hH0 hEnc
  refine ⟨seg, rows, first, tail, ?_, ?_, ?_, ?_⟩
  · rw [hEndTr]; exact hDec
  · rw [hAfterEp]; exact hVer
  · rw [hCenEq]; exact hPush
  · rw [hEndTr]; exact hJVer

/-- **OUT-C readback on the installed record's `decodeOut`** (N4): `emitJOut_readbackI` at the public instance's
OUT-C stage geometry and stage tag. -/
theorem emitJOut_readbackPub {PB Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (P : PublicInstance PB) (ω : Ω)
    (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog P.output.bp P.output.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hgt : (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.slots.length =
      (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.terms.length)
    (hdom : (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.maskDom ≤ 2 ^ 64)
    (henc : (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.blk.encCols ≤ 2 ^ 64)
    (hEmit : Bookends.emitJOut H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H P.tags P.jointKey P.nttLog ω)
      (OwnedEndpoints.outc H P.output roots openings D) before = .ok out)
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.outc H P.output roots openings D before = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths P.output.blk.path seg ∧
      CoreCanon seg.core ∧ CoreShape (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g seg.core ∧
      InWire.FirstColRoot H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.maskPath
        seg.core.maskOpen.columns seg.core.maskRoot ∧
      InWire.FirstColRoot H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.blk.path
        seg.core.aOpen.columns seg.core.aRoot ∧
      InWire.FirstColRoot H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk).g.blk.path
        seg.core.hOpen.columns seg.core.hRoot) :
    ∃ seg rows att,
      (runStepsPub H P).decodeOut out.frame before.binding (posTag H before.transcript) =
        some (seg, att, posTag H out.state.transcript) ∧
      att.bytes = out.finished.proof ∧
      jOutcVerify H P.output seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      jointVerifyX H P.tags (InstalledProducer.attachmentCfg P.jointKey P.nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript := by
  obtain ⟨seg, rows, first, tail, hDec, hVer, hPush, hJ⟩ :=
    emitJOut_readbackI A H P.maskTag P.tags P.jointKey P.nttLog ω _ P.output roots openings D before out
      hgt hdom henc hEmit hSegProps
  exact ⟨seg, rows, ⟨out.finished.proof, first, tail⟩,
    runStepsPub_decodeOut_of_ok H P _ _ _ _ _ _ hDec, rfl, hVer, hPush, hJ⟩

/-! ## 3. N3: mask widths of the installed /2 block tower -/

/-- The installed block first-rung geometry, unfolded (`rfl`): A's and H's /2 source shapes and the tower's W2. -/
theorem blockFirstGeometry_eq (key : Dig) (nttLog : ℕ) :
    TowerBackend.blockFirstGeometry key nttLog = ⟨shpAV2, shpHV2, laterV2.w2⟩ := rfl

/-- The installed /2 block geometry's union row cube: `rowVars (36 + 40) = 7`, so `uWords = 15`. -/
theorem installedBlockGeom_uWords : (⟨shpAV2, shpHV2, laterV2.w2⟩ : FirstGeo).uWords = 15 := by decide

/-- **Every masked commitment of the installed /2 block tower fits one row** (`huw` of
`ProverCommit.commitRowsWith_total` / `commit_after_switch`): H's paired first fold at the union cube's `uWords`
(`ProverBlockTower.commitH`), H's own cube, W2, W3, and W4 (role `.w4`, vacuous). A is unmasked (role `.a`). -/
theorem blockGeom_huw (key : Dig) (nttLog : ℕ) :
    let G := TowerBackend.blockFirstGeometry key nttLog
    (G.h.role ∈ [Role.h, .joint, .w2, .w3] → G.uWords ≤ G.h.width) ∧
    (G.h.role ∈ [Role.h, .joint, .w2, .w3] → G.h.maskWords ≤ G.h.width) ∧
    (laterV2.w2.role ∈ [Role.h, .joint, .w2, .w3] → laterV2.w2.maskWords ≤ laterV2.w2.width) ∧
    (laterV2.w3.role ∈ [Role.h, .joint, .w2, .w3] → laterV2.w3.maskWords ≤ laterV2.w3.width) ∧
    (laterV2.w4.role ∈ [Role.h, .joint, .w2, .w3] → laterV2.w4.maskWords ≤ laterV2.w4.width) ∧
    G.a.role = .a ∧ G.w2 = laterV2.w2 := by
  rw [blockFirstGeometry_eq]
  refine ⟨fun _ => by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide, fun h => ?_, by decide, rfl⟩
  exact absurd h (by decide)

/-- **H's paired first-fold commitment exists** for every row set passing the producer's layout check at the
union cube's mask words (`ProverBlockTower.commitH` at the installed geometry; salts and hash arbitrary). -/
theorem commitH_total (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (data pads : List Fp) (u : List Fp2) (salts : ℕ → Dig)
    (ok : ProverCommit.sourceRowsOkWith (TowerBackend.blockFirstGeometry key nttLog).h
      (TowerBackend.blockFirstGeometry key nttLog).uWords ⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ = true) :
    ∃ c, ProverBlockTower.commitH H tags (TowerBackend.blockFirstGeometry key nttLog) data pads u salts = some c ∧
      c.oracle.shape = shpHV2 ∧ c.oracle.salts = salts := by
  obtain ⟨o, ho, hs, hsalt⟩ := ProverCommit.commitRowsWith_total H tags _ _ _ salts ok (blockGeom_huw key nttLog).1
  refine ⟨⟨⟨data.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩, o⟩, ?_, hs, hsalt⟩
  unfold ProverBlockTower.commitH
  dsimp only
  rw [ho]
  rfl

/-- A layout-checked switch into the installed block W2 commits totally (no remaining `huw`). -/
theorem commit_after_switch_block_w2 (H : HIn → Dig) (tags : Role → MTag) (old : Shp)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows) (h : ProverCommit.switchPack old laterV2.w2 st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags laterV2.w2 src coins.salts = some o ∧
      o.shape = laterV2.w2 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h (fun _ => by decide)

/-- A layout-checked switch into the installed block W3 commits totally. -/
theorem commit_after_switch_block_w3 (H : HIn → Dig) (tags : Role → MTag) (old : Shp)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows) (h : ProverCommit.switchPack old laterV2.w3 st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags laterV2.w3 src coins.salts = some o ∧
      o.shape = laterV2.w3 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h (fun _ => by decide)

/-- A layout-checked switch into the installed block BASE (W4) commits totally. -/
theorem commit_after_switch_block_w4 (H : HIn → Dig) (tags : Role → MTag) (old : Shp)
    (st : ProverFold.RoundState) (u : List Fp2) (coins : ProverCommit.SwitchCoins)
    (src : ProverCommit.SourceRows) (h : ProverCommit.switchPack old laterV2.w4 st u coins = some src) :
    ∃ o, ProverCommit.commitRows H tags laterV2.w4 src coins.salts = some o ∧
      o.shape = laterV2.w4 ∧ o.salts = coins.salts :=
  ProverCommit.commit_after_switch H tags _ _ st u coins src h (fun _ => by decide)

/-- **The joint tower's source commitment exists** at the installed attachment configuration for every
layout-checked row set (uses the `.src` part of `EndpointWireReadback.shield3bOutJointGeo_huw`). -/
theorem commitJointSource_total (H : HIn → Dig) (tags : Role → MTag) (key : Dig) (nttLog : ℕ)
    (pads : List Fp) (u : List Fp2) (salts : ℕ → Dig) (words : List Fp)
    (ok : ProverCommit.sourceRowsOk OutWire.shield3bOutJointGeo.src
      ⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩ = true) :
    ∃ c, ProverTower.commitJointSource H tags (InstalledProducer.attachmentCfg key nttLog) pads u salts words = some c ∧
      c.oracle.shape = OutWire.shield3bOutJointGeo.src ∧ c.oracle.salts = salts := by
  obtain ⟨o, ho, hs, hsalt⟩ := ProverCommit.commitRowsWith_total H tags _ _ _ salts ok
    EndpointWireReadback.shield3bOutJointGeo_huw.1
  refine ⟨⟨⟨words.map Fp2.fromBase, pads.map Fp2.fromBase, u⟩, o⟩, ?_, hs, hsalt⟩
  unfold ProverTower.commitJointSource ProverTower.commitSource ProverCommit.commitRows
  rw [show (InstalledProducer.attachmentCfg key nttLog).geo.src = OutWire.shield3bOutJointGeo.src from rfl, ho]
  rfl

/-! ## 4. Non-vacuity and negative control -/

/-- H's own fold cube at /2 has 13 mask words: the paired fold's 15 is a different obligation. -/
theorem installedH_maskWords : shpHV2.maskWords = 13 := by decide

/-- Negative control: the installed union cube (15 mask words) over an H of width 8 violates the `huw` bound. -/
theorem narrowH_violates :
    ¬ ((⟨shpAV2, { shpHV2 with width := 8 }, laterV2.w2⟩ : FirstGeo).uWords ≤ 8) := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises ok := ok = true
  honestAccepts ok :=
    (if ok then
      (⟨shpAV2, shpHV2, laterV2.w2⟩ : FirstGeo).uWords = 15 ∧ shpHV2.maskWords = 13 ∧
        (⟨shpAV2, shpHV2, laterV2.w2⟩ : FirstGeo).uWords ≤ shpHV2.width ∧
        ¬ ((⟨shpAV2, { shpHV2 with width := 8 }, laterV2.w2⟩ : FirstGeo).uWords ≤ 8)
     else
      (⟨shpAV2, { shpHV2 with width := 8 }, laterV2.w2⟩ : FirstGeo).uWords ≤ 8)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, ⟨installedBlockGeom_uWords, installedH_maskWords, by decide, narrowH_violates⟩⟩

end ZK60.Lib.SegmentRun.JHonest.EndpointWireReadbackI
