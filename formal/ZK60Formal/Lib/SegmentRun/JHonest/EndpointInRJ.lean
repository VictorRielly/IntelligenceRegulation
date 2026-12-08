/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), IN-C: **the IN-C readback at any leaf rule.**

The twins of `EndpointWireReadback.emitJIn_readback`, `WriterShape.incSegProps` / `encodeJIn_validate` /
`emitJIn_readbackN1` and `SlotCanonLaw.emitJIn_readbackN2` at the leaf-rule IN-C emitter (`LeafRuleRun.emitJInR lr`)
and openers (`LeafRuleProver.endpointFromR lr`, `tokenFromR lr`). Each statement and proof is its original's with the
writer, the reader, the openers and `FirstColRoot` replaced by their leaf-rule twins (`InWireRJ`, `OpenerLawsRJ`);
the leaf-free pieces (`Bookends.enterJIn_cuts`, `ReadbackEndpoints.writtenInc_replay`, `WriterShape.validate_shape`,
`OpenerLaws.openMAH_cuts`, `SlotCanonLaw.slotsCanon_of_data`) are used as they are. The stage verifier `jIncVerify H V`
is generic in `V`: at S it is `shdP_incVR lrV2`, whose opening checks the owned producer has already run on its own
openings (`writtenInc_replay` replays them).

* `emitJInR_readback`, `incSegPropsR`, `encodeJInR_validate`, `emitJInR_readbackN1`;
* **`emitJInR_readbackN2`**: a completed leaf-rule IN-C step at the leaf-rule openers decodes through
  `decodeInstalledJInR lr` to the segment and the bound root, `jIncVerify` accepts it with the producer's ending
  transcript, and the census push is the producer's. Premises: DATA on the witness tables, public `Dim` facts, and
  `DataCanon` of the slot data (met at the installed data by `SlotCanonLaw.slotData_canon`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `InWire`'s small IN-C fixture geometry passes the writer's flag check
(`jInWireGeomOk`); failure control: with segment index `1` the leaf-rule writer refuses it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OpenerLawsRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SlotCanonLaw

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.EndpointInRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.HonestClassify (SlotData)
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (ex_bind_ok_iff)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (SlotsCanon TableOk DimOf validate_shape)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon slotsCanon_of_data)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (endpointFromR tokenFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (emitJInR encodeInstalledJInR decodeInstalledJInR)
open ZK60.Lib.SegmentRun.JHonest.InWireRJ (FirstColRootR decodeInstalledJInR_of_encode)
open ZK60.Lib.SegmentRun.JHonest.OpenerLawsRJ (maskFromR_laws pcsFromR_laws)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftLocal_ok from ZK60Formal.Lib.SegmentRun.JHonest.WriterShape
open private fStage from ZK60Formal.Lib.SegmentRun.JHonest.InWire

/-- A successful `Bookends.emitJIn` backed by `OwnedEndpoints.inc` simultaneously satisfies
the independent IN-C wire decoder (authenticating the token group against the statement's
`epRoot`, separate from the bound J root) AND `jIncVerify` + census `pushAll`. -/
theorem emitJInR_readback {Source : Type} (lr : LeafRule) (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    (V : IncV) (roots : EndpointSlotRoots) (openings : OwnedEndpoints.LocalOpenings)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (token : Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk)
    (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hgt : (InWire.jInStageGeom V).g.slots.length = (InWire.jInStageGeom V).g.terms.length)
    (hdom : (InWire.jInStageGeom V).g.maskDom ≤ 2 ^ 64)
    (henc : (InWire.jInStageGeom V).g.blk.encCols ≤ 2 ^ 64)
    (hEmit : emitJInR lr H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V roots openings D epRoot token) before = .ok (after, frame))
    (hSegProps : ∀ seg pairs c ending,
      OwnedEndpoints.inc H V roots openings D epRoot token
        ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
          before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ = .ok (seg, pairs, c, ending) →
      ReadbackEndpoints.EndPaths V.blk.path seg ∧
      pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns = .ok () ∧
      CoreCanon seg.core ∧ CoreShape (InWire.jInStageGeom V).g seg.core ∧
      List.Forall₂ CloseOk (InWire.jInStageGeom V).closes seg.closes ∧
      FirstColRootR lr H tag (InWire.jInStageGeom V).g.maskPath seg.core.maskOpen.columns seg.core.maskRoot ∧
      FirstColRootR lr H tag (InWire.jInStageGeom V).g.blk.path seg.core.aOpen.columns seg.core.aRoot ∧
      FirstColRootR lr H tag (InWire.jInStageGeom V).g.blk.path seg.core.hOpen.columns seg.core.hRoot ∧
      (∀ d k r oT, (InWire.jInStageGeom V).closes = [(d, k, r)] → seg.closes = [oT] →
        FirstColRootR lr H tag d.path oT.columns epRoot)) :
    ∃ seg rows,
      decodeInstalledJInR lr H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census := by
  unfold emitJInR at hEmit
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hEmit
  obtain ⟨opened, hEnter, ⟨seg, pairs, claims, ending⟩, hInc, raw, hEnc, hOk⟩ := hEmit
  obtain ⟨hStart, hRoot, hTr, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts H stmtD before opened hEnter
  have hState : opened.state =
      ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
        before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ := by
    cases hs : opened.state
    · simp only [hs] at hRoot hTr hBind hOwn hJoint
      have hCur : opened.state.cursor = before.cursor := by
        unfold Bookends.enterJIn at hEnter
        split at hEnter
        · cases hEnter; rfl
        · cases hEnter
      simp only [hs] at hCur
      subst hCur hTr hBind hRoot hJoint hOwn
      rfl
  rw [hState] at hInc
  obtain ⟨hPath, hTok, hCan, hSh, hCl, hM0, hA0, hH0, hT0⟩ := hSegProps seg pairs claims ending hInc
  obtain ⟨_, rows, hVer, hPush⟩ :=
    ReadbackEndpoints.writtenInc_replay H V roots openings D epRoot token _ seg pairs claims ending hPath hTok hInc
  have hPair : after = ⟨JRunInterface.Cursor.inC.next, ending, opened.state.binding, opened.state.root,
      ⟨pairs.next, claims⟩, ⟨opened.state.owner.sourceSeal, pairs⟩⟩ ∧ frame = raw := by
    have h1 := Except.ok.inj hOk
    exact ⟨congrArg Prod.fst h1.symm, congrArg Prod.snd h1.symm⟩
  obtain ⟨rfl, rfl⟩ := hPair
  have hDec := decodeInstalledJInR_of_encode lr H tag (InWire.jInStageGeom V) seg
    epRoot opened.state.owner.sourceSeal.root opened.state.binding opened.wireStart (posTag H ending) frame
    hgt hdom henc hCan hSh hCl hM0 hA0 hH0 hT0 hEnc
  rw [hOwn, hBind, hStart] at hDec
  exact ⟨seg, rows, hDec, hVer, hPush⟩

/-- **The installed IN-C opener's output** (route (b)): the paths pre-checks, the canonical opening words, and the
four first columns authenticating to the head's roots and to `epRoot`. -/
theorem incSegPropsR {Source : Type} (lr : LeafRule) (H : HIn → Dig) (tag : MTag) {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (V : IncV) (tb : OpeningBackends.StageTables)
    (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed)
    (hSlots : SlotsCanon H V (endpointFromR lr H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hw : OwnedEndpoints.inc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (tokenFromR lr H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    ReadbackEndpoints.EndPaths V.blk.path seg
      ∧ pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns = .ok ()
      ∧ CoreCanon seg.core
      ∧ (∀ o ∈ seg.closes, HidingCanon o)
      ∧ FirstColRootR lr H tag Block.W16R2.maskPath seg.core.maskOpen.columns seg.core.maskRoot
      ∧ FirstColRootR lr H tag V.blk.path seg.core.aOpen.columns seg.core.aRoot
      ∧ FirstColRootR lr H tag V.blk.path seg.core.hOpen.columns seg.core.hRoot
      ∧ (∀ oT, seg.closes = [oT] → FirstColRootR lr H tag V.ed.path oT.columns epRoot) := by
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, _, read, _, opened, ho, u, _, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hsl := hSlots _ _ _ _ slots written (liftLocal_ok _ _ _ hp)
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨mC, -, mP, mF⟩ := maskFromR_laws lr H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨hed', heq⟩ := hed
    obtain ⟨aC, -, aP, aF⟩ := pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk hbd hbq tb.a
      hA.1 hA.2 _ _ _ _ ha
    obtain ⟨hC, -, hP, hF⟩ := pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) V.blk hbd hbq _
      (hH _).1 (hH _).2 _ _ _ _ hh
    obtain ⟨tC, -, tP, tF⟩ := pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.epLogN V.ed) V.ed hed' heq tok
      hT.1 hT.2 _ _ _ _ hClose
    refine ⟨⟨aP "stage A" 0, hP "stage H" 0, mP "M" 0⟩, tP _ 0, ⟨hsl, mC, aC, hC⟩, ?_, mF, aF, hF, ?_⟩
    · intro o ho'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      rw [ho']
      exact tC
    · intro oT hoT
      cases (List.cons.inj hoT).1
      exact tF

/-! ## 3. The IN-C readback at the installed openers -/

/-- The IN-C writer's own shape check passed on the segment it wrote. -/
theorem encodeJInR_validate (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (root binding start endTag : Dig) (wire : List UInt8)
    (h : encodeInstalledJInR lr H tag g s root binding start endTag = .ok wire) :
    InWire.validateStageWireShape g s = .ok () := by
  unfold encodeInstalledJInR at h
  split at h
  · cases h
  · simp only [ex_bind_ok_iff] at h
    obtain ⟨u, hVal, -⟩ := h
    cases u
    exact hVal

/-- **`EndpointWireReadback.emitJIn_readback` at the installed openers with `hSegProps` discharged**: `EndPaths`,
the token's path check, `CoreCanon` (mask, `A`, `H`), the close's `HidingCanon` and every `FirstColRoot` by route (b)
(`incSegProps`); `CoreShape`, the close's `HidingShape` and `hgt` by route (a) (`validate_shape` of the producer's own
writer check). Remaining: DATA premises on the witness tables, public `Dim` facts, and the INTERIM `SlotsCanon`. -/
theorem emitJInR_readbackN1 {Source : Type} (lr : LeafRule) (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed)
    (henc : V.blk.encCols ≤ 2 ^ 64) (hedc : V.ed.encCols ≤ 2 ^ 64)
    (hSlots : SlotsCanon H V (endpointFromR lr H tag U hbij V.lay.ns
      (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots D)
    (hEmit : emitJInR lr H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V
        (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
        (endpointFromR lr H tag U hbij V.lay.ns
          (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
        D epRoot (tokenFromR lr H tag V tok)) before = .ok (after, frame)) :
    ∃ seg rows,
      decodeInstalledJInR lr H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census := by
  -- the segment the writer checked
  have hE := hEmit
  unfold emitJInR at hE
  simp only [ex_bind_ok_iff] at hE
  obtain ⟨opened, hEnter, ⟨seg0, pairs0, claims0, ending0⟩, hInc0, raw, hEnc, -⟩ := hE
  obtain ⟨-, hRoot, hTr, hBind, hOwn, hJoint⟩ := Bookends.enterJIn_cuts H stmtD before opened hEnter
  have hState : opened.state =
      ⟨before.cursor, jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript,
        before.binding, some before.owner.sourceSeal.root, before.joint, before.owner⟩ := by
    cases hs : opened.state
    · simp only [hs] at hRoot hTr hBind hOwn hJoint
      have hCur : opened.state.cursor = before.cursor := by
        unfold Bookends.enterJIn at hEnter
        split at hEnter
        · cases hEnter; rfl
        · cases hEnter
      simp only [hs] at hCur
      subst hCur hTr hBind hRoot hJoint hOwn
      rfl
  rw [hState] at hInc0
  have hVal := encodeJInR_validate lr H tag _ _ _ _ _ _ _ hEnc
  have hgeoA : (InWire.jInStageGeom V).g.maskDom ≤ 2 ^ 64 := by
    show Block.W16R2.maskDom ≤ 2 ^ 64
    decide
  obtain ⟨hgt, -, -, -⟩ := validate_shape _ _ hVal
  refine emitJInR_readback lr H stmtD tag V _ _ D epRoot _ before after frame hgt.symm hgeoA henc
    hEmit ?_
  intro seg pairs c ending hInc
  have hEq : seg = seg0 := by
    have h2 := hInc.symm.trans hInc0
    exact congrArg Prod.fst (Except.ok.inj h2)
  subst hEq
  obtain ⟨-, hsh, hcl, -⟩ := validate_shape _ _ hVal
  obtain ⟨hP, hTP, hCan, hCC, hM0, hA0, hH0, hT0⟩ :=
    incSegPropsR lr H tag U hbij V tb tok D epRoot _ seg pairs c ending hA hH hT hblk hed hSlots hInc
  refine ⟨hP, hTP, hCan, hsh, ?_, hM0, hA0, hH0, ?_⟩
  · change List.Forall₂ _ [(V.ed, 1, V.geo.epRows)] seg.closes at hcl
    change List.Forall₂ CloseOk [(V.ed, 1, V.geo.epRows)] seg.closes
    obtain ⟨o, os, ho, hos, hsplit⟩ := List.forall₂_cons_left_iff.mp hcl
    rw [List.forall₂_nil_left_iff] at hos
    subst hos
    rw [hsplit]
    exact List.Forall₂.cons ⟨hCC o (by rw [hsplit]; exact List.mem_cons_self), ho, hedc⟩ List.Forall₂.nil
  · intro d k r oT hd hoT
    change [(V.ed, 1, V.geo.epRows)] = [(d, k, r)] at hd
    obtain ⟨rfl, -⟩ := Prod.mk.inj (List.cons.inj hd).1
    exact hT0 oT hoT

/-- **`WriterShape.emitJIn_readbackN1` with the interim `SlotsCanon` discharged** by the slot data's canonicity law. -/
theorem emitJInR_readbackN2 {Source : Type} (lr : LeafRule) (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : ZK60.HonestOpen.Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed)
    (henc : V.blk.encCols ≤ 2 ^ 64) (hedc : V.ed.encCols ≤ 2 ^ 64)
    (hD : ∀ ch s x, DataCanon (D ch s x))
    (hEmit : emitJInR lr H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V
        (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
        (endpointFromR lr H tag U hbij V.lay.ns
          (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
        D epRoot (tokenFromR lr H tag V tok)) before = .ok (after, frame)) :
    ∃ seg rows,
      decodeInstalledJInR lr H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census :=
  emitJInR_readbackN1 lr H stmtD tag U hbij V tb tok D epRoot before after frame hA hH hT hblk hed henc hedc
    (slotsCanon_of_data H V _ D hD) hEmit


/-! ## Non-vacuity -/

/-- The small public IN-C fixture geometry of `InWire` with the segment index changed to `1`. -/
def badGeom : StageGeom := { fStage with index := 1 }

/-- Non-vacuity. Fixture: a stage geometry; premise: it is `InWire`'s small IN-C fixture geometry with segment index
`1`; conclusion: the unchanged fixture geometry passes the writer's flag check, and the leaf-rule writer refuses the
changed one whatever the segment, keys and leaf rule (failure control). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := StageGeom
  premises g := g = badGeom
  honestAccepts g := InWire.jInWireGeomOk fStage = true
    ∧ ∀ (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (s : StageSeg) (root binding start endTag : Dig),
      encodeInstalledJInR lr H tag g s root binding start endTag
        = .error "joint endpoint geometry does not match installed stage"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨badGeom, rfl, by decide, fun lr H tag s root binding start endTag => ?_⟩
  unfold encodeInstalledJInR
  have h : InWire.jInWireGeomOk badGeom = false := by decide
  simp [h]

end ZK60.Lib.SegmentRun.JHonest.EndpointInRJ
