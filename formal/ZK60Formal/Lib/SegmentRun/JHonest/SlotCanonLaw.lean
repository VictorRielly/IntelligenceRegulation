/-
The canonicity law of the owned slot producer (review note N1, route (b): from what the honest slot prover emits),
replacing the interim premises `WriterShape.SlotsCanon` (IN-C) and `WriterShapeOut.SlotsCanonOut` (OUT-C) and
covering the block slot loop.

1. `DataCanon D`: a slot data's published scalar, round strategy and terminal words are canonical, at every input
   (a law of the slot data alone; no sum identity, no challenge, no verifier).
2. `slotProve_sp`, `jStSlotProve_canon`: every slot proof the shared prover returns is `slotSP` of its data, so its
   words are canonical under `DataCanon` (the round words through `scProve_canon`: each round's words are the
   strategy's, at challenges that are canonical by construction).
3. `ownSlotData_canon`: the owned selected-lane data (one terminal word replaced by the selected terminal's value)
   keeps `DataCanon`; `value_canon`: that value is canonical for every terminal and pair.
4. `proveLoop_canon`: every slot the owned loop emits is canonical; hence `slotsCanon_of_data` and
   `slotsCanonOut_of_data` discharge the two interim premises.
5. `slotData_canon`: the installed concrete slot data (`ConcreteSlots.slotData`) satisfies `DataCanon` for every
   input (scalar and round words are `ofK` images; private words are `ofK` images or the selected terminal's value).
   So no sum premise (`hsum` / `SlotSum`) is needed for canonicity: it is not a premise of this law.
6. `emitJIn_readbackN2`, `emitJOut_readbackN2`: the IN-C / OUT-C readbacks at the installed openers with the interim
   slot premises replaced by `DataCanon` of the slot data (an input law, met at the installed data by `slotData_canon`).

Non-vacuity: `wcanon_honestW` at a small instance; negative control `wcanon_bad`: a strategy whose first word is not
canonical violates `WCanon`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ConcreteSlots
import ZK60Formal.Lib.SegmentRun.JHonest.WriterShapeOut

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify
open ZK60.Circuit (GF)

/-! ## 1. Canonical round words -/

/-- A round strategy whose words are canonical at every canonical challenge. -/
def WCanon : (n : ℕ) → WProver n → Prop
  | 0, _ => True
  | n + 1, p => (∀ a ∈ p.1, a.Canon) ∧ ∀ r : Fp2, r.Canon → WCanon n (p.2 r)

theorem wcanon_of_whonest {K : Type} [Field K] [Algebra GF K] (U : K) (d : ℕ) :
    ∀ (n : ℕ) (p : WProver n) (f : (Fin n → K) → K), WHonest U d n p f → WCanon n p
  | 0, _, _, _ => trivial
  | n + 1, _, _, hp => ⟨hp.2.1, fun r hr => wcanon_of_whonest U d n _ _ (hp.2.2.2 r hr)⟩

/-- The honest prover's rounds are the strategy's words at the transcript's (canonical) challenges. -/
theorem scProve_canon (H : HIn → Dig) : ∀ (n : ℕ) (p : WProver n) (t : Tr), WCanon n p →
    ∀ s ∈ (scProve H n p t).1, ∀ a ∈ s, a.Canon
  | 0, _, _, _ => by simp [scProve]
  | n + 1, p, t, hp => by
    intro s hs
    have hs' : s ∈ p.1 :: (scProve H n (p.2 ((t.absorbFp2 H scLabel p.1).challengeFp2 H).1)
        ((t.absorbFp2 H scLabel p.1).challengeFp2 H).2).1 := hs
    rcases List.mem_cons.mp hs' with h | h
    · rw [h]
      exact hp.1
    · exact scProve_canon H n _ _ (hp.2 _ (canon_challengeFp2Of _)) s h

/-! ## 2. The shared slot prover -/

/-- **A slot data's words are canonical at every input** (a law of the data alone). -/
structure DataCanon {P : BlockParams} (D : SlotData P) : Prop where
  scalar : ∀ s hist acc df c, (D.scalar s hist acc df c).Canon
  strat : ∀ s hist acc df c, WCanon (slotN P s) (D.strat s hist acc df c)
  terms : ∀ s hist acc df c rho, ∀ x ∈ D.terms s hist acc df c rho, x.Canon

section Prover

variable (H : HIn → Dig) (P : BlockParams)

theorem slotSP_canon (D : SlotData P) (hD : DataCanon D) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (df : SlotDef) : SlotCanon (slotSP H P D s hist acc t df) :=
  ⟨hD.scalar _ _ _ _ _, fun r hr x hx => scProve_canon H _ _ _ (hD.strat _ _ _ _ _) r hr x hx,
    hD.terms _ _ _ _ _ _⟩

/-- A successful shared slot proof is `slotSP` of its data at the defined slot. -/
theorem slotProve_sp (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (sp : SlotProof) (r : SlotRec)
    (acc' : Acc) (t' : Tr) (h : slotProve H P D s hist acc t = .ok (sp, r, acc', t')) :
    ∃ df, sp = slotSP H P D s hist acc t df := by
  unfold slotProve at h
  split at h
  · cases h
  · rename_i df hdf
    split_ifs at h with hc hes
    cases hchk : Exec.Block.slotDefChecks P s acc df with
    | error e => simp [hchk] at h
    | ok u =>
      cases hhost : Exec.Block.hostedSum acc.scalars (slotSP H P D s hist acc t df).scalar df.hosted with
      | error e => simp [hchk, hhost] at h
      | ok claimed =>
        cases htab : Exec.Block.tabVals (Exec.Block.oneMinusProd ((slotRho H P D s hist acc t df).drop
            (slotShape P s).1)) ((slotRho H P D s hist acc t df).take (slotShape P s).1)
            (slotSP H P D s hist acc t df).terms df.tabs 0 with
        | error e => simp [hchk, hhost, htab] at h
        | ok vals =>
          simp only [hchk, hhost, htab, Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨df, h.1.symm⟩

/-- A successful J stage slot is a successful shared slot proof with the same slot proof. -/
theorem jStSlotProve_slot (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (x : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok x) :
    ∃ r a t', slotProve H P D s hist acc t = .ok (x.1, r, a, t') := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp r a t' hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨r, a, t', hslot⟩

theorem jStSlotProve_canon (D : SlotData P) (hD : DataCanon D) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (x : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok x) : SlotCanon x.1 := by
  obtain ⟨r, a, t', hs⟩ := jStSlotProve_slot H P D sel s hist acc t x h
  obtain ⟨df, hdf⟩ := slotProve_sp H P D s hist acc t x.1 r a t' hs
  rw [hdf]
  exact slotSP_canon H P D hD s hist acc t df

end Prover

/-! ## 3. The owned selected-lane data -/

theorem terminalExtend_canon (v m e : Fp2) : (terminalExtend v m e).Canon :=
  ⟨Fp.add_canon _ _, Fp.add_canon _ _⟩

theorem foldl_terminal_canon (z : Fp2) : ∀ (l : List Fp2) (v : Fp2), v.Canon →
    (l.foldl (fun v e => terminalExtend v z e) v).Canon
  | [], _, hv => hv
  | _ :: l, _, _ => foldl_terminal_canon z l _ (terminalExtend_canon _ _ _)

/-- The selected terminal's value is canonical, for every terminal and pair. -/
theorem value_canon (T : SelectedTerminal) (pair : Fp2) : (T.value pair).Canon := by
  unfold SelectedTerminal.value
  exact foldl_terminal_canon _ _ _ (terminalExtend_canon _ _ _)

theorem ownSlotData_canon {P : BlockParams} (D : Fp2 → SlotData P) (lane : Lane) (plane : List Fp) (pair : Fp2)
    (hD : DataCanon (D pair)) : DataCanon (OwnedSlot.ownSlotData P D lane plane pair) where
  scalar := hD.scalar
  strat := hD.strat
  terms := by
    intro s hist acc df c full x hx
    unfold OwnedSlot.ownSlotData at hx
    dsimp only at hx
    split at hx
    · exact hD.terms s hist acc df c full x hx
    · split at hx
      · exact hD.terms s hist acc df c full x hx
      · rcases List.mem_or_eq_of_mem_set hx with h | h
        · exact hD.terms s hist acc df c full x h
        · rw [h]
          exact value_canon _ _

/-! ## 4. The owned loop -/

private theorem map_ok {ε α β : Type} (f : α → β) (x : Except ε α) (y : β) (h : Except.map f x = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
variable (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
variable (stage : Stage) (beta gamma alpha : Fp2)

theorem ownedAdvance_canon (hD : ∀ s x, DataCanon (D s x)) (s : ℕ) (before next : OwnedSchedule.SlotCursor)
    (sp : SlotProof)
    (h : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    SlotCanon sp := by
  unfold OwnedSchedule.advance at h
  dsimp only at h
  split at h
  · obtain ⟨r, hr, hf⟩ := map_ok _ _ _ h
    have h1 : r.1 = sp := congrArg Prod.fst hf
    rw [← h1]
    exact jStSlotProve_canon H _ _ (hD s Fp2.zero) _ _ _ _ _ r hr
  · rename_i lane _
    obtain ⟨z, hz, hf⟩ := map_ok _ _ _ h
    have h1 : z.slot.1 = sp := congrArg Prod.fst hf
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    rw [← h1]
    exact jStSlotProve_canon H _ _ (ownSlotData_canon (D s) lane _ pair (hD s pair)) _ _ _ _ _ _ hj

/-- **Every slot the owned loop emits is canonical.** -/
theorem proveLoop_canon (hD : ∀ s x, DataCanon (D s x)) : ∀ n s before slots ending,
    OwnedSchedule.proveLoop H P elog sel D prepared stage beta gamma alpha n s before = .ok (slots, ending) →
    ∀ p ∈ slots, SlotCanon p
  | 0, s, before, slots, ending, h => by
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro p hp
    cases hp
  | n + 1, s, before, slots, ending, h => by
    simp only [OwnedSchedule.proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ownedAdvance_canon H P elog sel D prepared stage beta gamma alpha hD s before next _ hf
    · exact proveLoop_canon hD n (s + 1) next tail last hr p hm

end Loop

/-- **The interim IN-C premise, discharged** for every slot data with canonical words. -/
theorem slotsCanon_of_data (H : HIn → Dig) (V : IncV) (roots : EndpointSlotRoots)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (hD : ∀ ch s x, DataCanon (D ch s x)) : WriterShape.SlotsCanon H V roots D := by
  intro prepared pairs census t slots cur h
  unfold OwnedSchedule.ownedIncSlots at h
  dsimp only at h
  split at h
  · cases h
  · exact proveLoop_canon H _ _ _ _ _ _ _ _ _ (fun s x => hD _ s x) _ _ _ _ _ h

/-- **The interim OUT-C premise, discharged** for every slot data with canonical words. -/
theorem slotsCanonOut_of_data (H : HIn → Dig) (V : OutcV) (roots : EndpointSlotRoots)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN))
    (hD : ∀ s x, DataCanon (D s x)) : WriterShapeOut.SlotsCanonOut H V roots D := by
  intro prepared pairs census t slots cur h
  unfold OwnedSchedule.ownedOutcSlots at h
  dsimp only at h
  split at h
  · cases h
  · exact proveLoop_canon H _ _ _ _ _ _ _ _ _ hD _ _ _ _ _ h

/-! ## 5. The installed concrete slot data -/

section Concrete

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem privVals_canon (P : BlockParams) (cs : Block.Cm → Block.ZClaim → K) (rho es : List Fp2) :
    ∀ (tabs : List Tab), ∀ x ∈ ZK60.ProtocolClassify.stgPrivVals U hbij P cs rho es tabs, x.Canon
  | [] => fun x hx => by simp [ZK60.ProtocolClassify.stgPrivVals] at hx
  | .priv _ :: ts => fun x hx => by
    simp only [ZK60.ProtocolClassify.stgPrivVals, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ofK_canon U hbij _
    · exact privVals_canon P cs rho es ts x hx
  | .eq _ _ :: ts => fun x hx => by
    simp only [ZK60.ProtocolClassify.stgPrivVals] at hx
    exact privVals_canon P cs rho es ts x hx
  | .pub _ :: ts => fun x hx => by
    simp only [ZK60.ProtocolClassify.stgPrivVals] at hx
    exact privVals_canon P cs rho es ts x hx

theorem patchSelected_canon (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab)
    (rho es words : List Fp2) (hw : ∀ x ∈ words, x.Canon) :
    ∀ x ∈ ConcreteSlots.patchSelected sel plane pair tabs rho es words, x.Canon := by
  intro x hx
  unfold ConcreteSlots.patchSelected at hx
  split at hx
  · exact hw x hx
  · split at hx
    · exact hw x hx
    · split at hx
      · exact hw x hx
      · rcases List.mem_or_eq_of_mem_set hx with h | h
        · exact hw x h
        · rw [h]
          exact value_canon _ _

/-- **The installed concrete slot data has canonical words at every input**: scalar and round words are `ofK`
images, private words `ofK` images or the selected terminal's value. -/
theorem slotData_canon (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → K)
    (select : ℕ → Option Lane) (plane : Lane → List Fp) (M : ZK60.HonestOpen.MTable) (pair : Fp2) :
    DataCanon (ConcreteSlots.slotData U hbij P assign select plane M pair) where
  scalar := fun _ _ _ _ _ => ofK_canon U hbij _
  strat := fun _ _ _ _ _ => wcanon_of_whonest U _ _ _ _ (honestW_honest U hbij _ _ _)
  terms := fun _ hist _ df _ _ x hx =>
    patchSelected_canon _ _ _ _ _ _ _
      (privVals_canon U hbij P (assign hist) _ _ df.tabs) x hx

end Concrete

/-! ## 6. The endpoint readbacks with the slot premise discharged -/

/-- **`WriterShape.emitJIn_readbackN1` with the interim `SlotsCanon` discharged** by the slot data's canonicity law. -/
theorem emitJIn_readbackN2 {Source : Type} (H : HIn → Dig) (stmtD : Dig → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : ZK60.HonestOpen.Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (before after : WireRun.RunState Source) (frame : JRunInterface.Frame)
    (hA : WriterShape.TableOk tb.a) (hH : ∀ ch, WriterShape.TableOk (tb.h ch)) (hT : WriterShape.TableOk tok)
    (hblk : WriterShape.DimOf V.pub.lt V.blk) (hed : WriterShape.DimOf V.pub.epLogN V.ed)
    (henc : V.blk.encCols ≤ 2 ^ 64) (hedc : V.ed.encCols ≤ 2 ^ 64)
    (hD : ∀ ch s x, DataCanon (D ch s x))
    (hEmit : Bookends.emitJIn H stmtD tag (InWire.jInStageGeom V)
      (OwnedEndpoints.inc H V
        (OpeningBackends.endpointFrom H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
        (OpeningBackends.endpointFrom H tag U hbij V.lay.ns
          (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
        D epRoot (OpeningBackends.tokenFrom H tag V tok)) before = .ok (after, frame)) :
    ∃ seg rows,
      InWire.decodeInstalledJIn H tag (InWire.jInStageGeom V) epRoot before.binding
        (posTag H before.transcript) frame = .ok (seg, before.owner.sourceSeal.root, posTag H after.transcript) ∧
      jIncVerify H V epRoot seg
        (jBindRootC H stmtD before.binding before.owner.sourceSeal.root before.transcript) =
        .ok ((rows, []), after.transcript) ∧
      pushAll before.joint.census .inC rows = some after.joint.census :=
  WriterShape.emitJIn_readbackN1 H stmtD tag U hbij V tb tok D epRoot before after frame hA hH hT hblk hed henc hedc
    (slotsCanon_of_data H V _ D hD) hEmit

/-- **`WriterShapeOut.emitJOut_readbackN1` with the interim `SlotsCanonOut` discharged** by the slot data's
canonicity law. -/
theorem emitJOut_readbackN2 {PB Ω Source SrcC FP : Type}
    (A : InstalledProducer.WitnessAlgorithms Ω Source SrcC FP)
    (H : HIn → Dig) (P : WireVerify.PublicInstance PB) (ω : Ω)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P.output.bp P.output.bp.endpointLogN))
    (before : WireRun.RunState Source) (out : Bookends.FinalOut Source (List ZK60.B6b.TowerExec.SiteJ))
    (hA : WriterShape.TableOk tb.a) (hH : ∀ ch, WriterShape.TableOk (tb.h ch))
    (hblk : WriterShape.DimOf P.output.pub.lt P.output.blk) (henc : P.output.blk.encCols ≤ 2 ^ 64)
    (hD : ∀ s x, DataCanon (D s x))
    (hEmit : Bookends.emitJOut H P.maskTag (OutWire.jOutStageGeom P.output.pub P.output.geo.bLogN P.output.blk)
      OutWire.shield3bOutJointGeo WideExec.projectWide
      (InstalledProducer.attachVerified A H P.tags P.jointKey P.nttLog ω)
      (OwnedEndpoints.outc H P.output (WriterShapeOut.outAlgs H P U hbij tb).roots
        (WriterShapeOut.outAlgs H P U hbij tb).openings D) before = .ok out) :
    ∃ seg rows att,
      (ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub.runStepsPub H P).decodeOut out.frame before.binding
        (posTag H before.transcript) = some (seg, att, posTag H out.state.transcript) ∧
      att.bytes = out.finished.proof ∧
      jOutcVerify H P.output seg before.transcript = .ok ((rows, []), out.finished.afterEndpoint) ∧
      pushAll before.joint.census .outC rows = some out.finished.census ∧
      ZK60.B6b.TowerExec.jointVerifyX H P.tags (InstalledProducer.attachmentCfg P.jointKey P.nttLog)
        out.finished.afterEndpoint (A.sourceRoot before.owner.sourceSeal.source)
        out.finished.wide out.finished.proof = some out.state.transcript :=
  WriterShapeOut.emitJOut_readbackN1 A H P ω U hbij tb D before out hA hH hblk henc
    (slotsCanonOut_of_data H P.output _ D hD) hEmit

/-! ## Witness and negative control -/

/-- A one-round strategy with a canonical word. -/
def goodW : WProver 1 := ([Fp2.zero], fun _ => PUnit.unit)
/-- A one-round strategy whose word is not canonical (`c0 = 2^64 - 1 ≥ p`). -/
def badW : WProver 1 := ([⟨⟨UInt64.ofNat (2 ^ 64 - 1)⟩, ⟨0⟩⟩], fun _ => PUnit.unit)

theorem wcanon_good : WCanon 1 goodW :=
  ⟨fun a ha => by
    simp only [goodW, List.mem_singleton] at ha
    subst ha
    exact ⟨by decide, by decide⟩, fun _ _ => trivial⟩

theorem wcanon_bad : ¬ WCanon 1 badW := fun h => by
  have := (h.1 _ List.mem_cons_self).1
  revert this
  decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := WProver 1
  premises p := p = goodW
  honestAccepts p := WCanon 1 p

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨goodW, rfl, wcanon_good⟩

end ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw
