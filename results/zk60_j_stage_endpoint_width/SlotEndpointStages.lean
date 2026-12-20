import SlotEndpointInstalled

set_option autoImplicit false

namespace SlotVerify.Endpoint.Stages

open ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.Exec.StageV
open ZK60.J.Blk (jSlotClaims)
open ZK60.J.Run (jIncFrame jIncSel jIncSlots jIncVerify jOutcSel jOutcSlots jOutcVerify jStRoute jStSlotStep jStSlotsLoop)
open SlotVerify.Endpoint.Prover (OnlyRouted routed_claims_width)
open SlotVerify.Endpoint.Installed (incRouted outcRouted)
open private eraseClaims slotBody_erased slotStep_body from SlotEndpointProjection

private abbrev StageState := SlotRec × Acc × List (Lane × TermClaim) × Tr

theorem verify_core_width (H : HIn → Dig) (P : BlockParams) (width s : Nat)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    (slotStep H (atLog P width) s hist sp acc t).map eraseClaims =
      (slotStep H P s hist sp acc t).map eraseClaims := by
  cases hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
  | error e => simp only [slotStep, hdf, bind, Except.bind]
  | ok df =>
    have hn : (atLog P width).define s hist (t.challengeFp2Vec H ((atLog P width).draws s)).1 = .ok df := hdf
    rw [slotStep_body H _ s hist sp acc t _ hn, slotStep_body H _ s hist sp acc t _ hdf,
      slotBody_erased, slotBody_erased]
    rfl

private def finishVerify (P : BlockParams) (sel : Option Lane) (s : Nat) (hist : Hist) (acc : Acc)
    (step : Except String (SlotRec × Acc × Tr)) : Except String StageState := do
  let (r, acc', t') ← step
  let df ← P.define s hist r.draws
  let (cl, recs) ← jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { acc' with claims := cl }, recs, t')

private theorem verifyFinish_erased (P : BlockParams) (sel : Option Lane) (s : Nat) (hist : Hist)
    (acc : Acc) (step : Except String (SlotRec × Acc × Tr)) :
    finishVerify P sel s hist acc (step.map eraseClaims) = finishVerify P sel s hist acc step := by
  cases step with
  | error e => rfl
  | ok out =>
    obtain ⟨r, a, t⟩ := out
    rfl

theorem stage_slot_width (H : HIn → Dig) (P : BlockParams) (width : Nat) (sel : Option Lane)
    (s : Nat) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (route : ∀ draws df, P.define s hist draws = .ok df → OnlyRouted sel df.tabs) :
    jStSlotStep H (atLog P width) sel s hist sp acc t = jStSlotStep H P sel s hist sp acc t := by
  have sameRoute : jStRoute H (atLog P width) sel s hist t = jStRoute H P sel s hist t := rfl
  change (jStRoute H (atLog P width) sel s hist t >>= fun _ =>
      finishVerify (atLog P width) sel s hist acc (slotStep H (atLog P width) s hist sp acc t)) =
    (jStRoute H P sel s hist t >>= fun _ => finishVerify P sel s hist acc (slotStep H P s hist sp acc t))
  rw [sameRoute, ← verifyFinish_erased (atLog P width), ← verifyFinish_erased P,
    verify_core_width]
  apply congrArg (fun x => jStRoute H P sel s hist t >>= fun _ => x)
  cases result : (slotStep H P s hist sp acc t).map eraseClaims with
  | error e => rfl
  | ok out =>
    obtain ⟨r, a, t'⟩ := out
    cases hd : P.define s hist r.draws with
    | error e => simp only [finishVerify, hd, bind, Except.bind]
    | ok df =>
      simp only [finishVerify, bind, Except.bind, hd]
      rw [routed_claims_width P width sel r.rho r.es r.terms df.tabs 0 acc.claims [] (route r.draws df hd)]

theorem stage_loop_width (H : HIn → Dig) (P : BlockParams) (old new : Nat → Nat) (sel : Nat → Option Lane)
    (route : ∀ s, new s = old s ∨ ∀ hist draws df, P.define s hist draws = .ok df → OnlyRouted (sel s) df.tabs)
    (beta gamma alpha : Fp2) (rs : List SlotRec) (s : Nat) (proofs : List SlotProof)
    (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr) :
    jStSlotsLoop H P new sel beta gamma alpha rs s proofs acc ios t =
      jStSlotsLoop H P old sel beta gamma alpha rs s proofs acc ios t := by
  induction proofs generalizing rs s acc ios t with
  | nil => rfl
  | cons sp rest ih =>
    have step : jStSlotStep H (atLog P (new s)) (sel s) s (histOf beta gamma alpha rs) sp acc t =
        jStSlotStep H (atLog P (old s)) (sel s) s (histOf beta gamma alpha rs) sp acc t := by
      cases route s with
      | inl same => rw [same]
      | inr hs =>
        exact stage_slot_width H (atLog P (old s)) (new s) (sel s) s (histOf beta gamma alpha rs)
          sp acc t (hs (histOf beta gamma alpha rs))
    simp only [jStSlotsLoop, step]
    split
    · rfl
    · exact ih _ _ _ _ _

private theorem same_base_width (H : HIn → Dig) (P : BlockParams) (width : Nat)
    (elog : Nat → Nat) (sel : Nat → Option Lane) (b g a : Fp2)
    (rs : List SlotRec) (s : Nat) (proofs : List SlotProof) (acc : Acc)
    (ios : List (Lane × TermClaim)) (t : Tr) :
    jStSlotsLoop H (atLog P width) elog sel b g a rs s proofs acc ios t =
      jStSlotsLoop H P elog sel b g a rs s proofs acc ios t := by
  induction proofs generalizing rs s acc ios t with
  | nil => rfl
  | cons sp rest ih =>
    simp only [jStSlotsLoop]
    have same : atLog (atLog P width) (elog s) = atLog P (elog s) := rfl
    rw [same]
    split
    · rfl
    · exact ih _ _ _ _ _

/-- Only the block-facing width is varied. The open token endpoint and
the stage's A/H/M opening callbacks are retained from the admitted instance. -/
def widthInc (V : IncV) (width : Nat) : IncV := { V with geo := { V.geo with bLogN := width } }

def widthOutc (V : OutcV) (width : Nat) : OutcV := { V with geo := { V.geo with bLogN := width } }

set_option maxHeartbeats 20000 in
private theorem widthInc_bp (V : IncV) (width : Nat) (cx : IncCtx) :
    (widthInc V width).bp cx = atLog (V.bp cx) width := by
  rfl

set_option maxHeartbeats 20000 in
private theorem widthOutc_bp (V : OutcV) (width : Nat) :
    (widthOutc V width).bp = atLog V.bp width := by
  rfl

set_option maxHeartbeats 25000 in
theorem inc_slots_width (H : HIn → Dig) (V : IncV) (width : Nat) (core : Core) (t : Tr) :
    jIncSlots H (widthInc V width) core t = jIncSlots H V core t := by
  have head : ((widthInc V width).headCh H core t).1 = (V.headCh H core t).1 := rfl
  have start : (widthInc V width).slotT H core t = V.slotT H core t := rfl
  unfold jIncSlots
  rw [head, start]
  change jStSlotsLoop H ((widthInc V width).bp (incCtx V.pub (V.headCh H core t).1))
      (incElog V.pub width) jIncSel Fp2.zero Fp2.zero Fp2.zero [] 0 core.slots {} [] (V.slotT H core t) =
    jStSlotsLoop H (V.bp (incCtx V.pub (V.headCh H core t).1))
      (incElog V.pub V.geo.bLogN) jIncSel Fp2.zero Fp2.zero Fp2.zero [] 0 core.slots {} [] (V.slotT H core t)
  rw [widthInc_bp]
  let bp := V.bp (incCtx V.pub (V.headCh H core t).1)
  rw [same_base_width]
  apply stage_loop_width
  intro s
  by_cases token : s = 0
  · exact Or.inl (by simp [incElog, token])
  · right
    intro hist draws df ok
    exact incRouted V _ s hist draws df ok token

set_option maxHeartbeats 25000 in
theorem outc_slots_width (H : HIn → Dig) (V : OutcV) (width : Nat) (core : Core) (t : Tr) :
    jOutcSlots H (widthOutc V width) core t = jOutcSlots H V core t := by
  let ch := ((absorbRoot H t labA core.aRoot V.bp.aRows V.bp.logCols).absorb H labM core.maskRoot.toList).challengeFp2Vec
    H 2
  let bga := OutcV.bga ch.1
  let start := absorbRoot H ch.2 labH core.hRoot V.bp.hRows V.bp.logCols
  have loop :
      jStSlotsLoop H V.bp (fun _ => width) jOutcSel bga.1 bga.2.1 bga.2.2 [] 0 core.slots {} [] start =
        jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel bga.1 bga.2.1 bga.2.2 [] 0 core.slots {} [] start :=
    stage_loop_width H V.bp _ _ jOutcSel
      (fun s => Or.inr (fun hist draws df ok => outcRouted V s hist draws df ok)) _ _ _ _ _ _ _ _ _
  unfold jOutcSlots
  change (match jStSlotsLoop H (widthOutc V width).bp (fun _ => width) jOutcSel bga.1 bga.2.1 bga.2.2
    [] 0 core.slots {} [] start with | .ok r => Except.ok (ch.1, r) | .error e => Except.error e) = _
  rw [widthOutc_bp, same_base_width, loop]
  rfl

theorem in_stage_width (H : HIn → Dig) (V : IncV) (width : Nat) (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    jIncVerify H (widthInc V width) epRoot seg t = jIncVerify H V epRoot seg t := by
  unfold jIncVerify
  have frame : jIncFrame H (widthInc V width) t = jIncFrame H V t := rfl
  rw [frame, inc_slots_width]
  rfl

theorem out_stage_width (H : HIn → Dig) (V : OutcV) (width : Nat) (seg : StageSeg) (t : Tr) :
    jOutcVerify H (widthOutc V width) seg t = jOutcVerify H V seg t := by
  unfold jOutcVerify
  have frame : (widthOutc V width).frame H t = V.frame H t := rfl
  rw [frame, outc_slots_width]
  rfl

end SlotVerify.Endpoint.Stages

#print axioms SlotVerify.Endpoint.Stages.stage_loop_width
#print axioms SlotVerify.Endpoint.Stages.in_stage_width
#print axioms SlotVerify.Endpoint.Stages.out_stage_width
