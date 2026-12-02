/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 3, part 2: **J's stages IN-C and OUT-C, executable, and the
comparison with W16R2's** (the stage analogue of J6's `jBlockVerify_ok` and of J7's `jAccW_io`): the first half of
porting W16R2's stage results (`hIn`, `hOut`) onto J's run.

Read 2026-12-02 at head d2b1a6ce4 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed):
* `token_io/stage_in_c.rs:496-585`: `verify_joint` (`:496-512`: the pending claims and the boundary root must be
  empty), `verify_inner` with the joint handle: the closes count and the depth checks as W16R2's; the joint run's
  segment carries NO `B_in` root (`:536-538`) and the frame absorbs no `B` root (`:539-543`); `A`, `M`, `β, γ, α,
  r_emb`, `H`; the slot loop `run_slots_with` (`:244-266`): slot `SIC_QZC` (`= 1`, `:34`) runs with the census handle
  at lane `Out`; `M`, `A`, `H`, the input token endpoint as W16R2's; returns `oc` and no root;
* `token_io/stage_out_c.rs:741-825`: `verify_joint` (no `B_out` root, no pending claims), `verify_inner`: the
  segment has no closes and no `B` root (`:773-775`), the depth checks of `A`, `H`, `M` (`B_out`'s only with a close),
  the frame, `A`, `M`, `γ, α`, `H`; `run_slots_with` (`:436-458`): slot `SOC_IO` (`= 0`, `:55`) with the census handle
  at lane `In`; `M`; no claim on an output endpoint; `A`; `H`; then with no root: refused unless `ic` is empty
  (`:822-825`);
* `token_io.rs:1027-1150` (`run_stage_slot_inner`): the routing refusal (`:1031-1036`: exactly one private table of
  the selected lane, none of the other lane), then `pb-slot`, ..., `pb-term`, and per private table either
  `io.record(lane, slices, log, point, cd, cm, terminal)` (the selected lane's table) or `build_claim` pushed
  (`:1136-1147`): THE SAME values `build_claim` takes.

**The J7 kill line** (a stage's census push differs from what the stage proves) is NOT met: the record IN-C pushes is
`recordOf` of exactly the terminal, point and coefficients of the `B_in` claim W16R2's IN-C leaves pending
(`jIncVerify_ok`: every W16R2 output claim is `RecBy` a census record), and OUT-C's is that of the claim W16R2's OUT-C
opens on `B_out` (`jOutcVerify_ok`).

**What is proved.**
* `jStRoute`, `jStSlotStep`, `jStSlotsLoop`: the stage slot loop with the census handle at one selected slot and lane
  (`run_slots_with`, `run_stage_slot_inner`), at the stage's IO row widths (`stSlotsLoop`'s `elog`).
* `jSlotClaims_none`, `ioInv_slotClaims`, `jSlotClaims_get`, `slotClaims_get_congr`, **`jStSlotsLoop_sim`**: an
  accepting J stage slot loop is an accepting W16R2 stage slot loop (`stSlotsLoop`) from the same state, with the same
  records and transcript, its accumulator equal except on the selected lane's claims, and EVERY W16R2 claim of that
  lane recorded (`IOInv`).
* `jIncVerify`, **`jIncVerify_ok`**: J's IN-C accepts only if W16R2's IN-C slot phase accepts on J's frame (no `B`
  root) and every W16R2 check after it holds with the same `A`, `H` and input endpoint claims, every W16R2 `B_in`
  claim is a census record, and the claims J leaves on an output endpoint are J's `oc`.
* `jOutcVerify`, **`jOutcVerify_ok`**: the same for OUT-C, with lane `In` and W16R2's `B_out` claims.
* **`stage_ioTrue_of_rec`**: a stage's recorded IO claims are TRUE under `ioSem` at the record's site when the census
  record is true of J's matrix; `jInc_io`, `jOutc_io`: on J's acceptance with `oc` (IN-C) or `ic` (OUT-C) empty and
  the stage's one census record true at site `0` (IN-C) or `53` (OUT-C), every W16R2 `B_in` (`B_out`) claim of the
  stage is true of J's plane `0` (`26`).
* `jStageSteps` (J1's `StageSteps` from `jIncVerify`, `jOutcVerify`), **`jrun_stages_io`**: on every trace of an
  accepted J run with these stages and a true census, W16R2's IN-C and OUT-C slot phases accept on J's frames with every
  `B_in` claim true of plane `0` and every `B_out` claim true of plane `26` (`RunTrace.census_spec`): the IO part of
  `hIn`/`hOut`, as `ioTrue_of_recs` is J6's `hEnd`.

**What remains for `hIn`/`hOut`**: W16R2's stage knowledge results (`RunStgShieldU1Run.lean`'s `shdU1_inst_hdin_cl`,
`shdU1_inst_hdout`) are stated on W16R2's RUN (its `RtRun`, its kinds and extractors); carrying them to J needs the
stages' transcript contracts on J's run (`JRt.hin` for `jIncVerify`), J's run as their run object, and the stage
relations with their IO claims read from J's planes (`jrun_stages_io` gives the IO half).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunHdr
import ZK60Formal.StageVerifyExec

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.ProtocolClassify (ex_bind_ok_iff labRunStage labRunBlock)
open ZK60.J.Blk
open ZK60.Circuit (gP GF)

/-! ## 1. The stage slot loop with the census handle -/

section StSlots

variable (H : HIn → Dig)

/-- **The routing refusal of a stage slot with the census handle** (`token_io.rs:1031-1036`). -/
def jStRoute (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (t : Tr) : Except String Unit :=
  match sel with
  | some ln =>
    match P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
    | .ok df => if routeOk ln df.tabs then .ok () else .error "joint boundary: unexpected classifier stage terminal layout"
    | .error e => .error e
  | none => .ok ()

/-- **One stage slot, J's form** (`run_stage_slot_inner`, verifier side): the routing check, W16R2's `slotStep`, then
the claims with the selected lane's table RECORDED (`jSlotClaims`). -/
def jStSlotStep (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr) := do
  jStRoute H P sel s hist t
  let (r, acc', t') ← slotStep H P s hist sp acc t
  let df ← P.define s hist r.draws
  let (cl, recs) ← jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims []
  pure (r, { acc' with claims := cl }, recs, t')

/-- **`run_slots_with`**: the stage's slots in order at their IO row widths (`elog`), the census handle at the slots
`selOf` selects. -/
def jStSlotsLoop (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr →
      Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr)
  | recs, _, [], acc, ios, t => .ok (recs, acc, ios, t)
  | recs, s, sp :: sps, acc, ios, t =>
    match jStSlotStep H (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t with
    | .error e => .error e
    | .ok (r, acc', new, t') => jStSlotsLoop P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'

/-- An accepting J stage slot, decomposed. -/
theorem jStSlotStep_ok (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (r : SlotRec) (a : Acc) (new : List (Lane × TermClaim)) (t' : Tr)
    (h : jStSlotStep H P sel s hist sp acc t = .ok (r, a, new, t')) :
    jStRoute H P sel s hist t = .ok () ∧ ∃ a1 df cl, slotStep H P s hist sp acc t = .ok (r, a1, t')
      ∧ P.define s hist r.draws = .ok df
      ∧ jSlotClaims P sel r.rho r.es r.terms df.tabs 0 acc.claims [] = .ok (cl, new)
      ∧ a = { a1 with claims := cl } := by
  unfold jStSlotStep at h
  obtain ⟨u, hu, h⟩ := ex_bind_ok h
  obtain ⟨⟨r1, a1, t1⟩, hs, h⟩ := ex_bind_ok h
  obtain ⟨df, hdf, h⟩ := ex_bind_ok h
  obtain ⟨⟨cl, recs⟩, hcl, h⟩ := ex_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨hu, a1, df, cl, hs, hdf, hcl, rfl⟩

/-- Without a selected lane, J's claims loop is W16R2's. -/
theorem jSlotClaims_none (P : BlockParams) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim)),
      jSlotClaims P none rho es terms tabs k cl rs = .ok (slotClaims P rho es terms tabs k cl, rs)
  | [], _, _, _ => rfl
  | .priv p :: ts, k, cl, rs => by
    simp only [jSlotClaims, slotClaims]
    exact jSlotClaims_none P rho es terms ts (k + 1) _ rs
  | .eq pt st :: ts, k, cl, rs => by
    simp only [jSlotClaims, slotClaims]
    exact jSlotClaims_none P rho es terms ts k cl rs
  | .pub v :: ts, k, cl, rs => by
    simp only [jSlotClaims, slotClaims]
    exact jSlotClaims_none P rho es terms ts k cl rs

/-- Pushing the same claims onto both sides keeps the invariant. -/
theorem ioInv_slotClaims (Q P : BlockParams) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cW cJ : Claims4) (rs : List (Lane × TermClaim)), IOInv Q cW cJ rs →
      IOInv Q (slotClaims P rho es terms tabs k cW) (slotClaims P rho es terms tabs k cJ) rs
  | [], _, _, _, _, h => h
  | .priv p :: ts, k, cW, cJ, rs, h => by
    simp only [slotClaims]
    exact ioInv_slotClaims Q P rho es terms ts (k + 1) _ _ rs (h.push_both _ _)
  | .eq pt st :: ts, k, cW, cJ, rs, h => by
    simp only [slotClaims]
    exact ioInv_slotClaims Q P rho es terms ts k cW cJ rs h
  | .pub v :: ts, k, cW, cJ, rs, h => by
    simp only [slotClaims]
    exact ioInv_slotClaims Q P rho es terms ts k cW cJ rs h

theorem jClaims4_get_push_ne (c : Claims4) (cm cm' : Cm) (z : Block.ZClaim) (h : cm' ≠ cm) : (c.push cm' z).get cm = c.get cm := by
  cases cm <;> cases cm' <;> first | exact absurd rfl h | rfl

theorem jClaims4_get_push_congr (c c' : Claims4) (cm cm' : Cm) (z : Block.ZClaim) (h : c.get cm = c'.get cm) :
    (c.push cm' z).get cm = (c'.push cm' z).get cm := by
  cases cm <;> cases cm' <;> simp_all [Claims4.push, Claims4.get]

/-- W16R2's claims loop keeps the claims of one commitment equal. -/
theorem slotClaims_get_congr (P : BlockParams) (rho es terms : List Fp2) (cm : Cm) :
    ∀ (tabs : List Tab) (k : ℕ) (cJ cW : Claims4), cJ.get cm = cW.get cm →
      (slotClaims P rho es terms tabs k cJ).get cm = (slotClaims P rho es terms tabs k cW).get cm
  | [], _, _, _, h => h
  | .priv p :: ts, k, cJ, cW, h => by
    simp only [slotClaims]
    exact slotClaims_get_congr P rho es terms cm ts (k + 1) _ _ (jClaims4_get_push_congr _ _ _ _ _ h)
  | .eq pt st :: ts, k, cJ, cW, h => by
    simp only [slotClaims]
    exact slotClaims_get_congr P rho es terms cm ts k cJ cW h
  | .pub v :: ts, k, cJ, cW, h => by
    simp only [slotClaims]
    exact slotClaims_get_congr P rho es terms cm ts k cJ cW h

/-- **J's routed claims of every commitment but the selected lane's are W16R2's.** -/
theorem jSlotClaims_get (P : BlockParams) (ln : Lane) (rho es terms : List Fp2) (cm : Cm) (hcm : ioLane cm ≠ some ln) :
    ∀ (tabs : List Tab) (k : ℕ) (cJ cW : Claims4) (rs : List (Lane × TermClaim)) (cl : Claims4)
      (rs' : List (Lane × TermClaim)), jSlotClaims P (some ln) rho es terms tabs k cJ rs = .ok (cl, rs') →
      cJ.get cm = cW.get cm → cl.get cm = (slotClaims P rho es terms tabs k cW).get cm
  | [], k, cJ, cW, rs, cl, rs', h, he => by
    simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact he
  | .priv p :: ts, k, cJ, cW, rs, cl, rs', h, he => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    split_ifs at h with hl
    · split at h
      · have hne : p.cm ≠ cm := fun hc => hcm (hc ▸ hl)
        exact jSlotClaims_get P ln rho es terms cm hcm ts (k + 1) cJ _ _ cl rs' h
          (by rw [he, jClaims4_get_push_ne _ _ _ _ hne])
      · cases h
    · exact jSlotClaims_get P ln rho es terms cm hcm ts (k + 1) _ _ rs cl rs' h (jClaims4_get_push_congr _ _ _ _ _ he)
  | .eq pt st :: ts, k, cJ, cW, rs, cl, rs', h, he => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_get P ln rho es terms cm hcm ts k cJ cW rs cl rs' h he
  | .pub v :: ts, k, cJ, cW, rs, cl, rs', h, he => by
    simp only [jSlotClaims] at h
    simp only [slotClaims]
    exact jSlotClaims_get P ln rho es terms cm hcm ts k cJ cW rs cl rs' h he

/-- **An accepting J stage slot loop is an accepting W16R2 stage slot loop** (`stSlotsLoop`) from the same state, with
the census handle at slot `s0` and lane `ln`: the same records and transcript; the accumulators agree on every field
but the claims and on the claims of every commitment but lane `ln`'s; and every W16R2 claim of lane `ln` is J's or a
census record (`IOInv`, at slot `s0`'s row width). -/
theorem jStSlotsLoop_sim (P : BlockParams) (elog : ℕ → ℕ) (s0 : ℕ) (ln : Lane) (b g a : Fp2) :
    ∀ (sps : List SlotProof) (recs : List SlotRec) (s : ℕ) (accJ accW : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (recs' : List SlotRec) (accJ' : Acc) (ios' : List (Lane × TermClaim)) (t' : Tr),
      jStSlotsLoop H P elog (fun j => if j = s0 then some ln else none) b g a recs s sps accJ ios t
        = .ok (recs', accJ', ios', t') →
      accJ = { accW with claims := accJ.claims } → (∀ cm, ioLane cm ≠ some ln → accJ.claims.get cm = accW.claims.get cm)
      → IOInv (atLog P (elog s0)) accW.claims accJ.claims ios →
      ∃ accW', stSlotsLoop H P elog b g a recs s sps accW t = .ok (recs', accW', t')
        ∧ accJ' = { accW' with claims := accJ'.claims }
        ∧ (∀ cm, ioLane cm ≠ some ln → accJ'.claims.get cm = accW'.claims.get cm)
        ∧ IOInv (atLog P (elog s0)) accW'.claims accJ'.claims ios'
  | [], recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, he, hg, hio => by
    simp only [jStSlotsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨accW, rfl, he, hg, hio⟩
  | sp :: sps, recs, s, accJ, accW, ios, t, recs', accJ', ios', t', h, he, hg, hio => by
    simp only [jStSlotsLoop] at h
    split at h
    · cases h
    · rename_i r aJ1 new t1 hstep
      obtain ⟨-, a1, df, cl, hs, hdf, hcl, rfl⟩ := jStSlotStep_ok H _ _ s _ sp accJ t r aJ1 new t1 hstep
      rw [he] at hs
      obtain ⟨df', hdf', -, hsW⟩ := slotStep_withClaims H _ s _ sp _ t r a1 t1 accW.claims hs
      rw [hdf] at hdf'
      cases hdf'
      have hsW' : slotStep H (atLog P (elog s)) s (histOf b g a recs) sp accW t
          = .ok (r, { a1 with claims := slotClaims (atLog P (elog s)) r.rho r.es r.terms df.tabs 0 accW.claims }, t1) :=
        hsW
      have hres : (∀ cm, ioLane cm ≠ some ln →
          cl.get cm = (slotClaims (atLog P (elog s)) r.rho r.es r.terms df.tabs 0 accW.claims).get cm)
          ∧ IOInv (atLog P (elog s0)) (slotClaims (atLog P (elog s)) r.rho r.es r.terms df.tabs 0 accW.claims) cl
            (ios ++ new) := by
        by_cases hs0 : s = s0
        · subst hs0
          have hcl' : jSlotClaims (atLog P (elog s)) (some ln) r.rho r.es r.terms df.tabs 0 accJ.claims []
              = .ok (cl, new) := by
            simpa using hcl
          exact ⟨fun cm hcm => jSlotClaims_get _ ln _ _ _ cm hcm df.tabs 0 accJ.claims accW.claims [] cl new hcl'
            (hg cm hcm), jSlotClaims_io (atLog P (elog s)) (some ln) r.rho r.es r.terms ios df.tabs 0 accJ.claims
            accW.claims [] cl new hcl' (by simpa using hio)⟩
        · have hcl' : jSlotClaims (atLog P (elog s)) none r.rho r.es r.terms df.tabs 0 accJ.claims [] = .ok (cl, new) := by
            simpa [hs0] using hcl
          rw [jSlotClaims_none, Except.ok.injEq, Prod.mk.injEq] at hcl'
          obtain ⟨rfl, rfl⟩ := hcl'
          refine ⟨fun cm hcm => slotClaims_get_congr _ _ _ _ cm df.tabs 0 _ _ (hg cm hcm), ?_⟩
          rw [List.append_nil]
          exact ioInv_slotClaims _ _ _ _ _ df.tabs 0 _ _ ios hio
      obtain ⟨accW', hW, he', hg', hio''⟩ := jStSlotsLoop_sim P elog s0 ln b g a sps (recs ++ [r]) (s + 1)
        { a1 with claims := cl } { a1 with claims := slotClaims (atLog P (elog s)) r.rho r.es r.terms df.tabs 0 accW.claims }
        (ios ++ new) t1 recs' accJ' ios' t' h rfl hres.1 hres.2
      refine ⟨accW', ?_, he', hg', hio''⟩
      simp only [stSlotsLoop, hsW']
      exact hW

end StSlots

/-! ## 2. Stage IN-C with the census handle -/

section InC

variable (H : HIn → Dig) (V : IncV)

/-- The joint IN-C's frame (`stage_in_c.rs:539-543` with no `B_in` root): `pb-run-stage 0`, `pb-run-block`. -/
def jIncFrame (t : Tr) : Tr := (t.absorbU64 H labRunStage 0).absorb H labRunBlock V.pub.embDigest.toList

/-- The census handle of IN-C: slot `SIC_QZC = 1`, lane `Out`. -/
def jIncSel (s : ℕ) : Option Lane := if s = 1 then some .output else none

/-- **J's IN-C slot phase**: W16R2's head (`A`, `M`, `β, γ, α, r_emb`, `H`), then `run_slots_with`. -/
def jIncSlots (core : Core) (t : Tr) : Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr) :=
  jStSlotsLoop H (V.bp (incCtx V.pub (V.headCh H core t).1)) (incElog V.pub V.geo.bLogN) jIncSel Fp2.zero Fp2.zero
    Fp2.zero [] 0 core.slots {} [] (V.slotT H core t)

/-- **`stage_in_c::verify_inner` with the joint handle**: the census records, the claims left on an output endpoint
(`oc`, which `verify_joint` refuses unless empty), and the transcript. -/
def jIncVerify (epRoot : Dig) (seg : StageSeg) (t : Tr) :
    Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr) :=
  refuseIf (seg.closes.length ≠ 1) "classifier: stage IN-C's segment parts are not the run schedule's" >>= fun _ =>
  pathsDepth "stage IN-C A" V.blk.path 0 seg.core.aOpen.columns >>= fun _ =>
  pathsDepth "stage IN-C H" V.blk.path 0 seg.core.hOpen.columns >>= fun _ =>
  pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns >>= fun _ =>
  pathsDepth "input token endpoint" V.ed.path 0 (seg.closes.headD IncV.ozk0).columns >>= fun _ =>
  refuseIf (seg.bRoot.isSome = true) "classifier: stage IN-C boundary root disagrees with its schedule" >>= fun _ =>
  jIncSlots H V seg.core (jIncFrame H V t) >>= fun r =>
  refuseIf ((r.2.1.fs ++ r.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage IN-C: functional count differs from the declared schedule" >>= fun _ =>
  withPre "stage IN-C M: " (V.maskVerify H seg.core.maskRoot (r.2.1.fs ++ r.2.1.hostFs) seg.core.maskOpen r.2.2.2)
    >>= fun t5 =>
  V.checkOpening H .a r.2.1.claims.a t5 >>= fun _ =>
  withPre "stage IN-C A: " (V.pcsVerify H .a seg.core.aRoot r.2.1.claims.a seg.core.aOpen t5) >>= fun t6 =>
  V.checkOpening H .h (r.2.1.claims.h ++ [V.lay.logupSumClaim]) t6 >>= fun _ =>
  withPre "stage IN-C H (the LogUp sum claim is part of this opening): "
    (V.pcsVerify H .h seg.core.hRoot (r.2.1.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6) >>= fun t7 =>
  checkTokenEp H r.2.1.claims.inp V.geo.epDataRows V.pub.epN t7 >>= fun _ =>
  withPre "input token endpoint: " (V.epVerify H epRoot r.2.1.claims.inp (seg.closes.headD IncV.ozk0) t7) >>= fun t8 =>
  .ok ((r.2.2.1, r.2.1.claims.out), t8)

theorem jIncSel_eq : jIncSel = fun j => if j = 1 then some Lane.output else none := rfl

theorem ioLane_a : ioLane .a = none := rfl
theorem ioLane_h : ioLane .h = none := rfl

/-- **J's IN-C against W16R2's** (the kill-line comparison for IN-C): J's IN-C accepts only if its segment carries no
`B_in` root; W16R2's IN-C slot phase (`stSlotsLoop` at the stage's IO widths) accepts on J's frame with the same
records and transcript; every W16R2 check after it holds with the same `A`, `H` and input-endpoint claims (J's equal
W16R2's); every W16R2 claim on `B_in` is J's own `oc` or a census record of lane `Out` (at slot `SIC_QZC`'s width); and
the returned `oc` is J's. -/
theorem jIncVerify_ok (epRoot : Dig) (seg : StageSeg) (t : Tr) (ios : List (Lane × TermClaim)) (oc : List Block.ZClaim)
    (t' : Tr) (h : jIncVerify H V epRoot seg t = .ok ((ios, oc), t')) :
    seg.closes.length = 1 ∧ seg.bRoot = none
      ∧ ∃ (recs : List SlotRec) (accJ accW : Acc) (t4 t5 t6 t7 : Tr),
        stSlotsLoop H (V.bp (incCtx V.pub (V.headCh H seg.core (jIncFrame H V t)).1)) (incElog V.pub V.geo.bLogN)
          Fp2.zero Fp2.zero Fp2.zero [] 0 seg.core.slots {} (V.slotT H seg.core (jIncFrame H V t)) = .ok (recs, accW, t4)
        ∧ accJ.claims.a = accW.claims.a ∧ accJ.claims.h = accW.claims.h ∧ accJ.claims.inp = accW.claims.inp
        ∧ accJ.fs = accW.fs ∧ accJ.hostFs = accW.hostFs
        ∧ (∀ c ∈ accW.claims.out, c ∈ accJ.claims.out
          ∨ RecBy (atLog (V.bp (incCtx V.pub (V.headCh H seg.core (jIncFrame H V t)).1)) (incElog V.pub V.geo.bLogN 1))
            .output c ios)
        ∧ (accW.fs ++ accW.hostFs).length = V.lay.nFunctionals
        ∧ V.maskVerify H seg.core.maskRoot (accW.fs ++ accW.hostFs) seg.core.maskOpen t4 = .ok t5
        ∧ V.checkOpening H .a accW.claims.a t5 = .ok ()
        ∧ V.pcsVerify H .a seg.core.aRoot accW.claims.a seg.core.aOpen t5 = .ok t6
        ∧ V.checkOpening H .h (accW.claims.h ++ [V.lay.logupSumClaim]) t6 = .ok ()
        ∧ V.pcsVerify H .h seg.core.hRoot (accW.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6 = .ok t7
        ∧ checkTokenEp H accW.claims.inp V.geo.epDataRows V.pub.epN t7 = .ok ()
        ∧ V.epVerify H epRoot accW.claims.inp (seg.closes.headD IncV.ozk0) t7 = .ok t'
        ∧ oc = accJ.claims.out := by
  unfold jIncVerify at h
  simp only [ex_bind_ok_iff, refuseIf_ok_iff, withPre_ok, ne_eq, not_not, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟩, hcl, ⟨⟩, -, ⟨⟩, -, ⟨⟩, -, ⟨⟩, -, ⟨⟩, hbr, ⟨recs, accJ, ios1, t4⟩, hs, ⟨⟩, hfs, t5, h5, ⟨⟩, hcA, t6, h6,
    ⟨⟩, hcH, t7, h7, ⟨⟩, hep, t8, h8, hfin⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
  unfold jIncSlots at hs
  rw [jIncSel_eq] at hs
  obtain ⟨accW, hW, he, hg, hio⟩ := jStSlotsLoop_sim H _ _ 1 .output _ _ _ seg.core.slots [] 0 {} {} [] _ recs accJ _
    t4 hs rfl (fun _ _ => rfl) ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
  have ha := hg .a (by simp [ioLane_a])
  have hh := hg .h (by simp [ioLane_h])
  have hi := hg .inp (by simp [ioLane])
  simp only [Claims4.get] at ha hh hi
  have hfs' : accJ.fs = accW.fs := by rw [he]
  have hhf' : accJ.hostFs = accW.hostFs := by rw [he]
  refine ⟨hcl, hbr, recs, accJ, accW, t4, t5, t6, t7, hW, ha, hh, hi, hfs', hhf', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl⟩
  · intro c hc
    rcases hio.2 c hc with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
  · rw [← hfs', ← hhf']; exact hfs
  · rw [← hfs', ← hhf']; exact h5
  · rw [← ha]; exact hcA
  · rw [← ha]; exact h6
  · rw [← hh]; exact hcH
  · rw [← hh]; exact h7
  · rw [← hi]; exact hep
  · rw [← hi]; exact h8

end InC

/-! ## 3. Stage OUT-C with the census handle -/

section OutC

variable (H : HIn → Dig) (V : OutcV)

/-- The census handle of OUT-C: slot `SOC_IO = 0`, lane `In`. -/
def jOutcSel (s : ℕ) : Option Lane := if s = 0 then some .input else none

/-- **J's OUT-C slot phase** (`stage_out_c.rs:778-791`): `A`, `M`, `γ, α`, `H`, then `run_slots_with` (one row width). -/
def jOutcSlots (core : Core) (t : Tr) : Except String (List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr) :=
  let ch := ((absorbRoot H t labA core.aRoot V.bp.aRows V.bp.logCols).absorb H labM core.maskRoot.toList).challengeFp2Vec
    H 2
  match jStSlotsLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel (OutcV.bga ch.1).1 (OutcV.bga ch.1).2.1
      (OutcV.bga ch.1).2.2 [] 0 core.slots {} [] (absorbRoot H ch.2 labH core.hRoot V.bp.hRows V.bp.logCols) with
  | .ok r => .ok (ch.1, r)
  | .error e => .error e

/-- **`stage_out_c::verify_inner` with the joint handle** up to its last check: the census records, the claims on the
incoming endpoint (`ic`, refused unless empty by `:823`; J1 makes that check after), and the transcript. -/
def jOutcVerify (seg : StageSeg) (t : Tr) : Except String ((List (Lane × TermClaim) × List Block.ZClaim) × Tr) :=
  refuseIf (seg.closes.length ≠ 0 ∨ seg.bRoot.isSome = true)
    "classifier: stage OUT-C's segment parts are not the run schedule's" >>= fun _ =>
  pathsDepth "stage OUT-C A" V.blk.path 0 seg.core.aOpen.columns >>= fun _ =>
  pathsDepth "stage OUT-C H" V.blk.path 0 seg.core.hOpen.columns >>= fun _ =>
  pathsDepth "M" Block.W16R2.maskPath 0 seg.core.maskOpen.columns >>= fun _ =>
  jOutcSlots H V seg.core (V.frame H t) >>= fun r =>
  refuseIf ((r.2.2.1.fs ++ r.2.2.1.hostFs).length ≠ V.lay.nFunctionals)
    "token I/O stage OUT-C: functional count differs from the declared schedule" >>= fun _ =>
  withPre "stage OUT-C M: " (V.maskVerify H seg.core.maskRoot (r.2.2.1.fs ++ r.2.2.1.hostFs) seg.core.maskOpen
    r.2.2.2.2) >>= fun t5 =>
  refuseIf (r.2.2.1.claims.out ≠ []) "classifier stage OUT-C: a claim on an output endpoint (there is none)" >>= fun _ =>
  V.checkOpening H .a r.2.2.1.claims.a t5 >>= fun _ =>
  withPre "stage OUT-C A: " (V.pcsVerify H .a seg.core.aRoot r.2.2.1.claims.a seg.core.aOpen t5) >>= fun t6 =>
  V.checkOpening H .h (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) t6 >>= fun _ =>
  withPre "stage OUT-C H (the LogUp sum claim is part of this opening): "
    (V.pcsVerify H .h seg.core.hRoot (r.2.2.1.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6) >>= fun t7 =>
  .ok ((r.2.2.2.1, r.2.2.1.claims.inp), t7)

theorem jOutcSel_eq : jOutcSel = fun j => if j = 0 then some Lane.input else none := rfl

/-- **J's OUT-C against W16R2's** (the kill-line comparison for OUT-C): J's OUT-C accepts only if its segment has no
closes and no `B` root; W16R2's OUT-C slot phase (`StageFS.stageSlots`) accepts on the same frame with the same
challenges, records and transcript; every W16R2 check up to `B_out` holds with the same `A`, `H` and output claims;
every W16R2 claim on `B_out` (`claims.inp`) is J's own `ic` or a census record of lane `In`; the returned `ic` is J's. -/
theorem jOutcVerify_ok (seg : StageSeg) (t : Tr) (ios : List (Lane × TermClaim)) (ic : List Block.ZClaim) (t' : Tr)
    (h : jOutcVerify H V seg t = .ok ((ios, ic), t')) :
    seg.closes = [] ∧ seg.bRoot = none
      ∧ ∃ (ch : List Fp2) (recs : List SlotRec) (accJ accW : Acc) (t4 t5 t6 : Tr),
        StageFS.stageSlots H V.bp 2 OutcV.bga seg.core (V.frame H t) = .ok (ch, recs, accW, t4)
        ∧ accJ.claims.a = accW.claims.a ∧ accJ.claims.h = accW.claims.h ∧ accJ.claims.out = accW.claims.out
        ∧ accJ.fs = accW.fs ∧ accJ.hostFs = accW.hostFs
        ∧ (∀ c ∈ accW.claims.inp, c ∈ accJ.claims.inp ∨ RecBy V.bp .input c ios)
        ∧ (accW.fs ++ accW.hostFs).length = V.lay.nFunctionals
        ∧ V.maskVerify H seg.core.maskRoot (accW.fs ++ accW.hostFs) seg.core.maskOpen t4 = .ok t5
        ∧ accW.claims.out = []
        ∧ V.checkOpening H .a accW.claims.a t5 = .ok ()
        ∧ V.pcsVerify H .a seg.core.aRoot accW.claims.a seg.core.aOpen t5 = .ok t6
        ∧ V.checkOpening H .h (accW.claims.h ++ [V.lay.logupSumClaim]) t6 = .ok ()
        ∧ V.pcsVerify H .h seg.core.hRoot (accW.claims.h ++ [V.lay.logupSumClaim]) seg.core.hOpen t6 = .ok t'
        ∧ ic = accJ.claims.inp := by
  unfold jOutcVerify at h
  simp only [ex_bind_ok_iff, refuseIf_ok_iff, withPre_ok, ne_eq, not_or, not_not, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟩, ⟨hcl, hbr⟩, ⟨⟩, -, ⟨⟩, -, ⟨⟩, -, ⟨ch, recs, accJ, ios1, t4⟩, hs, ⟨⟩, hfs, t5, h5, ⟨⟩, hoc, ⟨⟩, hcA, t6,
    h6, ⟨⟩, hcH, t7, h7, hfin⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at hfin
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hfin
  unfold jOutcSlots at hs
  dsimp only at hs
  split at hs
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rw [jOutcSel_eq] at hloop
    obtain ⟨accW, hW, he, hg, hio⟩ := jStSlotsLoop_sim H V.bp (fun _ => V.bp.endpointLogN) 0 .input _ _ _ seg.core.slots
      [] 0 {} {} [] _ recs accJ _ t4 hloop rfl (fun _ _ => rfl)
      ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
    have ha := hg .a (by simp [ioLane_a])
    have hh := hg .h (by simp [ioLane_h])
    have ho := hg .out (by simp [ioLane])
    simp only [Claims4.get] at ha hh ho
    have hfs' : accJ.fs = accW.fs := by rw [he]
    have hhf' : accJ.hostFs = accW.hostFs := by rw [he]
    rw [stSlotsLoop_const] at hW
    refine ⟨List.eq_nil_of_length_eq_zero hcl, hbr,
      (((absorbRoot H (V.frame H t) labA seg.core.aRoot V.bp.aRows V.bp.logCols).absorb H labM
        seg.core.maskRoot.toList).challengeFp2Vec H 2).1, recs, accJ, accW, t4, t5, t6, ?_, ha, hh, ho, hfs', hhf', ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · unfold StageFS.stageSlots
      dsimp only
      split
      · rename_i r' hr'
        have e := hr'.symm.trans hW
        cases e
        rfl
      · rename_i e' he'
        have e := he'.symm.trans hW
        cases e
    · intro c hc
      rcases hio.1 c hc with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [← hfs', ← hhf']; exact hfs
    · rw [← hfs', ← hhf']; exact h5
    · rw [← ho]; exact hoc
    · rw [← ha]; exact hcA
    · rw [← ha]; exact h6
    · rw [← hh]; exact hcH
    · rw [← hh]; exact h7
  · cases hs

end OutC

/-! ## 4. A stage's IO claims are true when its census record is -/

section IOTrue

variable {K : Type} [Field K] [Algebra GF K]

/-- **A stage's recorded IO claims are TRUE** under `ioSem` at the record's site, when the census record is true of
J's matrix (`ioSem_of_record`). -/
theorem stage_ioTrue_of_rec (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (P : BlockParams) (s : ℕ) (ln : Lane) (tc : TermClaim) (ht : RecTrue U ev X (s, tc)) (c : Block.ZClaim)
    (hc : RecBy P ln c [(ln, tc)]) : ioSem U ev X s c = c.value.toK U := by
  obtain ⟨p, point, cd, cm, value, tc', rfl, hrec, hmem⟩ := hc
  simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hmem
  subst hmem
  exact ioSem_of_record U hU ev X s P p point cd cm value tc' hrec ht

/-- **IN-C's `B_in` claims are true of J's plane `0`**: on J's IN-C acceptance with `oc` empty (`verify_joint`) and its
one census record `(Out, t)` true at site `0`, every claim W16R2's IN-C leaves on `B_in` is true under `ioSem` at
site `0`. -/
theorem jInc_io (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (H : HIn → Dig) (V : IncV) (epRoot : Dig) (seg : StageSeg) (t t' : Tr) (tc : TermClaim)
    (h : jIncVerify H V epRoot seg t = .ok (([(.output, tc)], []), t')) (ht : RecTrue U ev X (0, tc)) :
    ∃ accW : Acc, (∃ recs t4, stSlotsLoop H (V.bp (incCtx V.pub (V.headCh H seg.core (jIncFrame H V t)).1))
        (incElog V.pub V.geo.bLogN) Fp2.zero Fp2.zero Fp2.zero [] 0 seg.core.slots {}
        (V.slotT H seg.core (jIncFrame H V t)) = .ok (recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.out, ioSem U ev X 0 c = c.value.toK U := by
  obtain ⟨-, -, recs, accJ, accW, t4, -, -, -, hW, -, -, -, -, -, hout, -, -, -, -, -, -, -, -, hoc⟩ :=
    jIncVerify_ok H V epRoot seg t _ _ t' h
  refine ⟨accW, ⟨recs, t4, hW⟩, fun c hc => ?_⟩
  rcases hout c hc with h1 | h1
  · rw [← hoc] at h1
    cases h1
  · exact stage_ioTrue_of_rec U hU ev X _ 0 .output tc ht c h1

/-- **OUT-C's `B_out` claims are true of J's plane `26`**: on J's OUT-C acceptance with `ic` empty and its one census
record `(In, t)` true at site `53`, every claim W16R2's OUT-C opens on `B_out` is true under `ioSem` at site `53`. -/
theorem jOutc_io (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (H : HIn → Dig) (V : OutcV) (seg : StageSeg) (t t' : Tr) (tc : TermClaim)
    (h : jOutcVerify H V seg t = .ok (([(.input, tc)], []), t')) (ht : RecTrue U ev X (ZK60.J.sites - 1, tc)) :
    ∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots H V.bp 2 OutcV.bga seg.core (V.frame H t) = .ok (ch, recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.inp, ioSem U ev X (ZK60.J.sites - 1) c = c.value.toK U := by
  obtain ⟨-, -, ch, recs, accJ, accW, t4, -, -, hW, -, -, -, -, -, hin, -, -, -, -, -, -, -, hic⟩ :=
    jOutcVerify_ok H V seg t _ _ t' h
  refine ⟨accW, ⟨ch, recs, t4, hW⟩, fun c hc => ?_⟩
  rcases hin c hc with h1 | h1
  · rw [← hic] at h1
    cases h1
  · exact stage_ioTrue_of_rec U hU ev X _ _ .input tc ht c h1

end IOTrue


/-! ## 5. J1's stages from these, and their IO claims on an accepted run -/

section Run

variable {SrcC Bytes Blk WideClaims JointProof : Type}

/-- **J1's `StageSteps` from J's executable stages**: IN-C (`jIncVerify`, its boundary root always `none` in the joint
run) and OUT-C (`jOutcVerify`), on the run transcript `Tr`, with W16R2's stage segments. -/
def jStageSteps (H : HIn → Dig) (Vi : IncV) (epRoot : Dig) (Vo : OutcV) :
    StageSteps (jSig SrcC Bytes StageSeg StageSeg Blk WideClaims JointProof) where
  inC seg t := match jIncVerify H Vi epRoot seg t with
    | .ok ((ios, oc), t') => some (t', ios, oc, none)
    | .error _ => none
  outC seg t := match jOutcVerify H Vo seg t with
    | .ok ((ios, ic), t') => some (t', ios, ic)
    | .error _ => none

variable {K : Type} [Field K] [Algebra GF K]

/-- **The stages' IO claims are true on an accepted J run with a true census** (the stage half of `hIn`/`hOut`'s IO
part, as `ioTrue_of_recs` is J6's `hEnd`): with J's stages as `jStageSteps`, on every trace of an accepted run whose
census is true of J's matrix `X`, W16R2's IN-C slot phase accepts on J's IN-C frame with every `B_in` claim true of
plane `0` (site `0`), and W16R2's OUT-C slot phase accepts on J's OUT-C frame with every `B_out` claim true of plane
`26` (site `53`). -/
theorem jrun_stages_io (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (H : HIn → Dig) (Vi : IncV) (epRoot : Dig) (Vo : OutcV)
    {E : Entry (jSig SrcC Bytes StageSeg StageSeg Blk WideClaims JointProof)}
    {R : RunSteps (jSig SrcC Bytes StageSeg StageSeg Blk WideClaims JointProof)}
    {B : BlockSteps (jSig SrcC Bytes StageSeg StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}
    {JT : ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ} {segs : List Bytes}
    (T : ZK60.J.RunTrace E R B (jStageSteps H Vi epRoot Vo) BT JT l segs) (hc : CensusTrue U ev X T.c) :
    (∃ accW : Acc, (∃ recs t4, stSlotsLoop H (Vi.bp (incCtx Vi.pub (Vi.headCh H T.inSeg.core
        (jIncFrame H Vi (R.bindRoot (R.state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN) Fp2.zero Fp2.zero
        Fp2.zero [] 0 T.inSeg.core.slots {} (Vi.slotT H T.inSeg.core (jIncFrame H Vi (R.bindRoot (R.state T.tr0) T.root
        T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.out, ioSem U ev X 0 c = c.value.toK U)
    ∧ (∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots H Vo.bp 2 OutcV.bga T.outSeg.core
        (Vo.frame H (T.st ZK60.J.blocks).1) = .ok (ch, recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.inp, ioSem U ev X (ZK60.J.sites - 1) c = c.value.toK U) := by
  obtain ⟨-, -, ⟨ti, hti, hmi⟩, ⟨tO, hto, hmo⟩, -⟩ := T.census_spec
  constructor
  · have h := T.hinC
    simp only [jStageSteps] at h
    cases hv : jIncVerify H Vi epRoot T.inSeg (R.bindRoot (R.state T.tr0) T.root T.tr0) with
    | error e => rw [hv] at h; cases h
    | ok r =>
      obtain ⟨⟨ios, oc⟩, t'⟩ := r
      rw [hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      rw [hti, T.hpending] at hv
      exact jInc_io U hU ev X H Vi epRoot T.inSeg _ T.tr1 ti hv (hc _ hmi)
  · have h := T.houtC
    simp only [jStageSteps] at h
    cases hv : jOutcVerify H Vo T.outSeg (T.st ZK60.J.blocks).1 with
    | error e => rw [hv] at h; cases h
    | ok r =>
      obtain ⟨⟨ios, ic⟩, t'⟩ := r
      rw [hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hto, T.hic] at hv
      exact jOutc_io U hU ev X H Vo T.outSeg _ T.tr2 tO hv (hc _ hmo)

end Run

end ZK60.J.Run
