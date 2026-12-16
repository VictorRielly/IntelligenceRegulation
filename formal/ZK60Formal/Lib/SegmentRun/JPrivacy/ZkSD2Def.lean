/-
Route (b1), D110, piece [D], `D2`: the slot DEFINITIONS of an ACCEPTED owned slot loop, at fixed answer positions.

`slotProveFixedProg` refuses unless `define` returns a definition on the slot's history and draws; the history of an
owned slot loop holds only the earlier slots' draws, which are read from fixed answer positions. So at an accepted
loop every slot's definition is a function of the answers alone.

* `slotDr P u b s`: slot `s`'s `P.draws s` define draws for a step starting at `b`.
* `loopDr P u b s j`: the define draws of slots `s, .., s + j - 1` of a loop starting at `b`.
* `loopHist P u β γ α pre b s j`: the history slot `s + j` is defined on (`pre`: the draws of the cursor's earlier
  records).
* **`DefOk P u β γ α pre b s j`**: `define` succeeds on that history and slot `s + j`'s draws.
* **`ownedSlots_def`**: an owned slot loop of `m` slots whose fixed-answer result is `some` passes `DefOk` at every
  `j < m`.
* `loopDf`: the definition, read from the answers (the `define` result, or the empty definition on error);
  `loopDf_spec`: under `DefOk` it is the definition `define` returns.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `loopDr` at `j = 0` is empty and the history at an empty prefix holds
no draws; failure control (`nonVacuity_discriminates`): a slot with one draw has a nonempty draw list.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open JRunInterface (Frame)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg cBlkP)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg trAbsOpsFixedProg_ptLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageRunIn (jIncAssemble_none jBlkAssemble_none jOutcAssemble_none
  jHdrFixedProg_ptLen shieldConfigR_inc_stgSame shieldConfigR_blk_stgSame shieldConfigR_outc_stgSame)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg hiding nonVacuitySpec nonVacuity nonVacuity_discriminates
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Run (tail_some)
open private jIncFixedProgGen_res_eq jIncOpenEndProg_res_eq commitTableFixedProg_ptLen
  jBlkFixedProgGen_res_eq jBlkEndProg_res_eq jBlkBodyProg_res_eq jOutcFixedProgGen_res_eq jOutcOpenEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-! ## 1. Draw readers and the history -/

/-- Slot `s`'s define draws, for a step starting at `b`. -/
def slotDr (P : BlockParams) (u : ℕ → Dig) (b s : ℕ) : List Fp2 :=
  (List.range (P.draws s)).map fun k => challengeFp2Of (u (b + k))

/-- The define draws of slots `s, .., s + j - 1` of a loop starting at `b`. -/
def loopDr (P : BlockParams) (u : ℕ → Dig) (b s j : ℕ) : List (List Fp2) :=
  (List.range j).map fun i => slotDr P u (b + slotsFixedLen P s i) (s + i)

/-- The history slot `s + j` of a loop starting at `b` is defined on. -/
def loopHist (P : BlockParams) (u : ℕ → Dig) (beta gamma alpha : Fp2) (pre : List (List Fp2)) (b s j : ℕ) :
    Hist :=
  ⟨beta, gamma, alpha, pre ++ loopDr P u b s j⟩

/-- **`define` succeeds** at slot `s + j` of a loop starting at `b`, on its history and draws. -/
def DefOk (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2) (pre : List (List Fp2))
    (b s j : ℕ) : Prop :=
  ∃ df, (atLog P (elog (s + j))).define (s + j) (loopHist P u beta gamma alpha pre b s j)
    (slotDr P u (b + slotsFixedLen P s j) (s + j)) = .ok df

theorem slotsFixedLen_succ (P : BlockParams) (s j : ℕ) :
    slotsFixedLen P s (j + 1) = slotFixedLen P s + slotsFixedLen P (s + 1) j := rfl

theorem loopDr_succ (P : BlockParams) (u : ℕ → Dig) (b s j : ℕ) :
    loopDr P u b s (j + 1) = slotDr P u b s :: loopDr P u (b + slotFixedLen P s) (s + 1) j := by
  unfold loopDr
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun i _ => ?_)
  · rw [show slotsFixedLen P s 0 = 0 from rfl, Nat.add_zero, Nat.add_zero]
  · show slotDr P u (b + slotsFixedLen P s (i + 1)) (s + (i + 1)) =
      slotDr P u (b + slotFixedLen P s + slotsFixedLen P (s + 1) i) (s + 1 + i)
    rw [slotsFixedLen_succ]
    congr 1 <;> omega

/-! ## 2. One accepted owned slot step -/

private theorem jStTail_rec {P : BlockParams} {sel : Option Lane} {s : ℕ} {hist : Hist} {acc : Acc}
    {sp : SlotProof} {rec_ : SlotRec} {acc' : Acc} {t : Tr} {r : OwnedSlot.SlotRun}
    (h : jStTail P sel s hist acc (.ok (sp, rec_, acc', t)) = .ok r) : r.2.1 = rec_ := by
  unfold jStTail at h
  dsimp only at h
  rcases hd : P.define s hist rec_.draws with _ | df <;> rw [hd] at h
  · cases h
  dsimp only at h
  rcases hc : Blk.jSlotClaims P sel rec_.rho rec_.es rec_.terms df.tabs 0 acc.claims [] with _ | ⟨cl, new⟩ <;>
    rw [hc] at h
  · cases h
  cases h
  rfl

private theorem post_recs {P : BlockParams} {sel : Option Lane} {stage : Stage} {prepared : PreparedPairSource}
    {s : ℕ} {cur : SlotCursor} {beta gamma alpha : Fp2} {res : Option (SlotProof × SlotRec × Acc) × Tr}
    {p : SlotProof × SlotCursor}
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha res = some p) :
    ∃ sp rec_ acc', res.1 = some (sp, rec_, acc') ∧ p.2.recs = cur.recs ++ [rec_] := by
  rcases res with ⟨_ | ⟨sp, rec_, acc'⟩, t⟩
  · unfold ownedSlotPost at h
    cases h
  refine ⟨sp, rec_, acc', rfl, ?_⟩
  unfold ownedSlotPost at h
  dsimp only at h
  rcases hR : jStRouteX P sel s (histOf beta gamma alpha cur.recs) rec_.draws with _ | _ <;> rw [hR] at h
  · cases h
  dsimp only at h
  rcases hT : jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rec_, acc', t)) with _ | r <;>
    rw [hT] at h
  · cases h
  have hrr := jStTail_rec hT
  dsimp only at h
  cases sel with
  | none =>
    cases h
    show cur.recs ++ [r.2.1] = _
    rw [hrr]
  | some lane =>
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; show cur.recs ++ [r.2.1] = _; rw [hrr])

private theorem ite_some {α : Type} {c : Bool} {x : Option α} {p : α}
    (h : (if c = true then x else none) = some p) : c = true ∧ x = some p := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

/-- **An accepted owned slot step defined its slot on the cursor's history**, and the next cursor's records add the
step's draws. -/
theorem ownedSlotStep_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor}
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    (∃ df, (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs) (slotDr P u b s) = .ok df) ∧
      p.2.recs.map SlotRec.draws = cur.recs.map SlotRec.draws ++ [slotDr P u b s] := by
  unfold ownedSlotStepProg at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog s)) s) b
    (B1StageShape.slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  obtain ⟨_, h⟩ := ite_some h
  obtain ⟨sp, rec_, acc', hx, hrecs⟩ := post_recs h
  obtain ⟨df, _, _, _, hdef, _, _, _, hdr, _⟩ :=
    slotProveFixedProg_res_some Lq hL20 _ _ _ _ _ _ _ _ H u b sp rec_ acc' hx
  refine ⟨⟨df, hdef⟩, ?_⟩
  rw [hrecs, List.map_append, List.map_singleton, hdr]
  rfl

/-! ## 3. An accepted owned slot loop -/

/-- **An accepted owned slot loop of `m` slots defined every slot on the history of the earlier slots' draws.** -/
theorem ownedSlots_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (H : QB Lq → Dig) (u : ℕ → Dig) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (b : ℕ) {p : List SlotProof × SlotCursor},
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).res H u b).1 =
        some p →
      ∀ j, j < m → DefOk P elog u beta gamma alpha (cur.recs.map SlotRec.draws) b s j
  | 0, _, _, _, _, _, _ => fun j hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, active, s, cur, b, p, h => by
    unfold ownedSlotsFixedProg at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen P s) b
      (B1StageShape.ownedSlotStepProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur)] at h
    generalize hr : (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b
      = r at h
    rcases r with ⟨_ | ⟨sp, cur'⟩, t⟩
    · dsimp only at h
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m false
          (s + 1) _)] at h
      cases h
    · dsimp only at h
      have hstep := ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
        (p := (sp, cur')) (by rw [hr])
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m true
          (s + 1) cur')] at h
      generalize hrest : (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1)
        cur').res H u (b + slotFixedLen P s) = rest at h
      rcases rest with ⟨_ | ⟨sps, cur''⟩, t'⟩
      · cases h
      · have ih := ownedSlots_def hL20 P elog sel D prepared stage beta gamma alpha H u m true (s + 1) cur'
          (b + slotFixedLen P s) (p := (sps, cur'')) (by rw [hrest])
        intro j hj
        rcases j with _ | j
        · obtain ⟨df, hdf⟩ := hstep.1
          refine ⟨df, ?_⟩
          unfold loopHist
          rw [show loopDr P u b s 0 = [] from rfl, List.append_nil,
            show slotsFixedLen P s 0 = 0 from rfl, Nat.add_zero, Nat.add_zero]
          exact hdf
        · obtain ⟨df, hdf⟩ := ih j (by omega)
          refine ⟨df, ?_⟩
          have e1 : loopHist P u beta gamma alpha (cur.recs.map SlotRec.draws) b s (j + 1) =
              loopHist P u beta gamma alpha (cur'.recs.map SlotRec.draws) (b + slotFixedLen P s) (s + 1) j := by
            unfold loopHist
            rw [hstep.2, loopDr_succ, List.append_assoc, List.singleton_append]
          rw [e1, slotsFixedLen_succ, show s + (j + 1) = s + 1 + j by omega, ← Nat.add_assoc]
          exact hdf

/-! ## 4. The definition read from the answers -/

/-- The empty slot definition (the fallback where `define` fails). -/
def dfNone : SlotDef := ⟨[], fun _ => Fp2.zero, []⟩

/-- **Slot `s + j`'s definition read from the answers**: `define`'s result on the history and draws of the loop, or
the empty definition on error. -/
def loopDf (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2) (pre : List (List Fp2))
    (b s j : ℕ) : SlotDef :=
  match (atLog P (elog (s + j))).define (s + j) (loopHist P u beta gamma alpha pre b s j)
      (slotDr P u (b + slotsFixedLen P s j) (s + j)) with
  | .ok df => df
  | .error _ => dfNone

/-- Under `DefOk` the read definition IS `define`'s result. -/
theorem loopDf_spec {P : BlockParams} {elog : ℕ → ℕ} {u : ℕ → Dig} {beta gamma alpha : Fp2}
    {pre : List (List Fp2)} {b s j : ℕ} (h : DefOk P elog u beta gamma alpha pre b s j) :
    (atLog P (elog (s + j))).define (s + j) (loopHist P u beta gamma alpha pre b s j)
      (slotDr P u (b + slotsFixedLen P s j) (s + j)) = .ok (loopDf P elog u beta gamma alpha pre b s j) := by
  obtain ⟨df, hdf⟩ := h
  unfold loopDf
  rw [hdf]

/-! ## 5. The three stage kinds -/

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- An accepted IN-C slot program defined its four slots, at the configuration's own parameters. -/
theorem jIncSlotsProg_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jIncSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    ∀ j, j < 4 → DefOk (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) u
      Fp2.zero Fp2.zero Fp2.zero [] (b + treePtLen tidH + 3) 0 j := by
  have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  unfold jIncSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 167 (b + treePtLen tidH + 3)
      (h167 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 active 0 _)] at h
  dsimp only [PProg.res] at h
  exact ownedSlots_def hL20 _ _ _ _ _ _ _ _ _ H u 4 active 0 _ _ h

/-- **An accepted IN-C stage defined its four slots** on the head draws `incHeadCh`, at the configuration's own
parameters. -/
theorem jIncGen_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok active before).res H u base).1 =
      some p) :
    ∀ j, j < 4 → DefOk (C.input.bp (incCtx C.input.pub (incHeadCh tidA tidM u base)))
      (incElog C.input.pub C.input.geo.bLogN) u Fp2.zero Fp2.zero Fp2.zero [] (incSlotBase tidA tidM tidH base) 0 j := by
  rw [jIncFixedProgGen_res_eq hL20 cs tidA tidM tidH hdA hdM hdH C hStg s treeTok active before H u base
    _ rfl _ rfl _ rfl] at h
  rw [jIncOpenEndProg_res_eq hL20 C s before treeTok _ _ _ _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jIncAMHeadProg Lq hL20 cs tidA tidM C s
    ((jIncBindProg Lq hL20 C before).res H u base).2).res H u (base + 4) = rAM at h
  have hch : rAM.2.2.1 = incHeadCh tidA tidM u base := by
    rw [← hrAM]; exact jIncAMHeadProg_res_ch hL20 cs _ _ C s _ H u base
  generalize hrSl : (jIncSlotsProg Lq hL20 cs tidH C s before
    (active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub rAM.2.2.1))
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H u (base + 4 + jIncAMHeadLen tidA tidM) = rSl at h
  rcases hq : rSl.2.2.1 with _ | q
  · rw [hq] at h
    rw [jIncAssemble_none] at h
    cases h
  · rw [← hrSl] at hq
    have hd := jIncSlotsProg_def hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hd
    exact hd

/-- **An accepted block defined its `23` slots** on its `(β, γ, α)` draws `blkBga`, at the configuration's own
parameters. -/
theorem jBlkGen_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    ∀ j, j < 23 → DefOk (C.middle k) (fun _ => (C.middle k).endpointLogN) u (blkBga tidA tidM u base).1
      (blkBga tidA tidM u base).2.1 (blkBga tidA tidM u base).2.2 [] (blkSlotBase tidA tidM tidH base) 0 j := by
  rw [jBlkFixedProgGen_res_eq hL20 cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  rw [jBlkEndProg_res_eq hL20 cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg Lq hL20 cs tidA tidM C s k before).res H u base = rAM at h
  generalize hrH : (jBlkDrawHProg Lq hL20 cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  have hbga : rH.1 = blkBga tidA tidM u base := by
    rw [← hrH]; exact jBlkDrawHProg_res_bga hL20 cs _ _ _ s k _ _ _ H u base
  rw [jBlkBodyProg_res_eq hL20 C hStg s k before _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  generalize hoSl : (ownedSlotsFixedProg Lq hL20 (C.middle k) (fun _ => (C.middle k).endpointLogN)
    (ZK60.J.Blk.selected k.val) ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot s k)
    before.owner.sourceSeal.prepared (.block k.val) rH.1.1 rH.1.2.1 rH.1.2.2 23
    (active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
      (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
      (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1) 0
    ⟨[], {}, [], rH.2.2, before.owner.pairs, before.joint.census⟩).res H u
      (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = oSl at h
  rcases hq : oSl.1 with _ | q
  · rw [hq] at h
    rw [jBlkAssemble_none] at h
    cases h
  · rw [← hoSl] at hq
    have hd := ownedSlots_def hL20 _ _ _ _ _ _ _ _ _ H u 23 _ 0 _ _ hq
    rw [hbga] at hd
    exact hd

/-- An accepted OUT-C slot program defined its eight slots, at the configuration's own parameters. -/
theorem jOutcSlotsProg_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jOutcSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    ∀ j, j < 8 → DefOk C.output.bp (fun _ => C.output.bp.endpointLogN) u (OutcV.bga ch).1 (OutcV.bga ch).2.1
      (OutcV.bga ch).2.2 [] (b + treePtLen tidH + 3) 0 j := by
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  unfold jOutcSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 290 (b + treePtLen tidH + 3)
      (h290 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 active 0 _)] at h
  dsimp only [PProg.res] at h
  exact ownedSlots_def hL20 _ _ _ _ _ _ _ _ _ H u 8 active 0 _ _ h

/-- **An accepted OUT-C stage defined its eight slots** on the head draws `outcHeadCh`, at the configuration's own
parameters. -/
theorem jOutcGen_def {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s active before ws).res H u base).1 =
      some p) :
    ∀ j, j < 8 → DefOk C.output.bp (fun _ => C.output.bp.endpointLogN) u
      (OutcV.bga (outcHeadCh tidA tidM u base)).1 (OutcV.bga (outcHeadCh tidA tidM u base)).2.1
      (OutcV.bga (outcHeadCh tidA tidM u base)).2.2 [] (outcSlotBase tidA tidM tidH base) 0 j := by
  rw [jOutcFixedProgGen_res_eq hL20 cs tidA tidM tidH hdA hdM hdH C hStg s active before ws H u base
    _ rfl _ rfl] at h
  rw [jOutcOpenEndProg_res_eq hL20 cs C s before _ _ _ ws _ _ _ _ H u _ _ rfl _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jOutcHeadProg Lq hL20 cs tidA tidM C s before).res H u base = rAM at h
  have hch : rAM.2.2.1 = outcHeadCh tidA tidM u base := by
    rw [← hrAM]; exact jOutcHeadProg_res_ch hL20 cs _ _ C s before H u base
  generalize hrSl : (jOutcSlotsProg Lq hL20 cs tidH C s before
    (active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) &&
      !outcAlphaBad rAM.2.2.1)
    rAM.1.getRoot rAM.2.1.getRoot rAM.2.2.1 rAM.2.2.2).res H u (base + jOutcHeadLen tidA tidM) = rSl at h
  rcases hq : rSl.2.2.1 with _ | q
  · rw [hq] at h
    rw [jOutcAssemble_none] at h
    cases h
  · rw [← hrSl] at hq
    have hd := jOutcSlotsProg_def hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hd
    exact hd

/-! ## 6. From `jAccepts` -/

/-- **`jAccepts .. v` defines every slot of the run** at the answers `extend v`, for every admissible input `x` and
coins `cs`, at the configuration's own parameters (`C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))`):
IN-C's `4`, each block's `23` and OUT-C's `8` slots. -/
theorem jAccepts_defs {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))
    let u := extend v
    (∀ j, j < 4 → DefOk (C.input.bp (incCtx C.input.pub (incHeadCh (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) u
        jInBase))) (incElog C.input.pub C.input.geo.bLogN) u Fp2.zero Fp2.zero Fp2.zero []
        (incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase) 0 j) ∧
    (∀ k : Fin blocks, ∀ j, j < 23 →
      DefOk (C.middle k) (fun _ => (C.middle k).endpointLogN) u
        (blkBga (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
          u (jBlkBase + jBlkLen * k.val)).1
        (blkBga (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
          u (jBlkBase + jBlkLen * k.val)).2.1
        (blkBga (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
          u (jBlkBase + jBlkLen * k.val)).2.2 []
        (blkSlotBase (.inr (.blkA k)) (.inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩))
          (.inr (.blkH k)) (jBlkBase + jBlkLen * k.val)) 0 j) ∧
    (∀ j, j < 8 → DefOk C.output.bp (fun _ => C.output.bp.endpointLogN) u
      (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).1
      (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).2.1
      (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).2.2 []
      (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase) 0 j) := by
  intro C u
  have hok := (B1ShapeIndep.jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs
    (fun _ => zeroDig) v).mp hacc
  let P0 := dInstStatic cfg (verdictOf x)
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  unfold jRunFixedProg at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inl .te)) 0 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _)] at hok
  rw [PProg.res_andThen _ _ _ _ 7 _ (jHdrFixedProg_ptLen hL20 _ _ hdom hsh _ _)] at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inr .jointSrc)) _
    (B1TowerShape.commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _)] at hok
  have hb : 0 + treePtLen (.inl .te) + 7 + treePtLen (.inr .jointSrc) = jInBase := rfl
  rw [hb] at hok
  obtain ⟨hInS, hBlkS, hOutS⟩ := tail_some hL20 cs C (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0)
    (shieldConfigR_outc_stgSame P0) (shieldBad P0) s cfg.hdr (verdictOf x) _ _ (fun _ => zeroDig) u hok
  refine ⟨?_, fun k => ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hInS
    exact jIncGen_def hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_inc_stgSame P0) s _ true _ _ u jInBase hq
  · obtain ⟨act, bf, ws, q, hq⟩ := hBlkS k
    exact jBlkGen_def hL20 cs _ _ _ rfl C (shieldBad P0) (shieldConfigR_blk_stgSame P0) s k act bf ws _ u _ hq
  · obtain ⟨bf, ws, q, hq⟩ := hOutS
    exact jOutcGen_def hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_outc_stgSame P0) s true bf ws _ u jOutBase hq

/-! ## 7. Non-vacuity -/

/-- Block parameters with one slot of shape `(1, 0, 1)` and one draw. -/
def nvDefP : BlockParams := { ZkSD2Acc.nvSlotP with draws := fun _ => 1 }

/-- Premise: the answers are the all-one words. Honest: the first slot's history holds no draws and its draw list is
one word long. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ → Dig
  premises u := ∀ i, u i = ZkSD2Acc.onesDig
  honestAccepts u := (loopHist nvDefP u Fp2.zero Fp2.zero Fp2.zero [] 0 0 0).draws = [] ∧
    (slotDr nvDefP u 0 0).length = 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => ZkSD2Acc.onesDig, fun _ => rfl, rfl, rfl⟩

/-- **Failure control**: at the second slot the history holds the first slot's draws (not empty). -/
theorem nonVacuity_discriminates (u : ℕ → Dig) :
    (loopHist nvDefP u Fp2.zero Fp2.zero Fp2.zero [] 0 0 1).draws ≠ [] := by
  intro h
  cases h

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def
