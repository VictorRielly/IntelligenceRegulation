/-
Route (b1), piece [D]: the joint site selections at EVERY admissible input, and the site index of each selected step.

* `selectedPrivate_shapeEq`, `tabOf_shapeEq`: shape-equal tables (`B1StageShape.TabShapeEq`: equal private tables)
  select the same private table;
* `selRhoAt_congr`, `selEsAt_congr`: the slot point and extension challenges read only the slot shapes and draw
  counts;
* `inSel_congr`, `blkSel_congr`, **`outSel_congr`** (OUT-C: from `B1ShapeIndep.OutcBpShapeEq`, whose `define` clause
  gives shape-equal definitions), **`siteSel_congr`**;
* **`selOf_verdict`**: at every verdict the site map of the deployed configuration is the `Sel` reader `selOf`
  (`shieldConfigR_verdict_eq` for IN-C and the blocks, `outcBp_verdict_shapeEq` for OUT-C); **`selOf_at`**: so at
  every admissible input; `selOf_ok_at` (the code checks of the selections at the run of any input);
* `take_site` (a successful pair take is at the stage's site: `Stage.site stage lane = some p.next`), **`step_site`**:
  an accepted selected owned slot step is at its site index (`Stage.site stage lane = some cur.pairs.next`), checked
  `tabOf lane df` on the source plane of that site (`sourcePlane prepared cur.pairs.next`) with the slot point and
  extension challenges `selRhoAt` / `selEsAt`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a take at the IN-C output site from cursor `0` succeeds and is at the
site; failure control: the same take from cursor `1` refuses.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelMap

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAt

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ZKHonest ZK60.ZKW16 ZK60.HonestShield
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J
open ZK60.ProtocolClassify (StgSame shdP_U shdP_hbij abLabShape)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape (TabShapeEq SlotDefShapeEq)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (OutcBpShapeEq outcBp_verdict_shapeEq)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput verdictOf dInstStatic jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.Schedule (jZKShape)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg hiding nonVacuitySpec nonVacuity nonVacuity_discriminates
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDr loopHist loopDf slotsFixedLen_succ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoFullAt selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (tabOf tabOf_eq step_rec loopSel inSel blkSel outSel siteSel selOf
  jAccepts_sel)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (ownedSlotStep_def)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate sourcePlane checkSelected)
open private shieldConfigR_verdict_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-! ## 1. Shape-equal definitions select the same table -/

/-- **Shape-equal table lists select the same private table** (private tables are equal under `TabShapeEq`). -/
theorem selectedPrivate_shapeEq (lane : Lane) :
    ∀ {t₁ t₂ : List Tab}, List.Forall₂ TabShapeEq t₁ t₂ → ∀ i,
      selectedPrivate lane i t₁ = selectedPrivate lane i t₂
  | [], [], .nil, _ => rfl
  | .eq p₁ s₁ :: r₁, .eq p₂ s₂ :: r₂, .cons _ hr, i => by
    show selectedPrivate lane i r₁ = selectedPrivate lane i r₂
    exact selectedPrivate_shapeEq lane hr i
  | .pub v₁ :: r₁, .pub v₂ :: r₂, .cons _ hr, i => by
    show selectedPrivate lane i r₁ = selectedPrivate lane i r₂
    exact selectedPrivate_shapeEq lane hr i
  | .priv p₁ :: r₁, .priv p₂ :: r₂, .cons hp hr, i => by
    have hp' : p₁ = p₂ := hp
    subst hp'
    show (if ZK60.J.Blk.ioLane p₁.cm = some lane then some (i, p₁) else selectedPrivate lane (i + 1) r₁) =
      (if ZK60.J.Blk.ioLane p₁.cm = some lane then some (i, p₁) else selectedPrivate lane (i + 1) r₂)
    rw [selectedPrivate_shapeEq lane hr (i + 1)]
  | .eq _ _ :: _, .pub _ :: _, .cons h _, _ => h.elim
  | .eq _ _ :: _, .priv _ :: _, .cons h _, _ => h.elim
  | .pub _ :: _, .eq _ _ :: _, .cons h _, _ => h.elim
  | .pub _ :: _, .priv _ :: _, .cons h _, _ => h.elim
  | .priv _ :: _, .eq _ _ :: _, .cons h _, _ => h.elim
  | .priv _ :: _, .pub _ :: _, .cons h _, _ => h.elim

/-- **Shape-equal definitions have the same selected table.** -/
theorem tabOf_shapeEq (lane : Lane) {d₁ d₂ : SlotDef} (h : SlotDefShapeEq d₁ d₂) : tabOf lane d₁ = tabOf lane d₂ := by
  unfold tabOf
  rw [selectedPrivate_shapeEq lane h.2 0]

/-! ## 2. The slot readers read shapes only -/

theorem selRhoFullAt_congr {P₁ P₂ : BlockParams} (hs : P₁.geom.slots = P₂.geom.slots) (hd : P₁.draws = P₂.draws)
    (u : ℕ → Dig) (b s : ℕ) : selRhoFullAt P₁ u b s = selRhoFullAt P₂ u b s := by
  unfold selRhoFullAt slotN slotShape
  rw [hs, hd]

theorem selRhoAt_congr {P₁ P₂ : BlockParams} (hs : P₁.geom.slots = P₂.geom.slots) (hd : P₁.draws = P₂.draws)
    (u : ℕ → Dig) (b s : ℕ) : selRhoAt P₁ u b s = selRhoAt P₂ u b s := by
  unfold selRhoAt
  rw [selRhoFullAt_congr hs hd]
  unfold slotShape
  rw [hs]

theorem selEsAt_congr {P₁ P₂ : BlockParams} (hs : P₁.geom.slots = P₂.geom.slots) (hd : P₁.draws = P₂.draws)
    (u : ℕ → Dig) (b s : ℕ) : selEsAt P₁ u b s = selEsAt P₂ u b s := by
  unfold selEsAt
  rw [selRhoFullAt_congr hs hd]
  unfold slotShape
  rw [hs]

theorem slotDr_congr {P₁ P₂ : BlockParams} (hd : P₁.draws = P₂.draws) (u : ℕ → Dig) (b s : ℕ) :
    slotDr P₁ u b s = slotDr P₂ u b s := by
  unfold slotDr
  rw [hd]

/-! ## 3. The site map at two configurations -/

theorem inSel_congr {C₁ C₂ : NativeConfig} (h : C₁.input = C₂.input) (u : ℕ → Dig) : inSel C₁ u = inSel C₂ u := by
  unfold inSel
  rw [h]

theorem blkSel_congr {C₁ C₂ : NativeConfig} (h : C₁.middle = C₂.middle) (u : ℕ → Dig) (k : Fin blocks) (j : ℕ)
    (lane : Lane) : blkSel C₁ u k j lane = blkSel C₂ u k j lane := by
  unfold blkSel
  rw [h]

theorem loopDf_err {P : BlockParams} {elog : ℕ → ℕ} {u : ℕ → Dig} {beta gamma alpha : Fp2}
    {pre : List (List Fp2)} {b s j : ℕ} {e : String}
    (h : (atLog P (elog (s + j))).define (s + j) (loopHist P u beta gamma alpha pre b s j)
      (slotDr P u (b + slotsFixedLen P s j) (s + j)) = .error e) :
    loopDf P elog u beta gamma alpha pre b s j = ZkSD2Def.dfNone := by
  unfold loopDf
  rw [h]

/-- The first slot's definition of a loop, at two shape-equal OUT-C configurations. -/
theorem outDf_congr {V₁ V₂ : OutcV} (h : OutcBpShapeEq V₁ V₂) (lane : Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (b : ℕ) :
    tabOf lane (loopDf V₁.bp (fun _ => V₁.bp.endpointLogN) u beta gamma alpha [] b 0 0) =
      tabOf lane (loopDf V₂.bp (fun _ => V₂.bp.endpointLogN) u beta gamma alpha [] b 0 0) := by
  have e1 : ∀ P : BlockParams, loopHist P u beta gamma alpha [] b 0 0 = ⟨beta, gamma, alpha, []⟩ := fun _ => rfl
  have e0 : ∀ P : BlockParams, b + slotsFixedLen P 0 0 = b := fun _ => rfl
  have hh : loopHist V₂.bp u beta gamma alpha [] b 0 0 = loopHist V₁.bp u beta gamma alpha [] b 0 0 := by
    rw [e1, e1]
  have hdr : slotDr V₂.bp u (b + slotsFixedLen V₂.bp 0 0) (0 + 0) =
      slotDr V₁.bp u (b + slotsFixedLen V₁.bp 0 0) (0 + 0) := by
    rw [e0, e0]
    exact slotDr_congr h.bp.draws.symm u b (0 + 0)
  have hD := h.defEq (0 + 0) (loopHist V₁.bp u beta gamma alpha [] b 0 0)
    (slotDr V₁.bp u (b + slotsFixedLen V₁.bp 0 0) (0 + 0))
  cases h₁ : (atLog V₁.bp V₁.bp.endpointLogN).define (0 + 0) (loopHist V₁.bp u beta gamma alpha [] b 0 0)
      (slotDr V₁.bp u (b + slotsFixedLen V₁.bp 0 0) (0 + 0)) with
  | error e₁ =>
    cases h₂ : (atLog V₂.bp V₂.bp.endpointLogN).define (0 + 0) (loopHist V₁.bp u beta gamma alpha [] b 0 0)
        (slotDr V₁.bp u (b + slotsFixedLen V₁.bp 0 0) (0 + 0)) with
    | error e₂ =>
      have h₂' : (atLog V₂.bp V₂.bp.endpointLogN).define (0 + 0) (loopHist V₂.bp u beta gamma alpha [] b 0 0)
          (slotDr V₂.bp u (b + slotsFixedLen V₂.bp 0 0) (0 + 0)) = .error e₂ := by rw [hh, hdr]; exact h₂
      rw [loopDf_err (elog := fun _ => V₁.bp.endpointLogN) h₁, loopDf_err (elog := fun _ => V₂.bp.endpointLogN) h₂']
    | ok d₂ =>
      rw [h₁, h₂] at hD
      exact hD.elim
  | ok d₁ =>
    cases h₂ : (atLog V₂.bp V₂.bp.endpointLogN).define (0 + 0) (loopHist V₁.bp u beta gamma alpha [] b 0 0)
        (slotDr V₁.bp u (b + slotsFixedLen V₁.bp 0 0) (0 + 0)) with
    | error e₂ =>
      rw [h₁, h₂] at hD
      exact hD.elim
    | ok d₂ =>
      have h₂' : (atLog V₂.bp V₂.bp.endpointLogN).define (0 + 0) (loopHist V₂.bp u beta gamma alpha [] b 0 0)
          (slotDr V₂.bp u (b + slotsFixedLen V₂.bp 0 0) (0 + 0)) = .ok d₂ := by rw [hh, hdr]; exact h₂
      rw [h₁, h₂] at hD
      rw [ZkSDSelMap.loopDf_of (elog := fun _ => V₁.bp.endpointLogN) h₁,
        ZkSDSelMap.loopDf_of (elog := fun _ => V₂.bp.endpointLogN) h₂']
      exact tabOf_shapeEq lane hD

theorem atLog_geom (P : BlockParams) (e : ℕ) : (atLog P e).geom = P.geom := rfl

theorem atLog_draws (P : BlockParams) (e : ℕ) : (atLog P e).draws = P.draws := rfl

/-- OUT-C's selection in normal form (at one configuration, no comparison across configurations). -/
theorem outSel_eq (C : NativeConfig) (u : ℕ → Dig) :
    outSel C u =
      (tabOf .input (loopDf C.output.bp (fun _ => C.output.bp.endpointLogN) u
          (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).1
          (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).2.1
          (OutcV.bga (outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase)).2.2 []
          (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase) 0 0),
        selRhoAt (atLog C.output.bp C.output.bp.endpointLogN) u
          (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase) 0,
        selEsAt (atLog C.output.bp C.output.bp.endpointLogN) u
          (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase) 0) := rfl

/-- **OUT-C's selection at two shape-equal OUT-C configurations.** -/
theorem outSel_congr {C₁ C₂ : NativeConfig} (h : OutcBpShapeEq C₁.output C₂.output) (u : ℕ → Dig) :
    outSel C₁ u = outSel C₂ u := by
  have hs : (atLog C₁.output.bp C₁.output.bp.endpointLogN).geom.slots =
      (atLog C₂.output.bp C₂.output.bp.endpointLogN).geom.slots := by
    rw [atLog_geom, atLog_geom]
    exact h.bp.slots
  have hd : (atLog C₁.output.bp C₁.output.bp.endpointLogN).draws =
      (atLog C₂.output.bp C₂.output.bp.endpointLogN).draws := by
    rw [atLog_draws, atLog_draws]
    exact h.bp.draws
  rw [outSel_eq, outSel_eq, outDf_congr h, selRhoAt_congr hs hd, selEsAt_congr hs hd]

/-- **The site map at two configurations** with equal IN-C and block parts and shape-equal OUT-C parts. -/
theorem siteSel_congr {C₁ C₂ : NativeConfig} (hi : C₁.input = C₂.input) (hm : C₁.middle = C₂.middle)
    (ho : OutcBpShapeEq C₁.output C₂.output) (u : ℕ → Dig) (i : Fin sites) : siteSel C₁ u i = siteSel C₂ u i := by
  unfold siteSel
  rw [inSel_congr hi, outSel_congr ho]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  rw [dite_eq_right h0, dite_eq_right h0]
  by_cases h53 : i.val = sites - 1
  · rw [dite_eq_left h53, dite_eq_left h53]
  rw [dite_eq_right h53, dite_eq_right h53, blkSel_congr hm, blkSel_congr hm]

/-! ## 4. The `Sel` reader at every verdict and every admissible input -/

/-- **At every verdict, the deployed configuration's site map is the `Sel` reader.** -/
theorem selOf_verdict {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (verdict : ℕ) (v : Fin jZKShape.pts → Dig) (i : Fin sites) :
    siteSel (shieldConfigR lrV2 (dInstStatic cfg verdict)) (extend v) i = selOf cfg hx0 v i := by
  have hC := shieldConfigR_verdict_eq (dInstStatic cfg (verdictOf (Classical.choice hx0))) (dInstStatic cfg verdict)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact siteSel_congr hC.2.1 hC.2.2.2 (outcBp_verdict_shapeEq cfg verdict (verdictOf (Classical.choice hx0)))
    (extend v) i

/-- **At every admissible input**, the run's site map is the `Sel` reader. -/
theorem selOf_at {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (x : JAdmInput R) (v : Fin jZKShape.pts → Dig) (i : Fin sites) :
    siteSel (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))) (extend v) i = selOf cfg hx0 v i :=
  selOf_verdict cfg hx0 (verdictOf x) v i

/-! ## 5. The site index of a selected step -/

/-- **A successful pair take is at the stage's site**: `Stage.site stage lane = some p.next`. -/
theorem take_site {p : LivePairs} {stage : Stage} {lane : Lane} {x : Fp2 × LivePairs}
    (h : p.take stage lane = some x) : stage.site lane = some p.next := by
  unfold LivePairs.take at h
  cases hn : pairTake p.next stage lane with
  | none => simp [hn] at h
  | some n =>
    unfold pairTake at hn
    cases hs : stage.site lane with
    | none => rw [hs] at hn; cases hn
    | some s =>
      rw [hs] at hn
      dsimp only at hn
      by_cases he : s = p.next
      · rw [he]
      · rw [if_neg he] at hn
        cases hn

/-- **An accepted selected owned slot step is at its site index**: the cursor's next pair is the stage's site for
the lane, and the step checked `tabOf lane df` (`df` the slot's definition on the cursor's history and the step's
draws) on that site's source plane, with the slot point and extension challenges at their answer positions. -/
theorem step_site {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor} (lane : Lane) (hsel : sel s = some lane)
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    stage.site lane = some cur.pairs.next ∧
      ∃ df r check pair, (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs) (slotDr P u b s) = .ok df ∧
        checkSelected (atLog P (elog s)) (sourcePlane prepared cur.pairs.next) pair lane s
          (histOf beta gamma alpha cur.recs) r = .ok check ∧
        check.table = tabOf lane df ∧ r.2.1.rho = selRhoAt (atLog P (elog s)) u b s ∧
        r.2.1.es = selEsAt (atLog P (elog s)) u b s := by
  have hS := SolB1DSelected.owned_step_selected hL20 P elog sel D prepared stage beta gamma alpha s active cur lane
    hsel H u b p h
  dsimp only at hS
  obtain ⟨r, check, pair, next, cs', -, htk, ⟨df, hdf, hspr⟩, -, hchk, -, happ, -⟩ := hS
  obtain ⟨-, hdr⟩ := ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b h
  obtain ⟨rc, hrc, hrho, hes⟩ := step_rec hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b h
  have h1 : r.2.1 = rc := List.singleton_inj.mp (List.append_cancel_left (happ.symm.trans hrc))
  have h2 : r.2.1.draws = slotDr P u b s := by
    rw [happ, List.map_append, List.map_singleton] at hdr
    exact List.singleton_inj.mp (List.append_cancel_left hdr)
  refine ⟨take_site htk, df, r, check, pair, by rw [← h2]; exact hdf, hchk, (tabOf_eq hspr).symm, ?_, ?_⟩
  · rw [h1]; exact hrho
  · rw [h1]; exact hes

/-! ## 6. Non-vacuity -/

/-- The cursor at the start of the pairs, with one unread pair. -/
def nvPairs (n : ℕ) : LivePairs := ⟨n, [(Fp.zero, Fp.zero)]⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ((nvPairs 0).take .inC .output).isSome = true
  honestAccepts _ := Stage.site .inC .output = some (nvPairs 0).next ∧ ((nvPairs 1).take .inC .output).isSome = false

theorem nv_take : ((nvPairs 0).take .inC .output).isSome = true := by decide

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), nv_take, ?_, by decide⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp nv_take
  exact take_site hx

/-- **Failure control**: a take from a cursor that is not at the stage's site refuses. -/
theorem nonVacuity_discriminates : ((nvPairs 1).take .inC .output).isSome ≠ ((nvPairs 0).take .inC .output).isSome := by
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAt
