/-
Route (b1), piece [D], the named obligation `hSelAcc` at the deployed run: the 54 joint sites' selections read from
the answers, and their `ZkSDJCen.SelOk` from `jAccepts .. v` alone.

* `tabOf lane df`: the selected private table of lane `lane` in a slot definition (`selectedPrivate lane 0`);
* `step_rec`, **`step_sel`**: an accepted owned slot step at a selected slot defined its slot on the cursor's history
  and the step's draws (`ZkSD2Def.slotDr`), and the checked table is `tabOf lane` of that definition: the table
  `checkSelected` checked (`SolB1DSelected.owned_step_selected`: the original `define` at the actual record draws),
  with the record's point and extension challenges at their fixed answer positions;
* `loopSel P elog lane u β γ α pre b s j`: slot `s + j`'s selection of a loop starting at `b`, read from the answers
  (`ZkSD2Def.loopDf`, `ZkSDSelAcc.selRhoAt` / `selEsAt`); **`loop_selOk`**: every selected slot of an accepted owned
  slot loop passes `SelOk` at its `loopSel`;
* the stage twins `jIncSlotsProg_sel`, `jIncGen_sel` (IN-C slot `1`, lane output), `jBlkGen_sel` (block slots `21` /
  `22`, lanes input / output), `jOutcSlotsProg_sel`, `jOutcGen_sel` (OUT-C slot `0`, lane input);
* the site-to-slot map: `inSel`, `blkSel`, `outSel` and **`siteSel C u i`** (site `0` the IN-C output slot, site
  `2k + 1` / `2(k + 1)` block `k`'s input / output slot, site `53` the OUT-C input slot, as `Stage.site`);
* **`jAccepts_sel`** (`hSelAcc`): `jAccepts .. v` gives `SelOk (siteSel C (extend v) i)` at every site, for every
  admissible input `x` and coins, at `C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))`;
* **`selOf cfg hx0 v`** (the `Sel` reader: the site map at the reference input's configuration, as `jAccepts`) and
  **`selOf_ok`**: `jAccepts .. v → ∀ i, SelOk (selOf cfg hx0 v i)`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `tabOf` reads the selected table of a one-table definition, and the
site map sends sites `0`, `1`, `2`, `53` to four distinct readers' slots; failure control: `tabOf` of the other lane
is the fallback table.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Def
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSelected
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelAcc

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap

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
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDr loopHist loopDf loopDf_spec DefOk slotsFixedLen_succ
  loopDr_succ ownedSlotStep_def ownedSlots_def)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelAcc (selRhoAt selEsAt)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SiteSel SelOk)
open private jIncFixedProgGen_res_eq jIncOpenEndProg_res_eq commitTableFixedProg_ptLen
  jBlkFixedProgGen_res_eq jBlkEndProg_res_eq jBlkBodyProg_res_eq jOutcFixedProgGen_res_eq jOutcOpenEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private post_recs from ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Def

/-! ## 1. The selected table of a definition -/

/-- **The selected private table of lane `lane`** in a slot definition (the fallback table where none is selected). -/
def tabOf (lane : Lane) (df : SlotDef) : Priv :=
  match selectedPrivate lane 0 df.tabs with
  | some (_, p) => p
  | none => ZkSDJCen.nvPriv

theorem tabOf_eq {lane : Lane} {df : SlotDef} {w : ℕ} {p : Priv}
    (h : selectedPrivate lane 0 df.tabs = some (w, p)) : tabOf lane df = p := by
  unfold tabOf
  rw [h]

/-! ## 2. One accepted selected step -/

private theorem selMap_ite_some {α : Type} {c : Bool} {x : Option α} {p : α}
    (h : (if c = true then x else none) = some p) : c = true ∧ x = some p := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

/-- An accepted owned slot step appends its record, whose point and extension challenges sit at the step's fixed
answer positions. -/
theorem step_rec {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor}
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    ∃ rc : SlotRec, p.2.recs = cur.recs ++ [rc] ∧ rc.rho = selRhoAt (atLog P (elog s)) u b s ∧
      rc.es = selEsAt (atLog P (elog s)) u b s := by
  unfold ownedSlotStepProg at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog s)) s) b
    (B1StageShape.slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  obtain ⟨_, h⟩ := selMap_ite_some h
  obtain ⟨sp, rec_, acc', hx, hrecs⟩ := post_recs h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrho, hes, _⟩ :=
    slotProveFixedProg_res_some Lq hL20 _ _ _ _ _ _ _ _ H u b sp rec_ acc' hx
  exact ⟨rec_, hrecs, by rw [hrho]; rfl, by rw [hes]; rfl⟩

/-- **An accepted owned slot step at a selected slot** defined its slot on the cursor's history and the step's
draws, and `SelOk` holds for `tabOf lane` of that definition with the step's point and extension challenges. -/
theorem step_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {p : SlotProof × SlotCursor} (lane : Lane) (hsel : sel s = some lane)
    (h : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u b).1 =
      some p) :
    ∃ df, (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs) (slotDr P u b s) = .ok df ∧
      SelOk (tabOf lane df, selRhoAt (atLog P (elog s)) u b s, selEsAt (atLog P (elog s)) u b s) := by
  have hS := SolB1DSelected.owned_step_selected hL20 P elog sel D prepared stage beta gamma alpha s active cur lane
    hsel H u b p h
  dsimp only at hS
  obtain ⟨r, check, pair, next, cs', -, -, ⟨df, hdf, hspr⟩, hok, -, -, happ, -⟩ := hS
  obtain ⟨-, hdr⟩ := ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b h
  obtain ⟨rc, hrc, hrho, hes⟩ := step_rec hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b h
  have h1 : r.2.1 = rc := List.singleton_inj.mp (List.append_cancel_left (happ.symm.trans hrc))
  have h2 : r.2.1.draws = slotDr P u b s := by
    rw [happ, List.map_append, List.map_singleton] at hdr
    exact List.singleton_inj.mp (List.append_cancel_left hdr)
  refine ⟨df, by rw [← h2]; exact hdf, ?_⟩
  rw [tabOf_eq hspr, ← hrho, ← hes, ← h1]
  exact hok

/-! ## 3. An accepted owned slot loop -/

/-- **Slot `s + j`'s selection of a loop starting at `b`**, read from the answers. -/
def loopSel (P : BlockParams) (elog : ℕ → ℕ) (lane : Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (pre : List (List Fp2)) (b s j : ℕ) : SiteSel :=
  (tabOf lane (loopDf P elog u beta gamma alpha pre b s j),
    selRhoAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j),
    selEsAt (atLog P (elog (s + j))) u (b + slotsFixedLen P s j) (s + j))

theorem loopHist_succ (P : BlockParams) (u : ℕ → Dig) (beta gamma alpha : Fp2) (pre : List (List Fp2))
    (b s j : ℕ) :
    loopHist P u beta gamma alpha pre b s (j + 1) =
      loopHist P u beta gamma alpha (pre ++ [slotDr P u b s]) (b + slotFixedLen P s) (s + 1) j := by
  unfold loopHist
  rw [loopDr_succ, List.append_assoc, List.singleton_append]

theorem loopPos_succ (P : BlockParams) (b s j : ℕ) :
    b + slotsFixedLen P s (j + 1) = b + slotFixedLen P s + slotsFixedLen P (s + 1) j := by
  rw [slotsFixedLen_succ, Nat.add_assoc]

theorem loopSel_succ (P : BlockParams) (elog : ℕ → ℕ) (lane : Lane) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (pre : List (List Fp2)) (b s j : ℕ) :
    loopSel P elog lane u beta gamma alpha pre b s (j + 1) =
      loopSel P elog lane u beta gamma alpha (pre ++ [slotDr P u b s]) (b + slotFixedLen P s) (s + 1) j := by
  unfold loopSel loopDf
  rw [loopHist_succ, loopPos_succ, show s + (j + 1) = s + 1 + j by omega]

theorem loopDf_of {P : BlockParams} {elog : ℕ → ℕ} {u : ℕ → Dig} {beta gamma alpha : Fp2}
    {pre : List (List Fp2)} {b s j : ℕ} {df : SlotDef}
    (h : (atLog P (elog (s + j))).define (s + j) (loopHist P u beta gamma alpha pre b s j)
      (slotDr P u (b + slotsFixedLen P s j) (s + j)) = .ok df) :
    loopDf P elog u beta gamma alpha pre b s j = df := by
  unfold loopDf
  rw [h]

/-- **Every selected slot of an accepted owned slot loop passes `SelOk` at its `loopSel`.** -/
theorem loop_selOk {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
    (stage : Stage) (beta gamma alpha : Fp2) (H : QB Lq → Dig) (u : ℕ → Dig) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (b : ℕ) {p : List SlotProof × SlotCursor},
      ((ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).res H u b).1 =
        some p →
      ∀ j, j < m → ∀ lane, sel (s + j) = some lane →
        SelOk (loopSel P elog lane u beta gamma alpha (cur.recs.map SlotRec.draws) b s j)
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
      have hstep : ((ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).res H u
          b).1 = some (sp, cur') := by rw [hr]
      rw [PProg.res_andThen H u _ _ (slotsFixedLen P (s + 1) m) (b + slotFixedLen P s)
        (B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m true
          (s + 1) cur')] at h
      generalize hrest : (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1)
        cur').res H u (b + slotFixedLen P s) = rest at h
      rcases rest with ⟨_ | ⟨sps, cur''⟩, t'⟩
      · cases h
      · intro j hj lane hsel
        rcases j with _ | j
        · obtain ⟨df, hdf, hok⟩ := step_sel hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
            lane hsel hstep
          have hl : loopHist P u beta gamma alpha (cur.recs.map SlotRec.draws) b s 0 = histOf beta gamma alpha cur.recs := by
            unfold loopHist
            rw [show loopDr P u b s 0 = [] from rfl, List.append_nil]
            rfl
          have hdf0 : (atLog P (elog (s + 0))).define (s + 0)
              (loopHist P u beta gamma alpha (cur.recs.map SlotRec.draws) b s 0)
              (slotDr P u (b + slotsFixedLen P s 0) (s + 0)) = .ok df := by
            rw [hl]
            exact hdf
          unfold loopSel
          rw [loopDf_of hdf0]
          exact hok
        · have hdr := (ownedSlotStep_def hL20 P elog sel D prepared stage beta gamma alpha s active cur H u b
            hstep).2
          have ih := loop_selOk hL20 P elog sel D prepared stage beta gamma alpha H u m true (s + 1) cur'
            (b + slotFixedLen P s) (p := (sps, cur'')) (by rw [hrest]) j (by omega) lane
            (by rw [show s + 1 + j = s + (j + 1) by omega]; exact hsel)
          rw [loopSel_succ, ← hdr]
          exact ih

/-! ## 4. The three stage kinds -/

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- An accepted IN-C slot program passes `SelOk` at its selected slot (`1`, lane output). -/
theorem jIncSlotsProg_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jIncSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    SelOk (loopSel (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN) .output u
      Fp2.zero Fp2.zero Fp2.zero [] (b + treePtLen tidH + 3) 0 1) := by
  have h167 : slotsFixedLen (C.input.bp (incCtx C.input.pub ch)) 0 4 = 167 := by
    rw [slotsFixedLen_of_stgSame (hStg _)]; exact slotsFixedLen_jIncP0
  unfold jIncSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 167 (b + treePtLen tidH + 3)
      (h167 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 4 active 0 _)] at h
  dsimp only [PProg.res] at h
  exact loop_selOk hL20 _ _ _ _ _ _ _ _ _ H u 4 active 0 _ _ h 1 (by decide) .output rfl

/-- **An accepted IN-C stage passes `SelOk` at its selected slot**, on the head draws `incHeadCh`. -/
theorem jIncGen_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (s : NativeSample) (treeTok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jIncFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s treeTok active before).res H u base).1 =
      some p) :
    SelOk (loopSel (C.input.bp (incCtx C.input.pub (incHeadCh tidA tidM u base)))
      (incElog C.input.pub C.input.geo.bLogN) .output u Fp2.zero Fp2.zero Fp2.zero []
      (incSlotBase tidA tidM tidH base) 0 1) := by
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
    have hd := jIncSlotsProg_sel hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hd
    exact hd

/-- **An accepted block passes `SelOk` at every selected slot** (`selected k`), on its `(β, γ, α)` draws `blkBga`. -/
theorem jBlkGen_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin blocks → Fp2 × Fp2 × Fp2 → Bool) (hStg : ∀ j : Fin blocks, StgSame (C.middle j) cBlkP)
    (s : NativeSample) (k : Fin blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jBlkFixedProgGen Lq hL20 cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    ∀ j, j < 23 → ∀ lane, ZK60.J.Blk.selected k.val (0 + j) = some lane →
      SelOk (loopSel (C.middle k) (fun _ => (C.middle k).endpointLogN) lane u (blkBga tidA tidM u base).1
        (blkBga tidA tidM u base).2.1 (blkBga tidA tidM u base).2.2 [] (blkSlotBase tidA tidM tidH base) 0 j) := by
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
    have hd := loop_selOk hL20 _ _ _ _ _ _ _ _ _ H u 23 _ 0 _ _ hq
    rw [hbga] at hd
    exact hd

/-- An accepted OUT-C slot program passes `SelOk` at its selected slot (`0`, lane input). -/
theorem jOutcSlotsProg_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB) (tidH : JTreeId)
    (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp) (s : NativeSample)
    (before : WireRun.RunState Committed) (active : Bool) (ar mr : Dig)
    (ch : List Fp2) (tCh : Tr) (H : QB Lq → Dig) (u : ℕ → Dig) (b : ℕ) {q : List SlotProof × SlotCursor}
    (h : ((jOutcSlotsProg Lq hL20 cs tidH C s before active ar mr ch tCh).res H u b).2.2.1 = some q) :
    SelOk (loopSel C.output.bp (fun _ => C.output.bp.endpointLogN) .input u (OutcV.bga ch).1 (OutcV.bga ch).2.1
      (OutcV.bga ch).2.2 [] (b + treePtLen tidH + 3) 0 0) := by
  have h290 : slotsFixedLen C.output.bp 0 8 = 290 := by
    rw [slotsFixedLen_of_stgSame hStg]; exact slotsFixedLen_cOutcP
  unfold jOutcSlotsProg at h
  rw [PProg.res_andThen H u _ _ (treePtLen tidH) b (commitTableFixedProg_ptLen Lq hL20 cs tidH _),
    PProg.res_andThen H u _ _ 3 (b + treePtLen tidH) (trAbsOpsFixedProg_ptLen Lq hL20 .stage tCh _ _),
    PProg.res_andThen H u _ _ 290 (b + treePtLen tidH + 3)
      (h290 ▸ B1StageShape.ownedSlotsFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _ _ 8 active 0 _)] at h
  dsimp only [PProg.res] at h
  exact loop_selOk hL20 _ _ _ _ _ _ _ _ _ H u 8 active 0 _ _ h 0 (by decide) .input rfl

/-- **An accepted OUT-C stage passes `SelOk` at its selected slot**, on the head draws `outcHeadCh`. -/
theorem jOutcGen_sel {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdA : jTreeDepth tidA = 14) (hdM : jTreeDepth tidM = 12)
    (hdH : jTreeDepth tidH = 14) (C : NativeConfig) (hStg : StgSame C.output.bp cCfg.output.bp)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB Lq → Dig) (u : ℕ → Dig) (base : ℕ) {p : WireRun.RunState Committed × Frame × Dig}
    (h : ((jOutcFixedProgGen Lq hL20 cs tidA tidM tidH hdA hdM hdH C s active before ws).res H u base).1 =
      some p) :
    SelOk (loopSel C.output.bp (fun _ => C.output.bp.endpointLogN) .input u
      (OutcV.bga (outcHeadCh tidA tidM u base)).1 (OutcV.bga (outcHeadCh tidA tidM u base)).2.1
      (OutcV.bga (outcHeadCh tidA tidM u base)).2.2 [] (outcSlotBase tidA tidM tidH base) 0 0) := by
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
    have hd := jOutcSlotsProg_sel hL20 cs tidH C hStg s before _ _ _ _ _ H u _ hq
    rw [hch] at hd
    exact hd

/-! ## 5. The site-to-slot map -/

/-- Site `0`: IN-C's selected slot (`1`, lane output). -/
def inSel (C : NativeConfig) (u : ℕ → Dig) : SiteSel :=
  loopSel (C.input.bp (incCtx C.input.pub (incHeadCh (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) u jInBase)))
    (incElog C.input.pub C.input.geo.bLogN) .output u Fp2.zero Fp2.zero Fp2.zero []
    (incSlotBase (.inl .inA) (.inl (.segM ⟨0, by decide⟩)) (.inl .inH) jInBase) 0 1

/-- Block `k`'s slot `j` with lane `lane` (sites `2k + 1`: slot `21`, input; `2(k + 1)`: slot `22`, output). -/
def blkSel (C : NativeConfig) (u : ℕ → Dig) (k : Fin blocks) (j : ℕ) (lane : Lane) : SiteSel :=
  let tidA : JTreeId := .inr (.blkA k)
  let tidM : JTreeId := .inl (.segM ⟨k.val + 1, by have := k.isLt; change k.val < 26 at this; omega⟩)
  let base := jBlkBase + jBlkLen * k.val
  loopSel (C.middle k) (fun _ => (C.middle k).endpointLogN) lane u (blkBga tidA tidM u base).1
    (blkBga tidA tidM u base).2.1 (blkBga tidA tidM u base).2.2 [] (blkSlotBase tidA tidM (.inr (.blkH k)) base) 0 j

/-- Site `53`: OUT-C's selected slot (`0`, lane input). -/
def outSel (C : NativeConfig) (u : ℕ → Dig) : SiteSel :=
  let ch := outcHeadCh (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) u jOutBase
  loopSel C.output.bp (fun _ => C.output.bp.endpointLogN) .input u (OutcV.bga ch).1 (OutcV.bga ch).2.1
    (OutcV.bga ch).2.2 [] (outcSlotBase (.inl .outA) (.inl (.segM ⟨27, by decide⟩)) (.inl .outH) jOutBase) 0 0

/-- The block of a middle site (`(i - 1) / 2`). -/
def siteBlk (i : Fin sites) (h0 : i.val ≠ 0) (h53 : i.val ≠ sites - 1) : Fin blocks :=
  ⟨(i.val - 1) / 2, by have := i.isLt; unfold sites planes at *; omega⟩

/-- **The site-to-slot map** (`Stage.site`): site `0` the IN-C output slot, site `2k + 1` / `2(k + 1)` block `k`'s
input / output slot, site `53` the OUT-C input slot. -/
noncomputable def siteSel (C : NativeConfig) (u : ℕ → Dig) (i : Fin sites) : SiteSel :=
  if h0 : i.val = 0 then inSel C u
  else if h53 : i.val = sites - 1 then outSel C u
  else if i.val % 2 = 1 then blkSel C u (siteBlk i h0 h53) 21 .input
  else blkSel C u (siteBlk i h0 h53) 22 .output

theorem site_in_isSome (k : Fin blocks) : (Stage.site (.block k.val) .input).isSome = true := by
  show (if k.val < blocks then some (2 * k.val + 1) else none).isSome = true
  simp only [k.isLt, ite_true, Option.isSome_some]

theorem site_out_isSome (k : Fin blocks) : (Stage.site (.block k.val) .output).isSome = true := by
  show (if k.val < blocks then some (2 * (k.val + 1)) else none).isSome = true
  simp only [k.isLt, ite_true, Option.isSome_some]

theorem selected_in (k : Fin blocks) : ZK60.J.Blk.selected k.val (0 + 21) = some .input := by
  unfold ZK60.J.Blk.selected
  simp only [site_in_isSome k, and_true, show 0 + 21 = ZK60.J.Blk.scIoIn from rfl, ite_true]

theorem selected_out (k : Fin blocks) : ZK60.J.Blk.selected k.val (0 + 22) = some .output := by
  unfold ZK60.J.Blk.selected
  have hn : ¬ (0 + 22 = ZK60.J.Blk.scIoIn ∧ ((Stage.block k.val).site .input).isSome = true) :=
    fun h => absurd h.1 (by decide)
  rw [ite_eq_right hn, ite_eq_left ⟨rfl, site_out_isSome k⟩]

/-! ## 6. From `jAccepts` -/

/-- **`hSelAcc` at the deployed run**: `jAccepts .. v` gives `SelOk` of every site's selection `siteSel C (extend v)`,
for every admissible input `x` and coins `cs`, at the configuration `C := shieldConfigR lrV2 (dInstStatic cfg
(verdictOf x))`. -/
theorem jAccepts_sel {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
    (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (i : Fin sites) :
    SelOk (siteSel (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x))) (extend v) i) := by
  have hok := (B1ShapeIndep.jAccepts_iff Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 x cs
    (fun _ => zeroDig) v).mp hacc
  let P0 := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P0
  let s := dSampleStatic R hR hWeights hIn hOut cfg dBase x cs
  unfold jRunFixedProg at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inl .te)) 0 (commitTableFixedProg_ptLen Lq hL20 cs (.inl .te) _)] at hok
  rw [PProg.res_andThen _ _ _ _ 7 _ (jHdrFixedProg_ptLen hL20 _ _ hdom hsh _ _)] at hok
  rw [PProg.res_andThen _ _ _ _ (treePtLen (.inr .jointSrc)) _
    (B1TowerShape.commitTowerTreeFixedProg_ptLen Lq hL20 cs (.inr .jointSrc) _ _ _ _)] at hok
  have hb : 0 + treePtLen (.inl .te) + 7 + treePtLen (.inr .jointSrc) = jInBase := rfl
  rw [hb] at hok
  obtain ⟨hInS, hBlkS, hOutS⟩ := tail_some hL20 cs C (shieldConfigR_inc_stgSame P0) (shieldConfigR_blk_stgSame P0)
    (shieldConfigR_outc_stgSame P0) (shieldBad P0) s cfg.hdr (verdictOf x) _ _ (fun _ => zeroDig) (extend v) hok
  unfold siteSel
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]
    obtain ⟨q, hq⟩ := hInS
    exact jIncGen_sel hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_inc_stgSame P0) s _ true _ _ (extend v) jInBase hq
  rw [dite_eq_right h0]
  by_cases h53 : i.val = sites - 1
  · rw [dite_eq_left h53]
    obtain ⟨bf, ws, q, hq⟩ := hOutS
    exact jOutcGen_sel hL20 cs _ _ _ rfl rfl rfl C (shieldConfigR_outc_stgSame P0) s true bf ws _ (extend v)
      jOutBase hq
  rw [dite_eq_right h53]
  obtain ⟨act, bf, ws, q, hq⟩ := hBlkS (siteBlk i h0 h53)
  have hB := jBlkGen_sel hL20 cs _ _ _ rfl C (shieldBad P0) (shieldConfigR_blk_stgSame P0) s (siteBlk i h0 h53) act
    bf ws _ (extend v) _ hq
  by_cases hodd : i.val % 2 = 1
  · rw [ite_eq_left hodd]
    exact hB 21 (by decide) .input (selected_in _)
  · rw [ite_eq_right hodd]
    exact hB 22 (by decide) .output (selected_out _)

/-- **The site selections read from the answers** (`ZkSDSide.JointReaders.Sel`): the site map at the reference input's
configuration, the reference input of `jAccepts` (`Classical.choice hx0`). -/
noncomputable def selOf {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)
    (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig) (i : Fin sites) : SiteSel :=
  siteSel (shieldConfigR lrV2 (dInstStatic cfg (verdictOf (Classical.choice hx0)))) (extend v) i

/-- **`hSelAcc`**: on `jAccepts .. v`, every site selection read from the answers passes `SelOk`. -/
theorem selOf_ok {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ Lq)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ Lq)
    (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin jZKShape.pts → Dig)
    (hacc : jAccepts Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v) (i : Fin sites) :
    SelOk (selOf cfg hx0 v i) :=
  jAccepts_sel Lq hL20 R hR hWeights hIn hOut cfg hdom hsh dBase hx0 v hacc (Classical.choice hx0)
    (Classical.choice (inferInstance : Nonempty (JFullSaltedCoins rJ tJ rB tB))) i

/-! ## 7. Non-vacuity -/

/-- A one-table definition whose table is the output lane's (`ZkSDJCen.nvPriv` reads the input lane). -/
def nvDf : SlotDef := ⟨[.priv ZkSDJCen.nvPriv], fun _ => Fp2.zero, []⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (selectedPrivate .input 0 nvDf.tabs).isSome = true
  honestAccepts _ := tabOf .input nvDf = ZkSDJCen.nvPriv ∧ (selectedPrivate .output 0 nvDf.tabs).isSome = false

theorem nv_sel : selectedPrivate .input 0 nvDf.tabs = some (0, ZkSDJCen.nvPriv) := rfl

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), show (selectedPrivate .input 0 nvDf.tabs).isSome = true by rw [nv_sel]; rfl, tabOf_eq nv_sel, rfl⟩

/-- **Failure control**: the output lane has no selected table in the one-table definition, so its `tabOf` is the
fallback. -/
theorem nonVacuity_discriminates : (selectedPrivate .output 0 nvDf.tabs).isSome ≠
    (selectedPrivate .input 0 nvDf.tabs).isSome := by
  rw [nv_sel]
  decide

end ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap
