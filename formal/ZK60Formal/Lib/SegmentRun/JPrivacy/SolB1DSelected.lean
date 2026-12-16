/-
Selected-table validity from the original selected-terminal check, census
push, and fixed-answer slot program. All checks are derived from execution.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DStageCuts
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDJCen
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlotRefusal
import ZK60Formal.HonestShieldZKTraceExtract

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DSelected

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J
open ZK60.HonestClassify (SlotData slotN)
open ZK60.J.Blk (recordOf w2)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSlot (SlotRun SelectedCheck checkSelected selectedPrivate terminalFor)
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDJCen (SelOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open private orRefuse_ok from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

private theorem mapError_ok {α ε ε' : Type} (x : Except ε α) (f : ε → ε') (a : α)
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- The checked table is selected by the original `define`, at the actual
record draws, so it can be identified with a reader. -/
theorem checkSelected_origin (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) (c : SelectedCheck)
    (h : checkSelected P plane pair lane s hist r = .ok c) :
    ∃ df, P.define s hist r.2.1.draws = .ok df ∧ selectedPrivate lane 0 df.tabs = some (c.word, c.table) := by
  unfold checkSelected at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨df, hd, ⟨idx, p⟩, hs, term, ht, h⟩ := h
  by_cases hw : r.1.terms[idx]? ≠ some (term.value pair) ∨ term.challenges ≠ r.2.1.es
  · simp only [ite_eq_left hw] at h; cases h
  · rw [ite_eq_right hw, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨tc, hr, h⟩ := h
    by_cases he : r.2.2.2.1 = [(lane, tc)]
    · rw [ite_eq_left he] at h
      cases h
      exact ⟨df, mapError_ok _ _ _ hd, orRefuse_ok hs⟩
    · rw [ite_eq_right he] at h; cases h

/-- One accepted push is exactly the original census predicate. -/
theorem pushAll_singleton (cs : Census) (stage : Stage) (lane : Lane) (t : TermClaim) :
    pushAll cs stage [(lane, t)] = censusPush cs stage lane t := by
  change (censusPush cs stage lane t).bind (fun c => some c) = _
  cases censusPush cs stage lane t <;> rfl

/-- The selected terminal and its accepted census record expose every
value-free `SelOk` check, with the slot's original extension checks. -/
theorem selection_ok (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) (c : SelectedCheck) (stage : Stage) (cs cs' : Census)
    (hcheck : checkSelected P plane pair lane s hist r = .ok c)
    (hesC : ∀ e ∈ r.2.1.es, e.Canon)
    (hes : r.2.1.es.any (fun e => e.isZero || decide (e = Fp2.one)) = false)
    (hpush : pushAll cs stage r.2.2.2.1 = some cs') :
    SelOk (c.table, r.2.1.rho, r.2.1.es) := by
  obtain ⟨ht, hr, hem⟩ := JointRecTrueJ.checkSelected_record P plane pair lane s hist r c hcheck
  rw [hem, pushAll_singleton] at hpush
  have hp : pushOne cs (stage, lane, c.record) = some cs' := hpush
  obtain ⟨site, -, hg, -⟩ := pushOne_eq_some.mp hp
  obtain ⟨o, k, hsl, hlog, htc, -⟩ := ZK60.J.Blk.recordOf_some P c.table (claimPoint c.table r.2.1.rho)
    (oneMinusProd r.2.1.es) (maskCoef r.2.1.es c.table.extRound) (c.terminal.value pair) c.record hr
  rcases hg with ⟨⟨hspan, -, -, hfit, hlen, -, -, -, -, hpoint⟩, -⟩
  rw [htc] at hspan hfit hlen hpoint
  dsimp only at hspan hfit hlen hpoint
  have hcan : ∀ x ∈ claimPoint c.table r.2.1.rho, x.Canon := by
    intro x hx
    exact hpoint (w2 x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hlen' : (claimPoint c.table r.2.1.rho).length = c.table.log := by
    simpa only [List.length_map] using hlen
  obtain ⟨e, he, -⟩ := PlaneTermJ.terminalFor_some plane c.table r.2.1.rho r.2.1.es c.terminal ht
  have hext : c.table.extRound < r.2.1.es.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at he
    cases he
  have hfit' : o + 2 ^ c.table.log ≤ width := by omega
  exact ⟨hesC, hes, hext, hcan, hlen', hlog, o, k, hsl, hfit'⟩

/-- Original fixed-answer slot success supplies canonical extension
challenges and the exact no-zero/no-one refusal check. -/
theorem slot_result_checks {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc)
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (sp : SlotProof) (rc : SlotRec) (acc' : Acc)
    (h : ((slotProveFixedProg L hL key P D s active hist acc t).res H v base).1 = some (sp, rc, acc')) :
    (∀ e ∈ rc.es, e.Canon) ∧ rc.es.any (fun e => e.isZero || decide (e = Fp2.one)) = false := by
  obtain ⟨df, vals, ha, hc, hd, he, hdef, hval, hdr, hch, hsc, hrho, hes, hrest⟩ :=
    slotProveFixedProg_res_some L hL key P D s active hist acc t H v base sp rc acc' h
  constructor
  · rw [hes]
    intro e hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hm)
    exact ZK60.ProtocolClassify.challengeFp2Of_canon _
  · rw [hes]
    exact he

/-- The original J claim tail preserves the actual slot record. -/
theorem tail_record (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (tr : Tr) (r : SlotRun)
    (h : jStTail P sel s hist acc (.ok (sp, rc, ac, tr)) = .ok r) : r.2.1 = rc := by
  unfold jStTail at h
  dsimp only at h
  cases hd : P.define s hist rc.draws with
  | error e => rw [hd] at h; cases h
  | ok df =>
    rw [hd] at h
    dsimp only at h
    cases hc : ZK60.J.Blk.jSlotClaims P sel rc.rho rc.es rc.terms df.tabs 0 acc.claims [] with
    | error e => rw [hc] at h; cases h
    | ok cn =>
      rcases cn with ⟨cl, new⟩
      rw [hc] at h
      cases h
      rfl

/-- Successful selected post-processing exposes the original raw slot,
its terminal check, accepted push and exact appended record. -/
theorem post_selected (P : BlockParams) (lane : Lane) (stage : Stage) (prepared : PreparedPairSource)
    (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P (some lane) stage prepared s cur beta gamma alpha raw = some out) :
    ∃ sp rc ac r check pair next cs',
      raw.1 = some (sp, rc, ac) ∧
      jStTail P (some lane) s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rc, ac, raw.2)) = .ok r ∧
      r.2.1 = rc ∧ cur.pairs.take stage lane = some (pair, next) ∧
      checkSelected P (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s
        (histOf beta gamma alpha cur.recs) r = .ok check ∧
      pushAll cur.census stage r.2.2.2.1 = some cs' ∧
      out.2.recs = cur.recs ++ [r.2.1] ∧ out.2.census = cs' := by
  unfold ownedSlotPost at h
  cases hr : raw.1 with
  | none => rw [hr] at h; cases h
  | some v =>
    rcases v with ⟨sp, rc, ac⟩
    rw [hr] at h
    dsimp only at h
    cases hroute : jStRouteX P (some lane) s (histOf beta gamma alpha cur.recs) rc.draws with
    | error e => rw [hroute] at h; cases h
    | ok u =>
      rw [hroute] at h
      dsimp only at h
      cases ht : jStTail P (some lane) s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rc, ac, raw.2)) with
      | error e => rw [ht] at h; cases h
      | ok r =>
        rw [ht] at h
        dsimp only at h
        cases hp : cur.pairs.take stage lane with
        | none => rw [hp] at h; cases h
        | some pn =>
          rcases pn with ⟨pair, next⟩
          rw [hp] at h
          dsimp only at h
          cases hc : checkSelected P (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s
              (histOf beta gamma alpha cur.recs) r with
          | error e => rw [hc] at h; cases h
          | ok check =>
            rw [hc] at h
            dsimp only at h
            cases hpush : pushAll cur.census stage r.2.2.2.1 with
            | none => rw [hpush] at h; cases h
            | some cs' =>
              rw [hpush] at h
              have ho := Option.some.inj h
              refine ⟨sp, rc, ac, r, check, pair, next, cs', rfl, ht,
                tail_record P (some lane) s _ cur.acc sp rc ac raw.2 r ht, rfl, hc, hpush, ?_, ?_⟩
              · rw [← ho]; rfl
              · rw [← ho]; rfl

private theorem ite_some {α : Type} (active : Bool) (x : Option α) (out : α)
    (h : (if active then x else none) = some out) : active = true ∧ x = some out := by
  cases active
  · cases h
  · exact ⟨rfl, h⟩

attribute [local irreducible] slotProveFixedProg

/-- An ACTUAL accepted selected owned-slot step supplies the exact table
reader, all `SelOk` checks and the appended original record. -/
theorem owned_step_selected {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) (lane : Lane) (hsel : sel s = some lane)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some out) :
    let Ps := atLog P (elog s)
    let hist := histOf beta gamma alpha cur.recs
    ∃ r check pair next cs',
      active = true ∧ cur.pairs.take stage lane = some (pair, next) ∧
      (∃ df, Ps.define s hist r.2.1.draws = .ok df ∧ selectedPrivate lane 0 df.tabs = some (check.word, check.table)) ∧
      SelOk (check.table, r.2.1.rho, r.2.1.es) ∧
      checkSelected Ps (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s hist r = .ok check ∧
      pushAll cur.census stage r.2.2.2.1 = some cs' ∧
      out.2.recs = cur.recs ++ [r.2.1] ∧ out.2.census = cs' := by
  intro Ps hist
  unfold ownedSlotStepProg at h
  rw [hsel] at h
  dsimp only at h
  cases hp : cur.pairs.take stage lane with
  | none =>
    rw [hp] at h
    simp only [Option.map_none, Option.isSome_none, Bool.and_false] at h
    rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    change none = some out at h
    cases h
  | some pn =>
    rcases pn with ⟨pair, next⟩
    rw [hp] at h
    simp only [Option.map_some, Option.isSome_some, Bool.and_true] at h
    rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps
      (OwnedSlot.ownSlotData Ps (D s) lane (OwnedSlot.sourcePlane prepared cur.pairs.next) pair)
      s active hist cur.acc cur.tr).res H v base
    change (if active then ownedSlotPost Ps (some lane) stage prepared s cur beta gamma alpha raw else none) = some out at h
    obtain ⟨hact, hpost⟩ := ite_some active _ out h
    obtain ⟨sp, rc, ac, r, check, pair', next', cs', hr, ht, hrc, hpair, hcheck, hpush, happ, hcen⟩ :=
      post_selected Ps lane stage prepared s cur beta gamma alpha raw out hpost
    have hchecks := slot_result_checks hL B1SliceCore.JTrTag.stage.key Ps
      (OwnedSlot.ownSlotData Ps (D s) lane (OwnedSlot.sourcePlane prepared cur.pairs.next) pair)
      s active hist cur.acc cur.tr H v base sp rc ac hr
    have hesC : ∀ e ∈ r.2.1.es, e.Canon := by rw [hrc]; exact hchecks.1
    have hes : r.2.1.es.any (fun e => e.isZero || decide (e = Fp2.one)) = false := by
      rw [hrc]
      exact hchecks.2
    exact ⟨r, check, pair', next', cs', hact, hp.symm.trans hpair,
      checkSelected_origin Ps _ pair' lane s hist r check hcheck,
      selection_ok Ps _ pair' lane s hist r check stage cur.census cs' hcheck hesC hes hpush,
      hcheck, hpush, happ, hcen⟩

/-- One selected one-word terminal with extension challenge two. -/
def fixtureTerm : SelectedTerminal :=
  ⟨[(0, w2 Fp2.one)], 0, [], [], ZkSDJCen.nvTwo, [], Fp2.zero⟩

def fixtureDef : SlotDef := ⟨[.priv ZkSDJCen.nvPriv], fun _ => Fp2.zero, []⟩

def fixtureP : BlockParams := { QLTopB.cBlkP with define := fun _ _ _ => .ok fixtureDef }

def fixtureRecord : TermClaim := ZkSDJCen.selTcOf ZkSDJCen.nvSel 0 Fp2.one (fixtureTerm.value Fp2.zero)

def fixtureRun : SlotRun :=
  (⟨Fp2.zero, [], [fixtureTerm.value Fp2.zero]⟩,
    ⟨[], Fp2.one, Fp2.zero, Fp2.zero, [], [ZkSDJCen.nvTwo], [fixtureTerm.value Fp2.zero], Fp2.zero⟩,
    {}, [(.input, fixtureRecord)], SolB1DFixedDraws.fixtureTr)

def fixtureCheck : SelectedCheck := ⟨0, ZkSDJCen.nvPriv, fixtureTerm, fixtureRecord⟩
def fixtureHist : Hist := histOf Fp2.zero Fp2.zero Fp2.zero []

/-- A synthetic prefix exercises the final site's original push checks. -/
def fixtureCensus : Census := List.replicate (sites - 1) (0, fixtureRecord)

theorem fixture_terminal : terminalFor [Fp.zero] ZkSDJCen.nvPriv [] [ZkSDJCen.nvTwo] = some fixtureTerm := rfl

theorem fixture_check : checkSelected fixtureP [Fp.zero] Fp2.zero .input 0 fixtureHist fixtureRun = .ok fixtureCheck := by
  apply OwnedSlotRefusal.checkSelected_total fixtureP [Fp.zero] Fp2.zero .input 0 fixtureHist fixtureRun
    fixtureDef 0 ZkSDJCen.nvPriv fixtureTerm fixtureRecord rfl rfl fixture_terminal rfl rfl
  · exact ZkSDJCen.selRec_eq ZkSDJCen.nvSel 0 Fp2.one rfl (by decide) (fixtureTerm.value Fp2.zero)
  · rfl

theorem fixture_site_ok : SiteClaimOk (sites - 1) (sites - 1) fixtureRecord := by decide +kernel

theorem fixture_push : pushAll fixtureCensus .outC [(.input, fixtureRecord)] =
    some (fixtureCensus ++ [(sites - 1, fixtureRecord)]) := by
  rw [pushAll_singleton]
  unfold censusPush
  change (if SiteClaimOk fixtureCensus.length (sites - 1) fixtureRecord then
    some (fixtureCensus ++ [(sites - 1, fixtureRecord)]) else none) = _
  have hl : fixtureCensus.length = sites - 1 := by simp [fixtureCensus]
  rw [hl, ite_eq_left fixture_site_ok]

/-- The main selected-check bridge is instantiated at actual accepted
terminal-check and census-push computations. -/
theorem fixture_valid : SelOk ZkSDJCen.nvSel :=
  selection_ok fixtureP [Fp.zero] Fp2.zero .input 0 fixtureHist fixtureRun fixtureCheck .outC fixtureCensus
    (fixtureCensus ++ [(sites - 1, fixtureRecord)]) fixture_check ZkSDJCen.nvSel_ok.1 ZkSDJCen.nvSel_ok.2.1 fixture_push

def fixtureBadRecord : TermClaim := ZkSDJCen.selTcOf ZkSDJCen.nvBad 0 Fp2.one Fp2.zero

/-- At challenge one the actual census rejects the zero data coefficient. -/
theorem fixture_bad_push : pushAll fixtureCensus .outC [(.input, fixtureBadRecord)] = none := by
  rw [pushAll_singleton]
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := checkSelected fixtureP [Fp.zero] Fp2.zero .input 0 fixtureHist fixtureRun = .ok fixtureCheck ∧
    pushAll fixtureCensus .outC [(.input, fixtureRecord)] = some (fixtureCensus ++ [(sites - 1, fixtureRecord)])
  honestAccepts _ := SelOk ZkSDJCen.nvSel ∧ ¬ SelOk ZkSDJCen.nvBad ∧
    pushAll fixtureCensus .outC [(.input, fixtureBadRecord)] = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_check, fixture_push⟩, fixture_valid, ZkSDJCen.nvBad_not, fixture_bad_push⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DSelected
