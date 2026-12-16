/-
Generated token-claim provenance in the original fixed-answer input slots.
The claim tail is read directly; no oracle realization is assumed.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSelected
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
import ZK60Formal.Lib.SegmentRun.JHonest.InpClaimJ
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenClaim

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights (tokenClaim buildClaim_token)
open ZK60.J.Blk (jSlotClaims)
open ZK60.ProtocolClassify (incDefIO_ok incDefZS_ok)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- Successful original claim-tail processing exposes the exact claim list. -/
theorem tail_claims (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (tr : Tr) (r : OwnedSlot.SlotRun)
    (h : jStTail P sel s hist acc (.ok (sp, rc, ac, tr)) = .ok r) :
    ∃ df new, P.define s hist rc.draws = .ok df ∧
      jSlotClaims P sel rc.rho rc.es rc.terms df.tabs 0 acc.claims [] =
        .ok (r.2.2.1.claims, new) := by
  unfold jStTail at h
  dsimp only at h
  cases hd : P.define s hist rc.draws with
  | error e => rw [hd] at h; cases h
  | ok df =>
    rw [hd] at h
    dsimp only at h
    cases hc : jSlotClaims P sel rc.rho rc.es rc.terms df.tabs 0 acc.claims [] with
    | error e => rw [hc] at h; cases h
    | ok cn =>
      rcases cn with ⟨cl, new⟩
      rw [hc] at h
      cases h
      exact ⟨df, new, rfl, hc⟩

/-- Both branches of the original post-processing append the checked claim tail. -/
theorem post_tail (P : BlockParams) (sel : Option Lane) (stage : Stage) (prepared : PreparedPairSource)
    (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha raw = some out) :
    ∃ sp rc ac r, raw.1 = some (sp, rc, ac) ∧
      jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rc, ac, raw.2)) = .ok r ∧
      out.2.acc.claims = r.2.2.1.claims := by
  unfold ownedSlotPost at h
  cases hr : raw.1 with
  | none => rw [hr] at h; cases h
  | some v =>
    rcases v with ⟨sp, rc, ac⟩
    rw [hr] at h
    dsimp only at h
    cases hroute : jStRouteX P sel s (histOf beta gamma alpha cur.recs) rc.draws with
    | error e => rw [hroute] at h; cases h
    | ok u =>
      rw [hroute] at h
      dsimp only at h
      cases ht : jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp, rc, ac, raw.2)) with
      | error e => rw [ht] at h; cases h
      | ok r =>
        rw [ht] at h
        dsimp only at h
        cases hs : sel with
        | none =>
          rw [hs] at h
          rw [hs] at ht
          dsimp only at h
          refine ⟨sp, rc, ac, r, rfl, ht, ?_⟩
          rw [← Option.some.inj h]
          rfl
        | some lane =>
          rw [hs] at h
          rw [hs] at ht
          dsimp only at h
          cases hp : cur.pairs.take stage lane with
          | none => rw [hp] at h; cases h
          | some pn =>
            rcases pn with ⟨pair, next⟩
            rw [hp] at h
            dsimp only at h
            cases hc : OwnedSlot.checkSelected P (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s
                (histOf beta gamma alpha cur.recs) r with
            | error e => rw [hc] at h; cases h
            | ok check =>
              rw [hc] at h
              dsimp only at h
              cases hpush : pushAll cur.census stage r.2.2.2.1 with
              | none => rw [hpush] at h; cases h
              | some cs' =>
                rw [hpush] at h
                refine ⟨sp, rc, ac, r, rfl, ht, ?_⟩
                rw [← Option.some.inj h]
                rfl

attribute [local irreducible] slotProveFixedProg

/-- An accepted fixed-answer owned slot exposes generated draws and the
unchanged claim processor, including selected branches. -/
theorem owned_step_claims {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some out) :
    let Ps := atLog P (elog s)
    ∃ (rc : SlotRec) (df : SlotDef) (new : List (Lane × TermClaim)),
      Ps.define s (histOf beta gamma alpha cur.recs) rc.draws = .ok df ∧
      rc.draws.length = Ps.draws s ∧ (∀ d ∈ rc.draws, d.Canon) ∧
      jSlotClaims Ps (sel s) rc.rho rc.es rc.terms df.tabs 0 cur.acc.claims [] =
        .ok (out.2.acc.claims, new) := by
  intro Ps
  let info : Option (Lane × Fp2 × List Fp) := match sel s with
    | none => none
    | some lane => (cur.pairs.take stage lane).map
        (fun pn => (lane, pn.1, OwnedSlot.sourcePlane prepared cur.pairs.next))
  let act := active && match sel s with | none => true | some _ => info.isSome
  let data := match info with
    | none => D s Fp2.zero
    | some (lane, pair, plane) => OwnedSlot.ownSlotData Ps (D s) lane plane pair
  let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps data s act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H v base
  have hp : (if act then ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw else none) = some out := by
    unfold ownedSlotStepProg at h
    rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    exact h
  have hpost : ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw = some out := by
    cases ha : act with
    | false => rw [ha] at hp; cases hp
    | true => rw [ha] at hp; exact hp
  obtain ⟨sp, rc, ac, r, hr, ht, hcl⟩ := post_tail Ps (sel s) stage prepared s cur beta gamma alpha raw out hpost
  obtain ⟨df, new, hd, hc⟩ := tail_claims Ps (sel s) s _ cur.acc sp rc ac raw.2 r ht
  obtain ⟨df', vals, _, _, _, _, _, _, hdr, _⟩ :=
    slotProveFixedProg_res_some L hL B1SliceCore.JTrTag.stage.key Ps data s act
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr H v base sp rc ac hr
  refine ⟨rc, df, new, hd, ?_, ?_, ?_⟩
  · rw [hdr, List.length_map, List.length_range]
  · rw [hdr]
    intro d hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact ZK60.ProtocolClassify.challengeFp2Of_canon _
  · rw [hcl]
    exact hc

/-- A state invariant propagates through the original fixed-answer slot loop. -/
theorem loop_invariant {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (I : ℕ → SlotCursor → Prop)
    (hstep : ∀ s active cur base sp next,
      ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some (sp, next) →
      I s cur → I (s + 1) next) :
    ∀ n active s cur base sps last, I s cur →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 =
        some (sps, last) → I (s + n) last
  | 0, active, s, cur, base, sps, last, hi, h => by
    change (if active then some ([], cur) else none) = some (sps, last) at h
    cases active with
    | false => cases h
    | true =>
      cases Option.some.inj h
      exact hi
  | n + 1, active, s, cur, base, sps, last, hi, h => by
    unfold ownedSlotsFixedProg at h
    rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base
      (B1StageShape.ownedSlotStepProg_ptLen L hL P elog sel D prepared stage beta gamma alpha s active cur)] at h
    let raw := (ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base
    cases hs : raw.1 with
    | none =>
      change ((match raw.1 with
        | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
            {cur with tr := raw.2}).andThen (fun rest => .ret (none, rest.2))
        | some (sp, next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
            (fun rest => match rest.1 with | none => .ret (none, rest.2) | some (tail, end_) => .ret (some (sp :: tail, end_), rest.2))).res
          H v (base + slotFixedLen P s)).1 = some (sps, last) at h
      rw [hs, PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
        (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n false (s + 1) _)] at h
      change none = some (sps, last) at h
      cases h
    | some p =>
      rcases p with ⟨sp, next⟩
      change ((match raw.1 with
        | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
            {cur with tr := raw.2}).andThen (fun rest => .ret (none, rest.2))
        | some (sp, next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
            (fun rest => match rest.1 with | none => .ret (none, rest.2) | some (tail, end_) => .ret (some (sp :: tail, end_), rest.2))).res
          H v (base + slotFixedLen P s)).1 = some (sps, last) at h
      rw [hs, PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
        (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next)] at h
      let rest := (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res
        H v (base + slotFixedLen P s)
      change (PProg.res H v (match rest.1 with
        | none => PProg.ret (none, rest.2)
        | some (tail, end_) => PProg.ret (some (sp :: tail, end_), rest.2))
        (base + slotFixedLen P s + slotsFixedLen P (s + 1) n)).1 = some (sps, last) at h
      cases ht : rest.1 with
      | none => rw [ht] at h; change none = some (sps, last) at h; cases h
      | some p =>
        rcases p with ⟨tail, end_⟩
        rw [ht] at h
        change some (sp :: tail, end_) = some (sps, last) at h
        cases Option.some.inj h
        have hi' := hstep s active cur base sp next hs hi
        have hr := loop_invariant hL P elog sel D prepared stage beta gamma alpha H v I hstep
          n true (s + 1) next (base + slotFixedLen P s) tail last hi' ht
        simpa only [Nat.add_succ, Nat.succ_add] using hr

/-- The later native input definitions push no token claim, at the actual
fixed-answer canonical draws, independently of the history. -/
theorem inc_later_no_inp (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (s : ℕ) (hs : 1 ≤ s) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hlen : dr.length = (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s)
    (hcan : ∀ d ∈ dr, d.Canon)
    (hdf : (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).define s hist dr = .ok df) :
    AuditJ.pushedPrivs (jIncSel s) .inp df.tabs = [] := by
  change incDefine V.pub V.geo cx s hist dr = .ok df at hdf
  change dr.length = incDraws V.pub s at hlen
  match s, hs, hdf, hlen with
  | 0, hs, _, _ => exact absurd hs (by decide)
  | 1, _, hdf, hlen =>
    have hl : dr.length = 17 := by rw [hlen]; show V.pub.tiLog + 4 + 1 = 17; rw [hti]
    have hh := incDefQZC_eq_of_ok V.pub V.geo cx hti dr hl hcan df hdf
    dsimp only at hh
    subst hh
    rfl
  | 2, _, hdf, hlen =>
    have hl : dr.length = 20 := by rw [hlen]; show V.pub.vocLog + 2 + 1 = 20; rw [hvoc]
    have hh := incDefTZC_eq_of_ok V.pub V.geo cx hvoc dr hl hcan df hdf
    dsimp only at hh
    subst hh
    rfl
  | 3, _, hdf, _ =>
    change incDefZS V.pub V.geo = .ok df at hdf
    have hh := incDefZS_ok V.pub V.geo
    dsimp only at hh
    rw [hh] at hdf
    cases hdf
    rfl
  | k + 4, _, hdf, _ => cases hdf

/-- The provenance needed for native token pair independence retains only
ordinary claim parts, allowing the terminal value to vary. -/
def Generated (cl : List Block.ZClaim) : Prop :=
  ∃ cd cm pt, claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero]

/-- Native slot zero appends exactly the generated token claim to an empty
input claim list. All public width and mask-row pins are explicit here. -/
theorem first_generated (V : IncV) (cx : IncCtx)
    (hw : clog2 V.pub.inEpWords = 8) (he : V.pub.epLogN = 8) (hm : V.geo.epDataRows = 1)
    (hist : Hist) (rc : SlotRec) (df : SlotDef) (cl cl' : Claims4) (new : List (Lane × TermClaim))
    (h0 : cl.inp = [])
    (hdf : (atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0)).define 0 hist rc.draws = .ok df)
    (hc : jSlotClaims (atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0)) (jIncSel 0)
      rc.rho rc.es rc.terms df.tabs 0 cl [] = .ok (cl', new)) : Generated cl'.inp := by
  change incDefIO V.pub V.geo rc.draws = .ok df at hdf
  have hd := incDefIO_ok V.pub V.geo rc.draws
  dsimp only at hd
  rw [hd] at hdf
  cases hdf
  rw [show jIncSel 0 = none from rfl] at hc
  simp only [jSlotClaims, Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨hc, _⟩ := hc
  let p : Priv := ⟨.inp, [(0, Fp2.one)], clog2 V.pub.inEpWords, rhoC 0 (clog2 V.pub.inEpWords), V.geo.epDataRows, 0⟩
  have hp := buildClaim_token (atLog (V.bp cx) (incElog V.pub V.geo.bLogN 0)) p
    (claimPoint p rc.rho) (oneMinusProd rc.es) (maskCoef rc.es 0) (rc.terms.getD (0 + 1) Fp2.zero)
    rfl rfl hw hm (by change V.pub.epLogN = 8; exact he)
  refine ⟨oneMinusProd rc.es, maskCoef rc.es 0, claimPoint p rc.rho, ?_⟩
  rw [← hc]
  simp only [Claims4.push, h0, List.nil_append]
  rw [hp]
  rfl

/-- The accepted four-slot input program generates the native token parts;
neither a serving oracle nor a separate claim-shape premise is required. -/
theorem input_loop_generated {L : ℕ} (hL : 2 ^ 20 ≤ L) (V : IncV) (cx : IncCtx)
    (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hw : clog2 V.pub.inEpWords = 8) (he : V.pub.epLogN = 8) (hm : V.geo.epDataRows = 1)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (active : Bool) (slots : List SlotProof)
    (h0 : cur0.acc.claims.inp = [])
    (hl : ((ownedSlotsFixedProg L hL (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC
      b g a 4 active 0 cur0).res H v base).1 = some (slots, cur1)) : Generated cur1.acc.claims.inp := by
  let I : ℕ → SlotCursor → Prop := fun s cur => if s = 0 then cur.acc.claims.inp = [] else Generated cur.acc.claims.inp
  have hstep : ∀ s act cur at_ sp next,
      ((ownedSlotStepProg L hL (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a s act cur).res H v at_).1 = some (sp, next) →
      I s cur → I (s + 1) next := by
    intro s act cur at_ sp next hs hi
    obtain ⟨rc, df, new, hd, hlen, hcan, hc⟩ := owned_step_claims hL (V.bp cx) (incElog V.pub V.geo.bLogN)
      jIncSel D prepared .inC b g a s act cur H v at_ (sp, next) hs
    by_cases hz : s = 0
    · subst s
      exact first_generated V cx hw he hm _ rc df cur.acc.claims next.acc.claims new hi hd hc
    · have hi' : Generated cur.acc.claims.inp := by simpa only [I, ite_eq_right hz] using hi
      have hnp := inc_later_no_inp V cx hti hvoc s (by omega) _ rc.draws df hlen hcan hd
      have hkeep := IoClaimsJ.jSlotClaims_keep (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))
        rc.rho rc.es rc.terms .inp Claims4.inp IoClaimsJ.get_inp (jIncSel s) df.tabs 0 cur.acc.claims []
        next.acc.claims new hnp hc
      change Generated next.acc.claims.inp
      rw [hkeep]
      exact hi'
  have hi : I 0 cur0 := h0
  exact loop_invariant hL (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a H v I hstep
    4 active 0 cur0 base slots cur1 hi hl


open ZK60.ProtocolClassify (StgSame shdP_incPub_logs shdP_clog2_256)
open NativeWiring (NativeConfig NativeSample ShieldInstance)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InPrefixOk InStageCuts SlotsResult inputAMLen cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncSlotsProg jIncP0 rootAbsPairs rootAbsPairs_lab64)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (commitTableFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open private input_slots_res from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The original accepted input prefix supplies token provenance directly
from its fixed-answer slot loop and empty initial claims. -/
theorem prefix_generated {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (hti : C.input.pub.tiLog = 12) (hvoc : C.input.pub.vocLog = 17)
    (hw : clog2 C.input.pub.inEpWords = 8) (he : C.input.pub.epLogN = 8) (hm : C.input.geo.epDataRows = 1)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H v base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps, cur)) : Generated cur.acc.claims.inp := by
  let act := active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
    !incAlphaBad (incCtx C.input.pub c.am.2.2.1)
  let bSl := base + 4 + inputAMLen
  let tidH : FullSaltedCoinsCountBridge.JTreeId := .inl .inH
  let treeH := (commitTableFixedProg L hL cs tidH (s.input.h c.am.2.2.1)).res H v bSl
  let tH := (trAbsOpsFixedProg L hL .stage c.am.2.2.2
    (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
    (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen tidH)
  let start := slotStart ⟨c.am.1.getRoot, c.am.2.1.getRoot, treeH.getRoot, c.am.2.2.1, tH⟩
    before.owner.pairs before.joint.census
  let D := (algorithmsR lrV2 C ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij).inSlot s c.am.2.2.1
  let loop := (ownedSlotsFixedProg L hL (C.input.bp (incCtx C.input.pub c.am.2.2.1))
    (incElog C.input.pub C.input.geo.bLogN) jIncSel D before.owner.sourceSeal.prepared .inC
    Fp2.zero Fp2.zero Fp2.zero 4 act 0 start).res H v (bSl + treePtLen tidH + 3)
  have hr := input_slots_res hL tidH C hStg H v bSl cs s before act
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2
  have hl : loop.1 = some (sps, cur) := by
    have hx := congrArg (fun r : SlotsResult => r.2.2.1) (hp.2.2.trans hr)
    exact hx.symm.trans hs
  exact input_loop_generated hL C.input (incCtx C.input.pub c.am.2.2.1) hti hvoc hw he hm
    D before.owner.sourceSeal.prepared Fp2.zero Fp2.zero Fp2.zero start cur H v
    (bSl + treePtLen tidH + 3) act sps rfl hl

/-- One-sided public pins at the actual salted rule input; no legacy stage
record is compared with the deployed record. -/
theorem native_prefix_generated {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : ShieldInstance)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs (shieldConfigR lrV2 P) s active before H v base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps, cur)) : Generated cur.acc.claims.inp := by
  obtain ⟨hti, hvoc, hep, _, _⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
  have hw : clog2 (shieldConfigR lrV2 P).input.pub.inEpWords = 8 := by
    change clog2 (ZK60.ProtocolClassify.shdP_incPub P.statement P.embeddingDigest P.embeddingFold).inEpWords = 8
    rw [hep, shdP_clog2_256]
  exact prefix_generated hL (shieldConfigR lrV2 P) (B1StageRunIn.shieldConfigR_inc_stgSame P)
    hti hvoc hw rfl rfl cs s active before H v base c hp sps cur hs

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf mkStartState jInBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk)

/-- Every proved global endpoint packet has generated native token parts.
All slot, cursor and public geometry premises are discharged internally. -/
theorem ends_generated {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + ZK60.ProtocolClassify.abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let st := mkStartState s h.header h.source
    Generated (cursorOf st e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2).acc.claims.inp := by
  intro s h st
  obtain ⟨sps, hs⟩ := he.2.2.2.1
  exact native_prefix_generated hL (dInstStatic cfg (verdictOf x)) cs s true st H v jInBase e.input
    he.2.1 sps _ hs

/-- Ordinary claim-part coupling transports generated token provenance. -/
theorem generated_of_parts (cl ref : List Block.ZClaim)
    (hp : claimParts cl = claimParts ref) (hg : Generated ref) : Generated cl := by
  obtain ⟨cd, cm, pt, hh⟩ := hg
  exact ⟨cd, cm, pt, hp.trans hh⟩


/-- Small native-geometry claim-tail fixture, separate from a production
serving vector. The unchanged tail computes and returns this claim. -/
def tokenClaimPrivNV : Priv := ⟨.inp, [(0, Fp2.one)], 8, rhoC 0 8, 1, 0⟩
def tokenClaimDefNV : SlotDef := ⟨[.priv tokenClaimPrivNV], fun _ => Fp2.zero, []⟩
def tokenClaimParamsNV : BlockParams :=
  { QLTopB.cBlkP with endpointLogN := 8, define := fun _ _ _ => .ok tokenClaimDefNV }
def tokenClaimRecordNV : SlotRec :=
  ⟨[], Fp2.one, Fp2.zero, Fp2.zero, List.replicate 8 Fp2.zero, [⟨⟨2⟩, ⟨0⟩⟩], [Fp2.zero], Fp2.zero⟩
def tokenClaimProofNV : SlotProof := ⟨Fp2.zero, [], [Fp2.zero]⟩
def tokenClaimValueNV : Block.ZClaim :=
  buildClaim tokenClaimParamsNV tokenClaimPrivNV (claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho)
    (oneMinusProd tokenClaimRecordNV.es) (maskCoef tokenClaimRecordNV.es 0) Fp2.zero
def tokenClaimRunNV : OwnedSlot.SlotRun :=
  (tokenClaimProofNV, tokenClaimRecordNV, {claims := {inp := [tokenClaimValueNV]}}, [], SolB1DFixedDraws.fixtureTr)

theorem token_claim_tail_nv : jStTail tokenClaimParamsNV none 0 (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
    (.ok (tokenClaimProofNV, tokenClaimRecordNV, {}, SolB1DFixedDraws.fixtureTr)) = .ok tokenClaimRunNV := rfl

theorem token_claim_generated_nv : Generated tokenClaimRunNV.2.2.1.claims.inp := by
  obtain ⟨df, new, hd, hc⟩ := tail_claims tokenClaimParamsNV none 0 (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
    tokenClaimProofNV tokenClaimRecordNV {} SolB1DFixedDraws.fixtureTr tokenClaimRunNV token_claim_tail_nv
  have hp := buildClaim_token tokenClaimParamsNV tokenClaimPrivNV
    (claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho) (oneMinusProd tokenClaimRecordNV.es)
    (maskCoef tokenClaimRecordNV.es 0) Fp2.zero rfl rfl rfl rfl rfl
  refine ⟨oneMinusProd tokenClaimRecordNV.es, maskCoef tokenClaimRecordNV.es 0,
    claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho, ?_⟩
  change claimParts [tokenClaimValueNV] = _
  rw [tokenClaimValueNV, hp]

theorem token_claim_header_nv : tokenEpHdrOk [tokenClaimValueNV] 1 256 = true := by decide +kernel

def tokenClaimBadNV : Block.ZClaim :=
  buildClaim tokenClaimParamsNV {tokenClaimPrivNV with maskRow := 2}
    (claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho)
    (oneMinusProd tokenClaimRecordNV.es) (maskCoef tokenClaimRecordNV.es 0) Fp2.zero

theorem token_claim_bad_header_nv : tokenEpHdrOk [tokenClaimBadNV] 1 256 = false := by decide +kernel

/-- The real claim tail produces generated native parts and its header
accepts; shifting the reserved mask row fails the same header check. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jStTail tokenClaimParamsNV none 0 (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
      (.ok (tokenClaimProofNV, tokenClaimRecordNV, {}, SolB1DFixedDraws.fixtureTr)) = .ok tokenClaimRunNV ∧
    tokenEpHdrOk [tokenClaimValueNV] 1 256 = true
  honestAccepts _ := Generated tokenClaimRunNV.2.2.1.claims.inp ∧ tokenEpHdrOk [tokenClaimBadNV] 1 256 = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨token_claim_tail_nv, token_claim_header_nv⟩, token_claim_generated_nv, token_claim_bad_header_nv⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenClaim
