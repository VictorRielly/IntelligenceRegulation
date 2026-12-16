/-
Public functional terms from successful original fixed-answer slot loops.
Private accumulator values are erased before comparing the native runs.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DMProof
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenClaim
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotN)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open ZK60.J.Blk (jSlotClaims)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- Challenges and ordinary functional terms, without their private values. -/
def maskAccData (a : Acc) : List Fp2 × List (List (ℕ × List Fp2)) × List (List (ℕ × List Fp2)) :=
  (a.cs,a.fs.map Block.MaskFunctional.terms,a.hostFs.map Block.MaskFunctional.terms)

def maskCursorData (c : SlotCursor) := (c.recs.map SlotRec.draws,maskAccData c.acc)

/-- A slot's private scalar, terminal value and claim terms do not enter
its ordinary mask-functional metadata. -/
theorem slotAcc_mask_congr (P : BlockParams) (s : ℕ) (a b : Acc) (df dg : SlotDef)
    (c sc₁ sc₂ g₁ g₂ : Fp2) (full ts₁ ts₂ : List Fp2)
    (ha : maskAccData a = maskAccData b) (hd : df.hosted = dg.hosted) :
    maskAccData (slotAcc P s a df c sc₁ g₁ full ts₁) =
      maskAccData (slotAcc P s b dg c sc₂ g₂ full ts₂) := by
  change (a.cs,a.fs.map Block.MaskFunctional.terms,a.hostFs.map Block.MaskFunctional.terms) =
    (b.cs,b.fs.map Block.MaskFunctional.terms,b.hostFs.map Block.MaskFunctional.terms) at ha
  have hc : a.cs = b.cs := congrArg Prod.fst ha
  have hf : a.fs.map Block.MaskFunctional.terms = b.fs.map Block.MaskFunctional.terms := congrArg (fun z => z.2.1) ha
  have hh : a.hostFs.map Block.MaskFunctional.terms = b.hostFs.map Block.MaskFunctional.terms := congrArg (fun z => z.2.2) ha
  cases hk : P.kind s <;>
    simp only [maskAccData,slotAcc,hk,List.map_append,List.map_cons,List.map_nil]
  all_goals rw [hc,hf,hh] <;> rw [hd]

theorem tail_mask_data (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (tr : Tr) (r : OwnedSlot.SlotRun)
    (h : jStTail P sel s hist acc (.ok (sp,rc,ac,tr)) = .ok r) :
    r.2.1 = rc ∧ maskAccData r.2.2.1 = maskAccData ac := by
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
      rcases cn with ⟨cl,new⟩
      rw [hc] at h
      cases h
      exact ⟨rfl,rfl⟩

theorem append_mask_data (cur : SlotCursor) (r : OwnedSlot.SlotRun) (p : LivePairs) (c : Census) :
    maskCursorData (appendSlot cur r p c).2 =
      (cur.recs.map SlotRec.draws ++ [r.2.1.draws],maskAccData r.2.2.1) := by
  simp only [maskCursorData,appendSlot,List.map_append,List.map_cons,List.map_nil]

/-- Selected and unselected branches preserve the original slot's mask
metadata through the unchanged tail and cursor append. -/
theorem post_mask_data (P : BlockParams) (sel : Option Lane) (stage : Stage) (prepared : PreparedPairSource)
    (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha raw = some out) :
    ∃ sp rc ac, raw.1 = some (sp,rc,ac) ∧
      maskCursorData out.2 = (cur.recs.map SlotRec.draws ++ [rc.draws],maskAccData ac) := by
  unfold ownedSlotPost at h
  cases hr : raw.1 with
  | none => rw [hr] at h; cases h
  | some v =>
    rcases v with ⟨sp,rc,ac⟩
    rw [hr] at h
    dsimp only at h
    cases hroute : jStRouteX P sel s (histOf beta gamma alpha cur.recs) rc.draws with
    | error e => rw [hroute] at h; cases h
    | ok u =>
      rw [hroute] at h
      dsimp only at h
      cases ht : jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp,rc,ac,raw.2)) with
      | error e => rw [ht] at h; cases h
      | ok r =>
        rw [ht] at h
        dsimp only at h
        have hm := tail_mask_data P sel s (histOf beta gamma alpha cur.recs) cur.acc sp rc ac raw.2 r ht
        cases hs : sel with
        | none =>
          rw [hs] at h
          dsimp only at h
          refine ⟨sp,rc,ac,rfl,?_⟩
          rw [← Option.some.inj h,append_mask_data,hm.1,hm.2]
        | some lane =>
          rw [hs] at h
          dsimp only at h
          cases hp : cur.pairs.take stage lane with
          | none => rw [hp] at h; cases h
          | some pn =>
            rcases pn with ⟨pair,next⟩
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
                refine ⟨sp,rc,ac,rfl,?_⟩
                rw [← Option.some.inj h,append_mask_data,hm.1,hm.2]

attribute [local irreducible] slotProveFixedProg

/-- The complete ordinary metadata of one successful original slot is
fixed by its public program, answer vector and incoming metadata. -/
theorem owned_step_mask_data {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some out) :
    let Ps := atLog P (elog s)
    let dr := (List.range (Ps.draws s)).map (fun k => challengeFp2Of (v (base + k)))
    let ch := challengeFp2Of (v (base + Ps.draws s + 1))
    let full := (List.range (slotN Ps s)).map (fun k => challengeFp2Of (v (base + Ps.draws s + 3 + 2 * k + 1)))
    ∃ df, Ps.define s (histOf beta gamma alpha cur.recs) dr = .ok df ∧
      maskCursorData out.2 = (cur.recs.map SlotRec.draws ++ [dr],
        maskAccData (slotAcc Ps s cur.acc df ch Fp2.zero Fp2.zero full [])) := by
  intro Ps dr ch full
  let info : Option (Lane × Fp2 × List Fp) := match sel s with
    | none => none
    | some lane => (cur.pairs.take stage lane).map
        (fun pn => (lane,pn.1,OwnedSlot.sourcePlane prepared cur.pairs.next))
  let act := active && match sel s with | none => true | some _ => info.isSome
  let data := match info with
    | none => D s Fp2.zero
    | some (lane,pair,plane) => OwnedSlot.ownSlotData Ps (D s) lane plane pair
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
  obtain ⟨sp,rc,ac,hr,hout⟩ := post_mask_data Ps (sel s) stage prepared s cur beta gamma alpha raw out hpost
  obtain ⟨df,vals,_,_,hd,_,_,_,hdr,_,_,_,_,_,_,_,_,hac⟩ :=
    slotProveFixedProg_res_some L hL B1SliceCore.JTrTag.stage.key Ps data s act
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr H v base sp rc ac hr
  have hm : maskAccData ac = maskAccData (slotAcc Ps s cur.acc df ch Fp2.zero Fp2.zero full []) := by
    rw [hac]
    exact slotAcc_mask_congr Ps s cur.acc cur.acc df df ch _ _ _ _ full _ _ rfl rfl
  refine ⟨df,hd,?_⟩
  rw [hout,hdr,hm]

/-- Two successful original owned steps agree after erasing private values.
Neither data canonicality nor an ordinary-oracle execution is required. -/
theorem owned_step_mask_congr {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D₁ D₂ : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (act₁ act₂ : Bool) (cur₁ cur₂ : SlotCursor)
    (hm : maskCursorData cur₁ = maskCursorData cur₂)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (sp₁ sp₂ : SlotProof) (next₁ next₂ : SlotCursor)
    (h₁ : ((ownedSlotStepProg L hL P elog sel D₁ prep₁ stage beta gamma alpha s act₁ cur₁).res H v base).1 = some (sp₁,next₁))
    (h₂ : ((ownedSlotStepProg L hL P elog sel D₂ prep₂ stage beta gamma alpha s act₂ cur₂).res H v base).1 = some (sp₂,next₂)) :
    maskCursorData next₁ = maskCursorData next₂ := by
  obtain ⟨df₁,hd₁,ho₁⟩ := owned_step_mask_data hL P elog sel D₁ prep₁ stage beta gamma alpha s act₁ cur₁ H v base (sp₁,next₁) h₁
  obtain ⟨df₂,hd₂,ho₂⟩ := owned_step_mask_data hL P elog sel D₂ prep₂ stage beta gamma alpha s act₂ cur₂ H v base (sp₂,next₂) h₂
  have hdr : cur₁.recs.map SlotRec.draws = cur₂.recs.map SlotRec.draws := congrArg Prod.fst hm
  have ha : maskAccData cur₁.acc = maskAccData cur₂.acc := congrArg Prod.snd hm
  have hh : histOf beta gamma alpha cur₁.recs = histOf beta gamma alpha cur₂.recs := by
    unfold histOf
    rw [hdr]
  rw [hh] at hd₁
  have hd : df₁ = df₂ := Except.ok.inj (hd₁.symm.trans hd₂)
  rw [ho₁,ho₂]
  refine Prod.ext (congrArg (fun ds => ds ++ [_]) hdr) ?_
  exact slotAcc_mask_congr _ s cur₁.acc cur₂.acc df₁ df₂ _ _ _ _ _ _ _ _ ha (congrArg SlotDef.hosted hd)

/-- Success of the original recursive loop exposes the successful first
step and its original tail, at the actual fixed position. -/
theorem owned_loop_mask_cons {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha (n + 1) active s cur).res H v base).1 = some (sps,last)) :
    ∃ sp next tail,
      ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some (sp,next) ∧
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res H v (base + slotFixedLen P s)).1 = some (tail,last) := by
  unfold ownedSlotsFixedProg at h
  rw [PProg.res_andThen H v _ _ (slotFixedLen P s) base
    (B1StageShape.ownedSlotStepProg_ptLen L hL P elog sel D prepared stage beta gamma alpha s active cur)] at h
  let raw := (ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base
  cases hs : raw.1 with
  | none =>
    change ((match raw.1 with
      | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
          {cur with tr := raw.2}).andThen (fun rest => .ret (none,rest.2))
      | some (sp,next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
          (fun rest => match rest.1 with | none => .ret (none,rest.2) | some (tail,end_) => .ret (some (sp :: tail,end_),rest.2))).res
        H v (base + slotFixedLen P s)).1 = some (sps,last) at h
    rw [hs,PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
      (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n false (s + 1) _)] at h
    change none = some (sps,last) at h
    cases h
  | some p =>
    rcases p with ⟨sp,next⟩
    change ((match raw.1 with
      | none => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n false (s + 1)
          {cur with tr := raw.2}).andThen (fun rest => .ret (none,rest.2))
      | some (sp,next) => (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).andThen
          (fun rest => match rest.1 with | none => .ret (none,rest.2) | some (tail,end_) => .ret (some (sp :: tail,end_),rest.2))).res
        H v (base + slotFixedLen P s)).1 = some (sps,last) at h
    rw [hs,PProg.res_andThen H v _ _ (slotsFixedLen P (s + 1) n) _
      (B1StageShape.ownedSlotsFixedProg_ptLen L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next)] at h
    let rest := (ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res
      H v (base + slotFixedLen P s)
    change (PProg.res H v (match rest.1 with
      | none => PProg.ret (none,rest.2)
      | some (tail,end_) => PProg.ret (some (sp :: tail,end_),rest.2))
      (base + slotFixedLen P s + slotsFixedLen P (s + 1) n)).1 = some (sps,last) at h
    cases ht : rest.1 with
    | none => rw [ht] at h; change none = some (sps,last) at h; cases h
    | some p =>
      rcases p with ⟨tail,end_⟩
      rw [ht] at h
      change some (sp :: tail,end_) = some (sps,last) at h
      cases Option.some.inj h
      exact ⟨sp,next,tail,rfl,ht⟩

/-- Ordinary functional terms agree for arbitrary successful native slot
loops, including selected routes and independently sampled private data. -/
theorem owned_loop_mask_congr {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D₁ D₂ : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) :
    ∀ n act₁ act₂ s cur₁ cur₂ base sps₁ sps₂ last₁ last₂,
      maskCursorData cur₁ = maskCursorData cur₂ →
      ((ownedSlotsFixedProg L hL P elog sel D₁ prep₁ stage beta gamma alpha n act₁ s cur₁).res H v base).1 = some (sps₁,last₁) →
      ((ownedSlotsFixedProg L hL P elog sel D₂ prep₂ stage beta gamma alpha n act₂ s cur₂).res H v base).1 = some (sps₂,last₂) →
      maskCursorData last₁ = maskCursorData last₂
  | 0,act₁,act₂,s,cur₁,cur₂,base,sps₁,sps₂,last₁,last₂,hm,h₁,h₂ => by
    change (if act₁ then some ([],cur₁) else none) = some (sps₁,last₁) at h₁
    change (if act₂ then some ([],cur₂) else none) = some (sps₂,last₂) at h₂
    cases act₁ with
    | false => cases h₁
    | true =>
      cases act₂ with
      | false => cases h₂
      | true =>
        cases Option.some.inj h₁
        cases Option.some.inj h₂
        exact hm
  | n + 1,act₁,act₂,s,cur₁,cur₂,base,sps₁,sps₂,last₁,last₂,hm,h₁,h₂ => by
    obtain ⟨sp₁,next₁,tail₁,hs₁,ht₁⟩ := owned_loop_mask_cons hL P elog sel D₁ prep₁ stage beta gamma alpha
      n act₁ s cur₁ H v base sps₁ last₁ h₁
    obtain ⟨sp₂,next₂,tail₂,hs₂,ht₂⟩ := owned_loop_mask_cons hL P elog sel D₂ prep₂ stage beta gamma alpha
      n act₂ s cur₂ H v base sps₂ last₂ h₂
    have hn := owned_step_mask_congr hL P elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha
      s act₁ act₂ cur₁ cur₂ hm H v base sp₁ sp₂ next₁ next₂ hs₁ hs₂
    exact owned_loop_mask_congr hL P elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha H v
      n true true (s + 1) next₁ next₂ (base + slotFixedLen P s) tail₁ tail₂ last₁ last₂ hn ht₁ ht₂

open ZK60.ProtocolClassify (StgSame)
open NativeWiring (NativeConfig NativeSample ShieldInstance)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts
  (InPrefixOk InStageCuts OutPrefixOk OutStageCuts SlotsResult inputAMLen outputAMLen cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncSlotsProg jOutcSlotsProg jIncP0 rootAbsPairs rootAbsPairs_lab64)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (commitTableFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps (trAbsOpsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open private input_slots_res output_slots_res from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem start_mask_data (h : EndpointSlotHead) (p : LivePairs) (c : Census) :
    maskCursorData (slotStart h p c) = ([],([],[],[])) := rfl

/-- Read the original accepted input-prefix slot loop at its actual base. -/
theorem input_mask_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H v base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    let act := active && decide (before.cursor = .inC ∧ before.root = none ∧ before.transcript.key.isSome = true) &&
      !incAlphaBad (incCtx C.input.pub c.am.2.2.1)
    let bSl := base + 4 + inputAMLen
    let treeH := (commitTableFixedProg L hL cs (.inl .inH) (s.input.h c.am.2.2.1)).res H v bSl
    let tH := (trAbsOpsFixedProg L hL .stage c.am.2.2.2
      (rootAbsPairs labH treeH.getRoot C.input.lay.hRows C.input.lay.logN)
      (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen (.inl .inH))
    let start := slotStart ⟨c.am.1.getRoot,c.am.2.1.getRoot,treeH.getRoot,c.am.2.2.1,tH⟩ before.owner.pairs before.joint.census
    ((ownedSlotsFixedProg L hL (C.input.bp (incCtx C.input.pub c.am.2.2.1))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel
      ((algorithmsR lrV2 C ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij).inSlot s c.am.2.2.1)
      before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero 4 act 0 start).res
        H v (bSl + treePtLen (.inl .inH) + 3)).1 = some (sps,cur) := by
  intro act bSl treeH tH start
  have hr := input_slots_res hL (.inl .inH) C hStg H v bSl cs s before act
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2
  have hx := congrArg (fun r : SlotsResult => r.2.2.1) (hp.2.2.trans hr)
  exact hx.symm.trans hs

/-- The output twin uses its actual source-root flag and closing-stage base. -/
theorem output_mask_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (cs : JFullSaltedCoins rJ tJ rB tB) (s : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C s active before H v base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    let act := active && decide (before.cursor = .outC ∧ before.root = some before.owner.sourceSeal.root) && !outcAlphaBad c.am.2.2.1
    let bSl := base + outputAMLen
    let treeH := (commitTableFixedProg L hL cs (.inl .outH) (s.output.h c.am.2.2.1)).res H v bSl
    let tH := (trAbsOpsFixedProg L hL .stage c.am.2.2.2
      (rootAbsPairs labH treeH.getRoot C.output.bp.hRows C.output.bp.logCols)
      (rootAbsPairs_lab64 labH (by decide) _ _ _)).res H v (bSl + treePtLen (.inl .outH))
    let start := slotStart ⟨c.am.1.getRoot,c.am.2.1.getRoot,treeH.getRoot,c.am.2.2.1,tH⟩ before.owner.pairs before.joint.census
    ((ownedSlotsFixedProg L hL C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      ((algorithmsR lrV2 C ZK60.ProtocolClassify.shdP_U ZK60.ProtocolClassify.shdP_hbij).outSlot s)
      before.owner.sourceSeal.prepared .outC (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2
      8 act 0 start).res H v (bSl + treePtLen (.inl .outH) + 3)).1 = some (sps,cur) := by
  intro act bSl treeH tH start
  have hr := output_slots_res hL (.inl .outH) H v bSl cs C hStg s before act
    c.am.1.getRoot c.am.2.1.getRoot c.am.2.2.1 c.am.2.2.2
  have hx := congrArg (fun r : SlotsResult => r.2.2.1) (hp.2.trans hr)
  exact hx.symm.trans hs

/-- Input mask-functional terms are public at any two successful original
prefixes with the same public head draws. -/
theorem input_prefix_mask_terms {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample) (active : Bool)
    (before₁ before₂ : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c₁ c₂ : InStageCuts)
    (hp₁ : InPrefixOk hL cs₁ C s₁ active before₁ H v base c₁)
    (hp₂ : InPrefixOk hL cs₂ C s₂ active before₂ H v base c₂)
    (hh : c₁.am.2.2.1 = c₂.am.2.2.1) (sps₁ sps₂ : List SlotProof) (cur₁ cur₂ : SlotCursor)
    (hs₁ : c₁.slots.2.2.1 = some (sps₁,cur₁)) (hs₂ : c₂.slots.2.2.1 = some (sps₂,cur₂)) :
    maskCursorData cur₁ = maskCursorData cur₂ := by
  have hl₁ := input_mask_loop hL C hStg cs₁ s₁ active before₁ H v base c₁ hp₁ sps₁ cur₁ hs₁
  have hl₂ := input_mask_loop hL C hStg cs₂ s₂ active before₂ H v base c₂ hp₂ sps₂ cur₂ hs₂
  rw [← hh] at hl₂
  exact owned_loop_mask_congr hL (C.input.bp (incCtx C.input.pub c₁.am.2.2.1))
    (incElog C.input.pub C.input.geo.bLogN) jIncSel _ _ _ _ .inC Fp2.zero Fp2.zero Fp2.zero H v
    4 _ _ 0 _ _ _ sps₁ sps₂ cur₁ cur₂ (by rw [start_mask_data,start_mask_data]) hl₁ hl₂

/-- Output mask-functional terms follow the same original-loop relation. -/
theorem output_prefix_mask_terms {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (s₁ s₂ : NativeSample) (active : Bool)
    (before₁ before₂ : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c₁ c₂ : OutStageCuts)
    (hp₁ : OutPrefixOk hL cs₁ C s₁ active before₁ H v base c₁)
    (hp₂ : OutPrefixOk hL cs₂ C s₂ active before₂ H v base c₂)
    (hh : c₁.am.2.2.1 = c₂.am.2.2.1) (sps₁ sps₂ : List SlotProof) (cur₁ cur₂ : SlotCursor)
    (hs₁ : c₁.slots.2.2.1 = some (sps₁,cur₁)) (hs₂ : c₂.slots.2.2.1 = some (sps₂,cur₂)) :
    maskCursorData cur₁ = maskCursorData cur₂ := by
  have hl₁ := output_mask_loop hL C hStg cs₁ s₁ active before₁ H v base c₁ hp₁ sps₁ cur₁ hs₁
  have hl₂ := output_mask_loop hL C hStg cs₂ s₂ active before₂ H v base c₂ hp₂ sps₂ cur₂ hs₂
  rw [← hh] at hl₂
  exact owned_loop_mask_congr hL C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel _ _ _ _ .outC
    (OutcV.bga c₁.am.2.2.1).1 (OutcV.bga c₁.am.2.2.1).2.1 (OutcV.bga c₁.am.2.2.1).2.2 H v
    8 _ _ 0 _ _ _ sps₁ sps₂ cur₁ cur₂ (by rw [start_mask_data,start_mask_data]) hl₁ hl₂

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf mkStartState jInBase jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk)
open private input_config output_config from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts

/-- Every exact accepted pair in one verdict class has the same complete
value-free cursor metadata at both original endpoint cuts. -/
theorem ends_mask_cursor_data {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + ZK60.ProtocolClassify.abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂) :
    let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let hd₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
    let hd₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₁ := mkStartState s₁ hd₁.header hd₁.source
    let st₂ := mkStartState s₂ hd₂.header hd₂.source
    maskCursorData (cursorOf st₁ e₁.input.slots.2.1 e₁.input.slots.2.2.1 e₁.input.slots.2.2.2) =
      maskCursorData (cursorOf st₂ e₂.input.slots.2.1 e₂.input.slots.2.2.1 e₂.input.slots.2.2.2) ∧
    maskCursorData (cursorOf e₁.stages.block.1 e₁.output.slots.2.1 e₁.output.slots.2.2.1 e₁.output.slots.2.2.2) =
      maskCursorData (cursorOf e₂.stages.block.1 e₂.output.slots.2.1 e₂.output.slots.2.2.1 e₂.output.slots.2.2.2) := by
  intro s₁ s₂ hd₁ hd₂ st₁ st₂
  have hh := SolB1DPhaseValues.ends_heads_parts hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁ e₂ h₁ h₂
  have hC := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hi₂ := input_config hL hC cs₂ s₂ true st₂ H v jInBase e₂.input h₂.2.1
  have ho₂ := output_config hL hC cs₂ s₂ true e₂.stages.block.1 H v jOutBase e₂.output h₂.2.2.1
  obtain ⟨si₁,hsi₁⟩ := h₁.2.2.2.1
  obtain ⟨si₂,hsi₂⟩ := h₂.2.2.2.1
  obtain ⟨so₁,hso₁⟩ := h₁.2.2.2.2.2.2.1
  obtain ⟨so₂,hso₂⟩ := h₂.2.2.2.2.2.2.1
  exact ⟨input_prefix_mask_terms hL (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
      (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x₁)))
      cs₁ cs₂ s₁ s₂ true st₁ st₂ H v jInBase e₁.input e₂.input h₁.2.1 hi₂ hh.1 si₁ si₂ _ _ hsi₁ hsi₂,
    output_prefix_mask_terms hL (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
      (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
      cs₁ cs₂ s₁ s₂ true e₁.stages.block.1 e₂.stages.block.1 H v jOutBase e₁.output e₂.output h₁.2.2.1 ho₂ hh.2.1 so₁ so₂ _ _ hso₁ hso₂⟩

theorem cursor_mask_terms {a b : SlotCursor} (h : maskCursorData a = maskCursorData b) :
    (a.acc.fs ++ a.acc.hostFs).map Block.MaskFunctional.terms =
      (b.acc.fs ++ b.acc.hostFs).map Block.MaskFunctional.terms := by
  rw [List.map_append,List.map_append]
  exact congrArg (fun m => m.2.2.1 ++ m.2.2.2) h

open SolB1DMProof (nativeMaskView maskIndices openMask256 maskValue_native maskValue_reference)

/-- Both original mask proofs use the PUBLIC REFERENCE packet's functional
terms, with the evaluated input's original native coins and public paths.
All term agreement is derived from successful original slots internally. -/
theorem ends_native_masks_reference {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + ZK60.ProtocolClassify.abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂) :
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let hd₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₂ := mkStartState s₂ hd₂.header hd₂.source
    let ci₂ := cursorOf st₂ e₂.input.slots.2.1 e₂.input.slots.2.2.1 e₂.input.slots.2.2.2
    let co₂ := cursorOf e₂.stages.block.1 e₂.output.slots.2.1 e₂.output.slots.2.2.1 e₂.output.slots.2.2.2
    e₁.inOpen.maskProof = openMask256 4 (maskIndices v jInOpenBase 4)
      (levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA)))
      (nativeMaskView ⟨0,by decide⟩ (cs₁.1.2 ⟨0,by decide⟩) (ci₂.acc.fs ++ ci₂.acc.hostFs) v jInOpenBase) (cs₁.1.2 ⟨0,by decide⟩).2 ∧
    e₁.outOpen.maskProof = openMask256 8 (maskIndices v jOutOpenBase 8)
      (levelsOfV v 12 (jOutBase + treePtLen (.inl .outA)))
      (nativeMaskView ⟨27,by decide⟩ (cs₁.1.2 ⟨27,by decide⟩) (co₂.acc.fs ++ co₂.acc.hostFs) v jOutOpenBase) (cs₁.1.2 ⟨27,by decide⟩).2 := by
  intro s₂ hd₂ st₂ ci₂ co₂
  have hc := ends_mask_cursor_data hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁ e₂ h₁ h₂
  have hm := SolB1DMProof.ends_native_masks hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁ h₁
  refine ⟨hm.1.trans ?_,hm.2.trans ?_⟩
  · exact (maskValue_native ⟨0,by decide⟩ (cs₁.1.2 ⟨0,by decide⟩) _ v jInOpenBase _).symm.trans
      (maskValue_reference ⟨0,by decide⟩ (cs₁.1.2 ⟨0,by decide⟩) _ (ci₂.acc.fs ++ ci₂.acc.hostFs)
        (cursor_mask_terms hc.1) v jInOpenBase _)
  · exact (maskValue_native ⟨27,by decide⟩ (cs₁.1.2 ⟨27,by decide⟩) _ v jOutOpenBase _).symm.trans
      (maskValue_reference ⟨27,by decide⟩ (cs₁.1.2 ⟨27,by decide⟩) _ (co₂.acc.fs ++ co₂.acc.hostFs)
        (cursor_mask_terms hc.2) v jOutOpenBase _)

/-- Component fixtures distinguish private values from ordinary terms. -/
def maskTermNVAcc (value : Fp2) : Acc := {fs := [⟨[(0,[])],value⟩]}
def maskTermNVBad : Acc := {fs := [⟨[(1,[])],Fp2.zero⟩]}

def maskTermNVResult (value : Fp2) : Acc :=
  slotAcc SolB1DTokenClaim.tokenClaimParamsNV 0 (maskTermNVAcc value)
    SolB1DTokenClaim.tokenClaimDefNV Fp2.one value value [] []

theorem mask_term_nv_values (x y : Fp2) :
    maskAccData (maskTermNVResult x) = maskAccData (maskTermNVResult y) :=
  slotAcc_mask_congr SolB1DTokenClaim.tokenClaimParamsNV 0 (maskTermNVAcc x) (maskTermNVAcc y)
    SolB1DTokenClaim.tokenClaimDefNV SolB1DTokenClaim.tokenClaimDefNV Fp2.one x y x y [] [] [] rfl rfl

theorem mask_term_nv_private : (maskTermNVAcc Fp2.zero).fs ≠ (maskTermNVAcc Fp2.one).fs := by
  intro h
  have hv := congrArg (List.map Block.MaskFunctional.value) h
  change [Fp2.zero] = [Fp2.one] at hv
  exact (show Fp2.zero ≠ Fp2.one from by decide +kernel) (List.cons.inj hv).1

theorem mask_term_nv_bad : maskTermNVBad.fs.length = (maskTermNVAcc Fp2.zero).fs.length ∧
    maskAccData maskTermNVBad ≠ maskAccData (maskTermNVAcc Fp2.zero) := by
  exact ⟨rfl,by decide +kernel⟩

/-- The original checked claim tail preserves ordinary mask metadata;
a same-count perturbation of terms is rejected by the metadata relation.
This component fixture is not deployed global acceptance. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jStTail SolB1DTokenClaim.tokenClaimParamsNV none 0
    (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
    (.ok (SolB1DTokenClaim.tokenClaimProofNV,SolB1DTokenClaim.tokenClaimRecordNV,{},SolB1DFixedDraws.fixtureTr)) =
      .ok SolB1DTokenClaim.tokenClaimRunNV
  honestAccepts _ :=
    maskAccData SolB1DTokenClaim.tokenClaimRunNV.2.2.1 = maskAccData {} ∧
    maskAccData (maskTermNVResult Fp2.zero) = maskAccData (maskTermNVResult Fp2.one) ∧
    (maskTermNVAcc Fp2.zero).fs ≠ (maskTermNVAcc Fp2.one).fs ∧
    maskTermNVBad.fs.length = (maskTermNVAcc Fp2.zero).fs.length ∧
    maskAccData maskTermNVBad ≠ maskAccData (maskTermNVAcc Fp2.zero)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),SolB1DTokenClaim.token_claim_tail_nv,
    (tail_mask_data SolB1DTokenClaim.tokenClaimParamsNV none 0 (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
      SolB1DTokenClaim.tokenClaimProofNV SolB1DTokenClaim.tokenClaimRecordNV {} SolB1DFixedDraws.fixtureTr
      SolB1DTokenClaim.tokenClaimRunNV SolB1DTokenClaim.token_claim_tail_nv).2,
    mask_term_nv_values Fp2.zero Fp2.one,mask_term_nv_private,mask_term_nv_bad⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms
