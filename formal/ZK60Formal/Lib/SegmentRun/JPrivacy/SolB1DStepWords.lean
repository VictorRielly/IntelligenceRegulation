/-
Original owned-slot proof identity and the source used by its selected writer.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSlotScalar

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DStepWords

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Sound ZK60.ZKHonest ZK60.HonestShield ZK60.HonestClassify ZK60.HonestOpen ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- The unchanged routed tail preserves both the proof and the slot record. -/
theorem tail_original_proof (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (acc : Acc)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (tr : Tr) (r : OwnedSlot.SlotRun)
    (h : jStTail P sel s hist acc (.ok (sp,rc,ac,tr)) = .ok r) : r.1 = sp ∧ r.2.1 = rc := by
  unfold jStTail at h
  dsimp only at h
  cases hd : P.define s hist rc.draws with
  | error e => rw [hd] at h; cases h
  | ok df =>
    rw [hd] at h
    dsimp only at h
    cases hc : Blk.jSlotClaims P sel rc.rho rc.es rc.terms df.tabs 0 acc.claims [] with
    | error e => rw [hc] at h; cases h
    | ok cn =>
      rcases cn with ⟨cl,new⟩
      rw [hc] at h
      cases h
      exact ⟨rfl,rfl⟩

/-- The ORIGINAL post-processing emits the raw proof unchanged, appends
its raw record and preserves agreement with the prepared pair source. -/
theorem post_original_proof (P : BlockParams) (sel : Option Lane) (stage : Stage) (prepared : PreparedPairSource)
    (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha raw = some out) :
    ∃ rc ac, raw.1 = some (out.1,rc,ac) ∧ out.2.recs = cur.recs ++ [rc] ∧
      (cur.pairs.agrees prepared → out.2.pairs.agrees prepared) := by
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
        have hp := tail_original_proof P sel s (histOf beta gamma alpha cur.recs) cur.acc sp rc ac raw.2 r ht
        cases hs : sel with
        | none =>
          rw [hs] at h
          dsimp only at h
          rw [← Option.some.inj h]
          refine ⟨rc,ac,?_,?_,?_⟩
          · change some (sp,rc,ac) = some (r.1,rc,ac)
            rw [hp.1]
          · change cur.recs ++ [r.2.1] = cur.recs ++ [rc]
            rw [hp.2]
          · exact fun ha => ha
        | some lane =>
          rw [hs] at h
          dsimp only at h
          cases htake : cur.pairs.take stage lane with
          | none => rw [htake] at h; cases h
          | some pn =>
            rcases pn with ⟨pair,next⟩
            rw [htake] at h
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
                rw [← Option.some.inj h]
                refine ⟨rc,ac,?_,?_,?_⟩
                · change some (sp,rc,ac) = some (r.1,rc,ac)
                  rw [hp.1]
                · change cur.recs ++ [r.2.1] = cur.recs ++ [rc]
                  rw [hp.2]
                · exact fun ha => (LivePairs.take_from_source prepared cur.pairs next stage lane pair ha htake).2.2.1

/-- The pair and plane actually read by the original fixed slot step. -/
def originalStepInfo (sel : Option Lane) (prepared : PreparedPairSource) (stage : Stage) (cur : SlotCursor) :
    Option (Lane × Fp2 × List Fp) :=
  match sel with
  | none => none
  | some lane => (cur.pairs.take stage lane).map fun pn =>
      (lane,pn.1,OwnedSlot.sourcePlane prepared cur.pairs.next)

/-- The actual selected wrapper, or the unselected zero-pair data. -/
def originalStepData (P : BlockParams) (D : Fp2 → SlotData P)
    (info : Option (Lane × Fp2 × List Fp)) : SlotData P :=
  match info with
  | none => D Fp2.zero
  | some (lane,pair,plane) => OwnedSlot.ownSlotData P D lane plane pair

/-- Success of an ORIGINAL owned step supplies success of its actual raw
fixed-slot writer with EXACTLY the same emitted SlotProof. -/
theorem owned_step_original_raw {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ)
    (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H u base).1 = some out) :
    let Ps := atLog P (elog s)
    let info := originalStepInfo (sel s) prepared stage cur
    active = true ∧
      (active && match sel s with | none => true | some _ => info.isSome) = true ∧
      ∃ rc ac,
        ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps (originalStepData Ps (D s) info)
          s true (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 = some (out.1,rc,ac) ∧
        out.2.recs = cur.recs ++ [rc] ∧ (cur.pairs.agrees prepared → out.2.pairs.agrees prepared) := by
  intro Ps info
  let act := active && match sel s with | none => true | some _ => info.isSome
  let data := originalStepData Ps (D s) info
  let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps data s act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base
  have hp : (if act then ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw else none) = some out := by
    unfold ownedSlotStepProg at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen Ps s) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    exact h
  have hact : act = true := by
    cases ha : act with
    | false => rw [ha] at hp; cases hp
    | true => rfl
  have hactive : active = true := by
    cases ha : active with
    | false =>
      have hh : act = false := by simp only [act,ha,Bool.false_and]
      rw [hh] at hact
      cases hact
    | true => rfl
  have hpost : ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw = some out := by
    rw [hact] at hp
    exact hp
  obtain ⟨rc,ac,hr,hrecs,hagree⟩ := post_original_proof Ps (sel s) stage prepared s cur beta gamma alpha raw out hpost
  refine ⟨hactive,hact,rc,ac,?_,hrecs,hagree⟩
  change ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps data s act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 = _ at hr
  rw [hact] at hr
  exact hr

/-- Fixed-slot programs read their data only at their own slot index. -/
theorem fixed_slot_data_fields {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : BlockParams) (D E : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (tr : Tr)
    (hscalar : D.scalar s = E.scalar s) (hstrat : D.strat s = E.strat s) (hterms : D.terms s = E.terms s) :
    slotProveFixedProg L hL key P D s active hist acc tr = slotProveFixedProg L hL key P E s active hist acc tr := by
  unfold slotProveFixedProg
  rw [hscalar,hstrat,hterms]

open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (srcL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (pairAt)

/-- All three current native fields after the ORIGINAL selected wrapper.
The pair and plane are derived from the actual successful take. -/
theorem original_native_step_fields (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K)
    (sel : ℕ → Option Lane) (M : MTable) (stage : Stage) (s : ℕ) (cur : SlotCursor) (active : Bool)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (traj : Fin planes → shieldS0.Pos → ℤ) (w : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (hagree : cur.pairs.agrees (srcL1 traj w))
    (hactive : (active && match sel s with
      | none => true | some _ => (originalStepInfo (sel s) (srcL1 traj w) stage cur).isSome) = true) :
    let prep := srcL1 traj w
    let D := fun pair => ConcreteSlots.slotData shdP_U shdP_hbij P assign sel
      (ConcreteSlots.scheduledPlane prep stage) M pair
    let actual := originalStepData P D (originalStepInfo (sel s) prep stage cur)
    let native := D (pairAt w stage (sel s))
    actual.scalar s = native.scalar s ∧ actual.strat s = native.strat s ∧ actual.terms s = native.terms s := by
  intro prep D actual native
  change (originalStepData P D (originalStepInfo (sel s) prep stage cur)).scalar s =
      (D (pairAt w stage (sel s))).scalar s ∧
    (originalStepData P D (originalStepInfo (sel s) prep stage cur)).strat s =
      (D (pairAt w stage (sel s))).strat s ∧
    (originalStepData P D (originalStepInfo (sel s) prep stage cur)).terms s =
      (D (pairAt w stage (sel s))).terms s
  cases hs : sel s with
  | none =>
    simp only [originalStepInfo,originalStepData,pairAt]
    trivial
  | some lane =>
    cases ht : cur.pairs.take stage lane with
    | none =>
      rw [hs] at hactive
      simp only [originalStepInfo,ht,Option.map_none,Option.isSome_none,Bool.and_false] at hactive
      cases hactive
    | some pn =>
      rcases pn with ⟨pair,next⟩
      have hpair := ZkSD2Pln.take_pairAt traj w cur.pairs next stage lane pair hagree ht
      have hplane := ConcreteSlots.scheduledPlane_agrees prep stage lane cur.pairs next pair hagree ht
      simp only [originalStepInfo,ht,Option.map_some,originalStepData]
      rw [← hplane]
      change (OwnedSlot.ownSlotData P D lane (ConcreteSlots.scheduledPlane prep stage lane) pair).scalar s = _ ∧ _
      have hn : D pair = D (pairAt w stage (some lane)) := congrArg D hpair
      refine ⟨?_,?_,?_⟩
      · change (D pair).scalar s = _
        rw [hn]
      · change (D pair).strat s = _
        rw [hn]
      · have he : (OwnedSlot.ownSlotData P D lane (ConcreteSlots.scheduledPlane prep stage lane) pair).terms s =
            (D pair).terms s := by
          funext hist acc df ch full
          exact SolB1DSlotTerms.owned_native_terms_callback P assign sel (ConcreteSlots.scheduledPlane prep stage)
            M lane pair s hs hist acc df ch full
        exact he.trans (congrArg (fun d : SlotData P => d.terms s) hn)

/-- ORIGINAL owned-step success, normalized to CURRENT native fields at
the actual coin pair and scheduled source plane. No pair/plane equality premise. -/
theorem owned_step_native_raw {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (assign : Hist → Cm → Block.ZClaim → shdP_K) (sel : ℕ → Option Lane) (M : MTable)
    (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ) (active : Bool) (cur : SlotCursor)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (traj : Fin planes → shieldS0.Pos → ℤ) (w : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (hagree : cur.pairs.agrees (srcL1 traj w))
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel (fun s pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
        (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M pair)
      (srcL1 traj w) stage beta gamma alpha s active cur).res H u base).1 = some out) :
    ∃ rc ac,
      ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog s))
        (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
          (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M (pairAt w stage (sel s)))
        s true (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 = some (out.1,rc,ac) ∧
      out.2.recs = cur.recs ++ [rc] ∧ out.2.pairs.agrees (srcL1 traj w) := by
  obtain ⟨_,hact,rc,ac,hr,hrec,hnext⟩ := owned_step_original_raw hL P elog sel (fun s pair =>
    ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
      (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M pair)
    (srcL1 traj w) stage beta gamma alpha s active cur H u base out h
  have hf := original_native_step_fields (atLog P (elog s)) assign sel M stage s cur active traj w hagree hact
  have he := fixed_slot_data_fields hL B1SliceCore.JTrTag.stage.key (atLog P (elog s)) _ _ s true
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr hf.1 hf.2.1 hf.2.2
  rw [he] at hr
  exact ⟨rc,ac,hr,hrec,hnext hagree⟩


open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms (maskAccData)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode (maskPrefixData codeCs codeRhos codeDfs owned_step_code slotsLen_succ_last)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (loopDr loopHist)

/-- Every original reached cursor has its exact public prefix AND agrees
with the SAME prepared source. The emitted list position is retained. -/
theorem step_source_prefix_visit {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : ZK60.J.Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ∀ n s active cur sps last j, j < n →
      cur.recs.map SlotRec.draws = loopDr P u base 0 s →
      maskAccData cur.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
        (codeDfs P elog u beta gamma alpha base) s →
      cur.pairs.agrees prepared →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H u
        (base + slotsFixedLen P 0 s)).1 = some (sps,last) →
      ∃ (before after : SlotCursor) (sp : SlotProof) (act : Bool),
        ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha (s + j) act before).res H u
          (base + slotsFixedLen P 0 (s + j))).1 = some (sp,after) ∧
        before.recs.map SlotRec.draws = loopDr P u base 0 (s + j) ∧
        before.acc.cs = (SolB1DSlotScalar.scalarPrefixAcc P u base (s + j)).cs ∧
        before.pairs.agrees prepared ∧ sps[j]? = some sp
  | 0,_,_,_,_,_,_,hj,_,_,_,_ => by omega
  | n + 1,s,active,cur,sps,last,j,hj,hd,hm,hagree,h => by
    obtain ⟨sp,next,tail,hs,ht,hlist⟩ := SolB1DSlotScalar.scalar_loop_cons hL P elog sel D prepared stage beta gamma alpha
      n active s cur H u (base + slotsFixedLen P 0 s) sps last h
    cases j with
    | zero =>
      refine ⟨cur,next,sp,active,?_,?_,?_,hagree,?_⟩
      · simpa only [Nat.add_zero] using hs
      · simpa only [Nat.add_zero] using hd
      · exact congrArg Prod.fst hm
      · rw [hlist]; rfl
    | succ j =>
      obtain ⟨_,_,_,_,_,_,hnext⟩ := owned_step_original_raw hL P elog sel D prepared stage beta gamma alpha
        s active cur H u (base + slotsFixedLen P 0 s) (sp,next) hs
      have hn := owned_step_code hL P elog sel D prepared stage beta gamma alpha H u base s active cur (sp,next) hd hm hs
      have hpos : base + slotsFixedLen P 0 (s + 1) = base + slotsFixedLen P 0 s + slotFixedLen P s := by
        rw [slotsLen_succ_last]
        simp only [Nat.zero_add,Nat.add_assoc]
      have ht' : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res H u
          (base + slotsFixedLen P 0 (s + 1))).1 = some (tail,last) := by rw [hpos]; exact ht
      obtain ⟨before,after,sp',act,hstep,hdraw,hcs,hsrc,hitem⟩ := step_source_prefix_visit hL P elog sel D prepared stage
        beta gamma alpha H u base n (s + 1) true next tail last j (by omega) hn.1 hn.2 (hnext hagree) ht'
      refine ⟨before,after,sp',act,?_,?_,?_,hsrc,?_⟩
      · simpa only [Nat.add_succ,Nat.succ_add] using hstep
      · simpa only [Nat.add_succ,Nat.succ_add] using hdraw
      · simpa only [Nat.add_succ,Nat.succ_add] using hcs
      · rw [hlist]
        exact hitem


/-- An original loop starting at slotStart supplies each exact emitted
proof's successful native fixed writer, selected pair, source plane,
public draw history and preceding challenge prefix together. -/
theorem native_loop_raw_proofs {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (assign : Hist → Cm → Block.ZClaim → shdP_K) (sel : ℕ → Option Lane) (M : MTable)
    (stage : Stage) (beta gamma alpha : Fp2)
    {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
    (traj : Fin planes → shieldS0.Pos → ℤ) (w : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (head : EndpointSlotHead) (pairs : LivePairs) (census : Census) (hp : pairs.agrees (srcL1 traj w))
    (H : QB L → Dig) (u : ℕ → Dig) (base n : ℕ) (active : Bool) (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel (fun s pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
        (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M pair)
      (srcL1 traj w) stage beta gamma alpha n active 0 (OwnedSchedule.slotStart head pairs census)).res H u base).1 =
        some (sps,last)) (j : ℕ) (hj : j < n) :
    ∃ (before after : SlotCursor) (sp : SlotProof) (act : Bool) (rc : SlotRec) (ac : Acc),
      sps[j]? = some sp ∧ before.recs.map SlotRec.draws = loopDr P u base 0 j ∧
      before.acc.cs = (SolB1DSlotScalar.scalarPrefixAcc P u base j).cs ∧ before.pairs.agrees (srcL1 traj w) ∧
      ((ownedSlotStepProg L hL P elog sel (fun s pair =>
        ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
          (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M pair)
        (srcL1 traj w) stage beta gamma alpha j act before).res H u (base + slotsFixedLen P 0 j)).1 = some (sp,after) ∧
      ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog j))
        (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) assign sel
          (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M (pairAt w stage (sel j)))
        j true (loopHist P u beta gamma alpha [] base 0 j) before.acc before.tr).res H u
          (base + slotsFixedLen P 0 j)).1 = some (sp,rc,ac) := by
  obtain ⟨before,after,sp,act,hstep,hdraw,hcs,hsrc,hitem⟩ := step_source_prefix_visit hL P elog sel (fun s pair =>
    ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog s)) assign sel
      (ConcreteSlots.scheduledPlane (srcL1 traj w) stage) M pair)
    (srcL1 traj w) stage beta gamma alpha H u base n 0 active (OwnedSchedule.slotStart head pairs census)
    sps last j hj rfl rfl hp h
  simp only [Nat.zero_add] at hstep hdraw hcs
  obtain ⟨rc,ac,hr,_,_⟩ := owned_step_native_raw hL P elog assign sel M stage beta gamma alpha j act before
    traj w hsrc H u (base + slotsFixedLen P 0 j) (sp,after) hstep
  have hh : histOf beta gamma alpha before.recs = loopHist P u beta gamma alpha [] base 0 j := by
    change Hist.mk _ _ _ (before.recs.map SlotRec.draws) = _
    rw [hdraw]
    rfl
  rw [hh] at hr
  exact ⟨before,after,sp,act,rc,ac,hitem,hdraw,hcs,hsrc,hstep,hr⟩

section NativeAlgorithms
open NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open private readTable readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-- The native input reader, retaining the native boundary convention. -/
noncomputable def nativeInputReader (C : NativeConfig) (sample : NativeSample) (ch : List Fp2) :
    Hist → Cm → Block.ZClaim → shdP_K := fun _ cm z => match cm with
  | .a => readTable shdP_U C.input.pub.lt sample.input.a z
  | .h => readTable shdP_U C.input.pub.lt (sample.input.h ch) z
  | .inp => readTable shdP_U C.input.pub.epLogN sample.token z
  | .out => 0

/-- The native output reader at the reached cursor's gamma and alpha. -/
noncomputable def nativeOutputReader (C : NativeConfig) (sample : NativeSample) :
    Hist → Cm → Block.ZClaim → shdP_K := fun hist cm z => match cm with
  | .a => readTable shdP_U C.output.pub.lt sample.output.a z
  | .h => readTable shdP_U C.output.pub.lt (sample.output.h [hist.gamma,hist.alpha]) z
  | _ => 0

/-- The current rule's input family has this single-sided native normal form. -/
theorem native_input_slot_nf (C : NativeConfig) (sample : NativeSample) (ch : List Fp2) (s : ℕ) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sample ch s =
      fun pair => ConcreteSlots.slotData shdP_U shdP_hbij
        (atLog (C.input.bp (incCtx C.input.pub ch)) (incElog C.input.pub C.input.geo.bLogN s))
        (nativeInputReader C sample ch) jIncSel (ConcreteSlots.scheduledPlane sample.prepared .inC) sample.input.m pair := rfl

/-- The current rule's output family has this single-sided native normal form. -/
theorem native_output_slot_nf (C : NativeConfig) (sample : NativeSample) (s : ℕ) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sample s =
      fun pair => ConcreteSlots.slotData shdP_U shdP_hbij (atLog C.output.bp C.output.bp.endpointLogN)
        (nativeOutputReader C sample) jOutcSel (ConcreteSlots.scheduledPlane sample.prepared .outC) sample.output.m pair := rfl

/-- The current rule's block family has this single-sided native normal form. -/
theorem native_block_slot_nf (C : NativeConfig) (sample : NativeSample) (k : Fin blocks) (s : ℕ) :
    (algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot sample k s =
      fun pair => ConcreteSlots.slotData shdP_U shdP_hbij (atLog (C.middle k) (C.middle k).endpointLogN)
        (readBlock shdP_U (sample.middle k)) (Blk.selected k.val)
        (ConcreteSlots.scheduledPlane sample.prepared (.block k.val)) (sample.middle k).mask pair := rfl

/-- The native output reader's gamma/alpha are the original loop constants;
the list of earlier records cannot change them. -/
theorem native_output_history_nf (C : NativeConfig) (sample : NativeSample) (beta gamma alpha : Fp2)
    (recs : List SlotRec) :
    nativeOutputReader C sample (histOf beta gamma alpha recs) =
      nativeOutputReader C sample (histOf beta gamma alpha []) := rfl

end NativeAlgorithms

section ActualSample
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.B6b (ChainAt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic dInstStatic verdictOf hvOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDBDat (admOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg incTraj)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (algorithmsR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0}
  (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (cfg : JDeployedConfigS Hdr PB Theta R) (dBase : ShieldSample.Draws)
  {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
  {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
  (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
  (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
  (vd : ℕ) (y : AdmissibleFor R vd) (cs : JFullSaltedCoins rJ tJ rB tB)

/-- Every actual sample mask is its ORIGINAL native Level-2 table, including salts. -/
theorem actual_sample_mask_values :
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    sample.input.m = SolB1DMProof.nativeMTable ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩) ∧
    sample.output.m = SolB1DMProof.nativeMTable ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩) ∧
    ∀ k : Fin blocks, (sample.middle k).mask = SolB1DMProof.nativeMTable (ZkSD2BlkG.blkSeg k) (cs.1.2 (ZkSD2BlkG.blkSeg k)) := by
  intro sample
  let P := dInstStatic cfg (verdictOf (admOf y))
  have he := SolB1DMProof.sample_mask_tables P (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.val (cfg.hStmt₀.symm ▸ hvOf (admOf y)) dBase cs
  refine ⟨he.1,he.2,?_⟩
  intro k
  exact SolB1DMidCode.sample_middle_native P (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) y.val (cfg.hStmt₀.symm ▸ hvOf (admOf y)) dBase cs k

/-- At the DEPLOYED sample, the ORIGINAL .inC owned step's emitted
proof is the same native raw proof at the TRANSPORTED Level-1 pair.
The prepared-source identity is proved internally. -/
theorem actual_input_raw {L : ℕ} (hL : 2 ^ 20 ≤ L) (ch : List Fp2)
    (beta gamma alpha : Fp2) (j : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor) :
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := C.input.bp (incCtx C.input.pub ch)
    let elog := incElog C.input.pub C.input.geo.bLogN
    let sel := jIncSel
    cur.pairs.agrees sample.prepared →
      ((ownedSlotStepProg L hL P elog sel ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sample ch) sample.prepared .inC
        beta gamma alpha j active cur).res H u base).1 = some out →
    ∃ rc ac,
      ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog j))
        (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (nativeInputReader C sample ch) sel
          (ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hW hIn vd y) w) .inC) (SolB1DMProof.nativeMTable ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩))
          (pairAt w .inC (sel j))) j true (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 =
        some (out.1,rc,ac) ∧ out.2.recs = cur.recs ++ [rc] ∧
        out.2.pairs.agrees (srcL1 (incTraj hR hW hIn vd y) w) := by
  intro C sample w P elog sel hagree h
  have hprep : sample.prepared = srcL1 (incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).inSlot sample ch) = fun j pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (nativeInputReader C sample ch) sel
        (ConcreteSlots.scheduledPlane sample.prepared .inC) sample.input.m pair := by
    funext j
    exact native_input_slot_nf C sample ch j
  rw [hfamily,hprep] at h
  rw [hprep] at hagree
  have hr := owned_step_native_raw hL P elog (nativeInputReader C sample ch) sel sample.input.m .inC beta gamma alpha j active cur
    (incTraj hR hW hIn vd y) w hagree H u base out h
  have hm := (actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).1
  rw [hm] at hr
  exact hr

/-- At the DEPLOYED sample, the ORIGINAL .outC owned step's emitted
proof is the same native raw proof at the TRANSPORTED Level-1 pair.
The prepared-source identity is proved internally. -/
theorem actual_output_raw {L : ℕ} (hL : 2 ^ 20 ≤ L) 
    (beta gamma alpha : Fp2) (j : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor) :
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := C.output.bp
    let elog := fun _ : ℕ => C.output.bp.endpointLogN
    let sel := jOutcSel
    cur.pairs.agrees sample.prepared →
      ((ownedSlotStepProg L hL P elog sel ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sample) sample.prepared .outC
        beta gamma alpha j active cur).res H u base).1 = some out →
    ∃ rc ac,
      ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog j))
        (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (nativeOutputReader C sample) sel
          (ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hW hIn vd y) w) .outC) (SolB1DMProof.nativeMTable ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩))
          (pairAt w .outC (sel j))) j true (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 =
        some (out.1,rc,ac) ∧ out.2.recs = cur.recs ++ [rc] ∧
        out.2.pairs.agrees (srcL1 (incTraj hR hW hIn vd y) w) := by
  intro C sample w P elog sel hagree h
  have hprep : sample.prepared = srcL1 (incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).outSlot sample) = fun j pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (nativeOutputReader C sample) sel
        (ConcreteSlots.scheduledPlane sample.prepared .outC) sample.output.m pair := by
    funext j
    exact native_output_slot_nf C sample j
  rw [hfamily,hprep] at h
  rw [hprep] at hagree
  have hr := owned_step_native_raw hL P elog (nativeOutputReader C sample) sel sample.output.m .outC beta gamma alpha j active cur
    (incTraj hR hW hIn vd y) w hagree H u base out h
  have hm := (actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).2.1
  rw [hm] at hr
  exact hr

/-- At the DEPLOYED sample, the ORIGINAL (.block k.val) owned step's emitted
proof is the same native raw proof at the TRANSPORTED Level-1 pair.
The prepared-source identity is proved internally. -/
theorem actual_block_raw {L : ℕ} (hL : 2 ^ 20 ≤ L) (k : Fin blocks)
    (beta gamma alpha : Fp2) (j : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor) :
    let C := incCfg cfg vd
    let sample := dSampleStatic R hR hW hIn hOut cfg dBase (admOf y) cs
    let w := jL1CoinsEquiv hJ hB cs.1.1
    let P := C.middle k
    let elog := fun _ : ℕ => (C.middle k).endpointLogN
    let sel := Blk.selected k.val
    cur.pairs.agrees sample.prepared →
      ((ownedSlotStepProg L hL P elog sel ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot sample k) sample.prepared (.block k.val)
        beta gamma alpha j active cur).res H u base).1 = some out →
    ∃ rc ac,
      ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog j))
        (ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (readBlock shdP_U (sample.middle k)) sel
          (ConcreteSlots.scheduledPlane (srcL1 (incTraj hR hW hIn vd y) w) (.block k.val)) (SolB1DMProof.nativeMTable (ZkSD2BlkG.blkSeg k) (cs.1.2 (ZkSD2BlkG.blkSeg k)))
          (pairAt w (.block k.val) (sel j))) j true (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base).1 =
        some (out.1,rc,ac) ∧ out.2.recs = cur.recs ++ [rc] ∧
        out.2.pairs.agrees (srcL1 (incTraj hR hW hIn vd y) w) := by
  intro C sample w P elog sel hagree h
  have hprep : sample.prepared = srcL1 (incTraj hR hW hIn vd y) w :=
    ZkSD2Pln.dss_prepared_L1 R hR hW hIn hOut cfg dBase hJ hB vd y cs
  have hfamily : ((algorithmsR lrV2 C shdP_U shdP_hbij).blockSlot sample k) = fun j pair =>
      ConcreteSlots.slotData shdP_U shdP_hbij (atLog P (elog j)) (readBlock shdP_U (sample.middle k)) sel
        (ConcreteSlots.scheduledPlane sample.prepared (.block k.val)) (sample.middle k).mask pair := by
    funext j
    exact native_block_slot_nf C sample k j
  rw [hfamily,hprep] at h
  rw [hprep] at hagree
  have hr := owned_step_native_raw hL P elog (readBlock shdP_U (sample.middle k)) sel (sample.middle k).mask (.block k.val) beta gamma alpha j active cur
    (incTraj hR hW hIn vd y) w hagree H u base out h
  have hm := (actual_sample_mask_values hR hW hIn hOut cfg dBase vd y cs).2.2 k
  rw [hm] at hr
  exact hr

end ActualSample

/-- A concrete original selected dispatch uses a nonzero pair from its source. -/
def stepFixtureCur : SlotCursor :=
  { recs := [], acc := {}, emitted := [], tr := ⟨zeroDig,0,none⟩,
    pairs := ZkSD2Pln.nvSrc.start, census := [] }

/-- Erase only the plane from this component control; the actual selected
pair remains the original source's first nonzero pair. -/
def stepFixturePair : Option Fp2 :=
  (originalStepInfo (some .output) ZkSD2Pln.nvSrc .inC stepFixtureCur).map (fun p => p.2.1)

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := stepFixtureCur.pairs.next = n ∧ stepFixturePair = some Fp2.one

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ),rfl,rfl,?_⟩
  change ((ZkSD2Pln.nvSrc.start.take .inC .output).map Prod.fst) = some Fp2.one
  decide +kernel

/-- A cursor which already consumed that site cannot select its pair again. -/
theorem nonVacuity_discriminates :
    ((ZkSD2Pln.nvSrc.start.take .inC .output).bind (fun r => r.2.take .inC .output)) = none :=
  ZkSD2Pln.nonVacuity_discriminates

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DStepWords
