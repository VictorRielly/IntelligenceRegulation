/-
Original census records read back from the emitted slot proof words and public slot readers.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerWeights
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDSelAt

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensus

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestClassify (SlotData)
open ZK60.J
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (SlotRun SelectedCheck checkSelected selectedPrivate)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStTail jStRouteX)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDSelMap (tabOf loopSel)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private ite_some from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DSelected
open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- Original selected check identifies the EXACT word in the actual emitted slot proof. -/
theorem census_check_word (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) (c : SelectedCheck)
    (h : checkSelected P plane pair lane s hist r = .ok c) :
    r.1.terms[c.word]? = some (c.terminal.value pair) := by
  unfold checkSelected at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨df,_,⟨idx,p⟩,_,term,_,h⟩ := h
  by_cases hw : r.1.terms[idx]? ≠ some (term.value pair) ∨ term.challenges ≠ r.2.1.es
  · rw [ite_eq_left hw] at h
    cases h
  · rw [ite_eq_right hw,ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨rec,_,h⟩ := h
    by_cases he : r.2.2.2.1 = [(lane,rec)]
    · rw [ite_eq_left he] at h
      cases h
      exact Classical.not_not.mp (fun hn => hw (Or.inl hn))
    · rw [ite_eq_right he] at h
      cases h

/-- The record is read back from the ORIGINAL emitted word; no private plane or pair is needed by this getter. -/
theorem census_check_record (P : BlockParams) (plane : List Fp) (pair : Fp2) (lane : Lane)
    (s : ℕ) (hist : Hist) (r : SlotRun) (c : SelectedCheck)
    (h : checkSelected P plane pair lane s hist r = .ok c) :
    c.record = ZkSDJCen.selTc (c.table,r.2.1.rho,r.2.1.es) (r.1.terms.getD c.word Fp2.zero) := by
  have hw := census_check_word P plane pair lane s hist r c h
  have hr := (JointRecTrueJ.checkSelected_record P plane pair lane s hist r c h).2.1
  unfold ZkSDJCen.selTc ZkSDJCen.selRec
  dsimp only
  rw [List.getD_eq_getElem?_getD,hw,Option.getD_some,hr,Option.getD_some]

/-- One accepted original census push appends at its own current length, exactly once. -/
theorem census_push_index {cs cs' : Census} {stage : Stage} {lane : Lane} {tc : TermClaim}
    (h : pushAll cs stage [(lane,tc)] = some cs') :
    stage.site lane = some cs.length ∧ cs' = cs ++ [(cs.length,tc)] := by
  rw [SolB1DSelected.pushAll_singleton] at h
  have hp : pushOne cs (stage,lane,tc) = some cs' := h
  obtain ⟨site,hs,hg,hc⟩ := pushOne_eq_some.mp hp
  have hi : site = cs.length := hg.1.2.1
  subst site
  exact ⟨hs,hc⟩

private theorem census_post_proof (P : BlockParams) (sel : Option Lane) (stage : Stage)
    (prepared : PreparedPairSource) (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (r : SlotRun)
    (hr : raw.1 = some (sp,rc,ac))
    (ht : jStTail P sel s (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp,rc,ac,raw.2)) = .ok r)
    (h : ownedSlotPost P sel stage prepared s cur beta gamma alpha raw = some out) : out.1 = r.1 := by
  unfold ownedSlotPost at h
  rw [hr] at h
  dsimp only at h
  cases hroute : jStRouteX P sel s (histOf beta gamma alpha cur.recs) rc.draws with
  | error e => rw [hroute] at h; cases h
  | ok v =>
    rw [hroute,ht] at h
    dsimp only at h
    cases sel with
    | none => cases Option.some.inj h; rfl
    | some lane =>
      dsimp only at h
      cases hp : cur.pairs.take stage lane with
      | none => rw [hp] at h; cases h
      | some pn =>
        rcases pn with ⟨pair,next⟩
        rw [hp] at h
        dsimp only at h
        cases hc : checkSelected P (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s
            (histOf beta gamma alpha cur.recs) r with
        | error e => rw [hc] at h; cases h
        | ok check =>
          rw [hc] at h
          cases hpush : pushAll cur.census stage r.2.2.2.1 with
          | none => rw [hpush] at h; cases h
          | some cs' => rw [hpush] at h; cases Option.some.inj h; rfl

/-- ORIGINAL selected post-processing appends the precise record reconstructed from its SAME returned proof. -/
theorem census_post_selected (P : BlockParams) (lane : Lane) (stage : Stage) (prepared : PreparedPairSource)
    (s : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P (some lane) stage prepared s cur beta gamma alpha raw = some out) :
    ∃ r check pair idx df,
      checkSelected P (OwnedSlot.sourcePlane prepared cur.pairs.next) pair lane s
        (histOf beta gamma alpha cur.recs) r = .ok check ∧
      P.define s (histOf beta gamma alpha cur.recs) r.2.1.draws = .ok df ∧
      selectedPrivate lane 0 df.tabs = some (idx,check.table) ∧ idx = check.word ∧
      out.1 = r.1 ∧ out.2.recs = cur.recs ++ [r.2.1] ∧
      stage.site lane = some cur.census.length ∧
      pushAll cur.census stage [(lane,ZkSDJCen.selTc (check.table,r.2.1.rho,r.2.1.es)
        (out.1.terms.getD idx Fp2.zero))] = some out.2.census := by
  obtain ⟨sp,rc,ac,r,check,pair,next,cs',hr,ht,_,_,hc,hpush,hrecs,hcen⟩ :=
    SolB1DSelected.post_selected P lane stage prepared s cur beta gamma alpha raw out h
  have hs := census_post_proof P (some lane) stage prepared s cur beta gamma alpha raw out sp rc ac r hr ht h
  obtain ⟨df,hdf,hspr⟩ := SolB1DSelected.checkSelected_origin P _ pair lane s _ r check hc
  have hem := (JointRecTrueJ.checkSelected_record P _ pair lane s _ r check hc).2.2
  rw [hem] at hpush
  have hind := (census_push_index hpush).1
  have hrec := census_check_record P _ pair lane s _ r check hc
  refine ⟨r,check,pair,check.word,df,hc,hdf,hspr,rfl,hs,hrecs,hind,?_⟩
  rw [hs,← hrec]
  rw [hcen]
  exact hpush

/-- The exact public definition at the start of the current native cursor history. -/
theorem census_df0 (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2)
    (cur : SlotCursor) (base slot : ℕ) (df : SlotDef)
    (h : (atLog P (elog slot)).define slot (histOf beta gamma alpha cur.recs)
      (ZkSD2Def.slotDr P u base slot) = .ok df) :
    ZkSD2Def.loopDf P elog u beta gamma alpha (cur.recs.map SlotRec.draws) base slot 0 = df := by
  unfold ZkSD2Def.loopDf ZkSD2Def.loopHist ZkSD2Def.loopDr
  simp only [Nat.add_zero,List.range_zero,List.map_nil,List.append_nil,slotsFixedLen]
  change P.define slot (histOf beta gamma alpha cur.recs) (ZkSD2Def.slotDr P u base slot) = .ok df at h
  change (match P.define slot (histOf beta gamma alpha cur.recs) (ZkSD2Def.slotDr P u base slot) with
    | .ok d => d | .error _ => ZkSD2Def.dfNone) = df
  rw [h]

/-- ONE original census update from a complete emitted proof and the public fixed slot readers.
It has no private plane, pair, callback or original record input. -/
noncomputable def censusReadStep (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (stage : Stage) (beta gamma alpha : Fp2) (u : ℕ → Dig) (pre : List (List Fp2))
    (base slot : ℕ) (cs : Census) (sp : SlotProof) : Option Census :=
  match sel slot with
  | none => some cs
  | some lane =>
    let df := ZkSD2Def.loopDf P elog u beta gamma alpha pre base slot 0
    match selectedPrivate lane 0 df.tabs with
    | none => none
    | some (idx,p) => censusPush cs stage lane
      (ZkSDJCen.selTc (p,ZkSDSelAcc.selRhoAt (atLog P (elog slot)) u base slot,
        ZkSDSelAcc.selEsAt (atLog P (elog slot)) u base slot) (sp.terms.getD idx Fp2.zero))

private theorem census_post_none (P : BlockParams) (stage : Stage) (prepared : PreparedPairSource)
    (slot : ℕ) (cur : SlotCursor) (beta gamma alpha : Fp2)
    (raw : Option (SlotProof × SlotRec × Acc) × Tr) (out : SlotProof × SlotCursor)
    (h : ownedSlotPost P none stage prepared slot cur beta gamma alpha raw = some out) :
    out.2.census = cur.census := by
  unfold ownedSlotPost at h
  cases hr : raw.1 with
  | none => rw [hr] at h; cases h
  | some val =>
    rcases val with ⟨sp,rc,ac⟩
    rw [hr] at h
    dsimp only at h
    cases hroute : jStRouteX P none slot (histOf beta gamma alpha cur.recs) rc.draws with
    | error e => rw [hroute] at h; cases h
    | ok v =>
      rw [hroute] at h
      dsimp only at h
      cases ht : jStTail P none slot (histOf beta gamma alpha cur.recs) cur.acc (.ok (sp,rc,ac,raw.2)) with
      | error e => rw [ht] at h; cases h
      | ok r => rw [ht] at h; cases Option.some.inj h; rfl

attribute [local irreducible] slotProveFixedProg

/-- A native unselected slot changes no census record; no assertion about private callbacks is needed. -/
theorem census_step_none {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (slot : ℕ) (active : Bool) (cur : SlotCursor) (hsel : sel slot = none)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha slot active cur).res H u base).1 = some out) :
    censusReadStep P elog sel stage beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.census out.1 =
      some out.2.census := by
  unfold ownedSlotStepProg at h
  rw [hsel] at h
  dsimp only at h
  simp only [Bool.and_true] at h
  rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog slot)) slot) base
    (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
  dsimp only [PProg.res] at h
  change (if active then ownedSlotPost (atLog P (elog slot)) none stage prepared slot cur beta gamma alpha
    ((slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog slot)) (D slot Fp2.zero)
      slot active (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base) else none) = some out at h
  obtain ⟨_,hp⟩ := ite_some active _ out h
  have hc := census_post_none (atLog P (elog slot)) stage prepared slot cur beta gamma alpha _ out hp
  unfold censusReadStep
  rw [hsel,hc]

/-- An ORIGINAL selected step's census is reconstructed from its SAME complete returned proof and public readers.
The actual define/table/point/challenge equations are internally derived from the original execution. -/
theorem census_step_selected {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (slot : ℕ) (active : Bool) (cur : SlotCursor) (lane : Lane) (hsel : sel slot = some lane)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha slot active cur).res H u base).1 = some out) :
    censusReadStep P elog sel stage beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.census out.1 =
      some out.2.census := by
  have hOrig := h
  unfold ownedSlotStepProg at h
  rw [hsel] at h
  dsimp only at h
  cases hp : cur.pairs.take stage lane with
  | none =>
    rw [hp] at h
    simp only [Option.map_none,Option.isSome_none,Bool.and_false] at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog slot)) slot) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    change none = some out at h
    cases h
  | some pn =>
    rcases pn with ⟨pair,next⟩
    rw [hp] at h
    simp only [Option.map_some,Option.isSome_some,Bool.and_true] at h
    rw [PProg.res_andThen H u _ _ (slotFixedLen (atLog P (elog slot)) slot) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key (atLog P (elog slot))
      (OwnedSlot.ownSlotData (atLog P (elog slot)) (D slot) lane (OwnedSlot.sourcePlane prepared cur.pairs.next) pair)
      slot active (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H u base
    change (if active then ownedSlotPost (atLog P (elog slot)) (some lane) stage prepared slot cur beta gamma alpha raw
      else none) = some out at h
    obtain ⟨_,hpost⟩ := ite_some active _ out h
    obtain ⟨r,check,pair',idx,df,_,hd,hspr,_,_,happ,_,hpush⟩ :=
      census_post_selected (atLog P (elog slot)) lane stage prepared slot cur beta gamma alpha raw out hpost
    obtain ⟨rc,hrc,hrho,hes⟩ := ZkSDSelMap.step_rec hL P elog sel D prepared stage beta gamma alpha
      slot active cur H u base hOrig
    have he : r.2.1 = rc := List.singleton_inj.mp (List.append_cancel_left (happ.symm.trans hrc))
    obtain ⟨_,hdr⟩ := ZkSD2Def.ownedSlotStep_def hL P elog sel D prepared stage beta gamma alpha
      slot active cur H u base hOrig
    rw [happ,List.map_append,List.map_singleton] at hdr
    have hdraws : r.2.1.draws = ZkSD2Def.slotDr P u base slot := List.singleton_inj.mp (List.append_cancel_left hdr)
    have hd' : (atLog P (elog slot)).define slot (histOf beta gamma alpha cur.recs)
        (ZkSD2Def.slotDr P u base slot) = .ok df := by rw [← hdraws]; exact hd
    have hdf := census_df0 P elog u beta gamma alpha cur base slot df hd'
    unfold censusReadStep
    rw [hsel]
    dsimp only
    rw [hdf]
    rw [hspr]
    dsimp only
    rw [he,hrho,hes] at hpush
    simpa only [SolB1DSelected.pushAll_singleton] using hpush

/-- Exact census readback for EVERY accepted original owned slot step. -/
theorem census_step {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (slot : ℕ) (active : Bool) (cur : SlotCursor)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha slot active cur).res H u base).1 = some out) :
    censusReadStep P elog sel stage beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.census out.1 =
      some out.2.census := by
  cases hs : sel slot with
  | none => exact census_step_none hL P elog sel D prepared stage beta gamma alpha slot active cur hs H u base out h
  | some lane => exact census_step_selected hL P elog sel D prepared stage beta gamma alpha slot active cur lane hs H u base out h

/-- Reconstruct the complete ordered census using only the emitted proofs and fixed public slot readers. -/
noncomputable def censusReadLoop (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (stage : Stage) (beta gamma alpha : Fp2) (u : ℕ → Dig) :
    List (List Fp2) → ℕ → ℕ → Census → List SlotProof → Option Census
  | _,_,_,cs,[] => some cs
  | pre,base,slot,cs,sp :: tail => do
    let next ← censusReadStep P elog sel stage beta gamma alpha u pre base slot cs sp
    censusReadLoop P elog sel stage beta gamma alpha u
      (pre ++ [ZkSD2Def.slotDr P u base slot]) (base + slotFixedLen P slot) (slot + 1) next tail

/-- EVERY accepted original owned slot loop has exactly this proof-only census readback.
The original data callbacks, prepared sources, private planes and pairs are absent from the getter. -/
theorem census_loop {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (n : ℕ) (active : Bool) (slot : ℕ) (cur : SlotCursor)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active slot cur).res H u base).1 =
      some (sps,last)) :
    censusReadLoop P elog sel stage beta gamma alpha u (cur.recs.map SlotRec.draws) base slot cur.census sps =
      some last.census := by
  induction n generalizing active slot cur base sps last with
  | zero =>
    change (if active then some ([],cur) else none) = some (sps,last) at h
    obtain ⟨_,hh⟩ := ite_some active _ (sps,last) h
    cases Option.some.inj hh
    rfl
  | succ n ih =>
    obtain ⟨sp,next,tail,hs,ht,hl⟩ := SolB1DSlotScalar.scalar_loop_cons hL P elog sel D prepared stage
      beta gamma alpha n active slot cur H u base sps last h
    have hc := census_step hL P elog sel D prepared stage beta gamma alpha slot active cur H u base (sp,next) hs
    have hd := (ZkSD2Def.ownedSlotStep_def hL P elog sel D prepared stage beta gamma alpha
      slot active cur H u base hs).2
    have hi := ih true (slot + 1) next (base + slotFixedLen P slot) tail last ht
    rw [hl,censusReadLoop,hc]
    change censusReadLoop P elog sel stage beta gamma alpha u
      ((cur.recs.map SlotRec.draws) ++ [ZkSD2Def.slotDr P u base slot])
      (base + slotFixedLen P slot) (slot + 1) next.census tail = some last.census
    rw [← hd]
    exact hi

open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.J.Run (jIncSel jOutcSel)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InStageCuts OutStageCuts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InPrefixOk OutPrefixOk inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0 jIncAssemble jBlkAssemble jBlkBodyProg)
open ZK60.ProtocolClassify (StgSame)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JRunInterface (Frame)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Actual original input-prefix census, using its returned proof list at its exact public answer position. -/
theorem census_input_prefix {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : InStageCuts) (hp : InPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    censusReadLoop (C.input.bp (incCtx C.input.pub c.am.2.2.1)) (incElog C.input.pub C.input.geo.bLogN)
      jIncSel .inC Fp2.zero Fp2.zero Fp2.zero u [] (base + 4 + inputAMLen + treePtLen (.inl .inH) + 3)
      0 before.joint.census sps = some cur.census := by
  have hl := SolB1DEndProofs.input_prefix_original_loop hL C hStg cs s active before H u base c hp sps cur hs
  exact census_loop hL _ _ _ _ _ _ _ _ _ 4 _ 0 _ H u _ sps cur hl

/-- Actual original output-prefix census, with the SAME returned head challenges and proof list. -/
theorem census_output_prefix {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp) (cs : JFullSaltedCoins rJ tJ rB tB)
    (s : NativeSample) (active : Bool) (before : WireRun.RunState Committed) (H : QB L → Dig)
    (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts) (hp : OutPrefixOk hL cs C s active before H u base c)
    (sps : List SlotProof) (cur : SlotCursor) (hs : c.slots.2.2.1 = some (sps,cur)) :
    censusReadLoop C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel .outC
      (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2 u []
      (base + outputAMLen + treePtLen (.inl .outH) + 3) 0 before.joint.census sps = some cur.census := by
  have hl := SolB1DEndProofs.output_prefix_original_loop hL C hStg cs s active before H u base c hp sps cur hs
  exact census_loop hL _ _ _ _ _ _ _ _ _ 8 _ 0 _ H u _ sps cur hl

/-- Actual original block body census, for EVERY block at its SAME native slot-loop cut. -/
theorem census_block_body {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ j : Fin ZK60.J.blocks, StgSame (C.middle j) QLTopB.cBlkP)
    (s : NativeSample) (k : Fin ZK60.J.blocks) (before : WireRun.RunState Committed)
    (active : Bool) (bga : Fp2 × Fp2 × Fp2) (tree : MerkleLevels 12) (t : Tr)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (sps : List SlotProof) (cur : SlotCursor)
    (mo : Block.MaskOpening) (tr : Tr)
    (h : (jBlkBodyProg L hL C s k before active bga tree t).res H u base = (some (sps,cur),mo,tr)) :
    censusReadLoop (C.middle k) (fun _ => (C.middle k).endpointLogN) (Blk.selected k.val) (.block k.val)
      bga.1 bga.2.1 bga.2.2 u [] base 0 before.joint.census sps = some cur.census := by
  have hl := SolB1DSourceRun.block_body_loop hL C hStg s k before active bga tree t H u base sps cur mo tr h
  unfold SolB1DMidCode.midBodySlots at hl
  exact census_loop hL _ _ _ _ _ _ _ _ _ 23 active 0 _ H u base sps cur hl

/-- Original successful input assembly installs EXACTLY the returned slot census. -/
theorem census_input_assemble (C : NativeConfig) (before : WireRun.RunState Committed) (tb : Tr)
    (ws et : Dig) (head : EndpointSlotHead) (sps : List SlotProof) (cur : SlotCursor)
    (mah : Option OwnedEndpoints.Opened) (tok : Option Block.OpeningZk) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jIncAssemble C before tb ws et head (some (sps,cur)) mah tok tr).1 = some p) :
    p.1.joint.census = cur.census := by
  unfold jIncAssemble at h
  cases mah with
  | none => cases h
  | some opened =>
    cases tok with
    | none => cases h
    | some close =>
      dsimp only at h
      split_ifs at h
      cases he : B1StageOps.encodeInJPure (InWire.jInStageGeom C.input)
          ⟨none,opened.core head sps,[close]⟩ before.owner.sourceSeal.root before.binding ws et with
      | error e => rw [he] at h; cases h
      | ok f => rw [he] at h; cases Option.some.inj h; rfl

/-- Original successful block assembly installs EXACTLY the returned slot census. -/
theorem census_block_assemble (C : NativeConfig) (k : Fin ZK60.J.blocks) (active : Bool)
    (before : WireRun.RunState Committed) (ws et ar hr mr : Dig)
    (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tow : List UInt8) (tr : Tr)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : (jBlkAssemble C k active before ws et ar hr mr (some (sps,cur)) mo tow tr).1 = some p) :
    p.1.joint.census = cur.census := by
  unfold jBlkAssemble at h
  dsimp only at h
  split_ifs at h
  cases he : B1StageOps.encodeBlockJPure (C.middle k).geom true k ⟨ar,hr,mr,sps,mo,tow⟩ before.binding ws et with
  | error e => rw [he] at h; cases h
  | ok f => rw [he] at h; cases Option.some.inj h; rfl

open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (incEndAt inputEndBase inc_end_value)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg
  (jIncFixedProg jBlkFixedProgGen jBlkCommitAMProg jBlkCommitAMLen jBlkDrawHProg jBlkDrawHLen)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (blkBga blkSlotBase jBlkDrawHProg_res_bga)
open private jIncFixedProgGen_res_eq jBlkFixedProgGen_res_eq jBlkEndProg_res_eq
  from ZK60Formal.Lib.SegmentRun.JPrivacy.B1ShapeIndep

/-- The SAME original input-stage result carries its returned loop census into the next stage. -/
theorem census_input_stage {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (C : NativeConfig) (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0) (s : NativeSample)
    (tok : MerkleLevels 11) (active : Bool) (before : WireRun.RunState Committed)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C s active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jIncFixedProg L hL cs C s tok active before).res H u base).1 = some p)
    (hs : c.slots.2.2.1 = some (sps,cur)) : p.1.joint.census = cur.census := by
  let e := incEndAt hL C s before tok c.am.1 c.slots.1 c.am.2.1 c.am.2.2.1 c.slots.2.1
    c.slots.2.2.1 c.slots.2.2.2 H u (inputEndBase base)
  have hv := jIncFixedProgGen_res_eq hL cs (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH)
    rfl rfl rfl C hStg s tok active before H u base c.bind hp.1 c.am hp.2.1 c.slots hp.2.2
  change (jIncFixedProg L hL cs C s tok active before).res H u base = _ at hv
  rw [hv,inc_end_value] at h
  change (jIncAssemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 c.slots.2.2.1
    e.mah.1 e.token.1 e.token.2).1 = some p at h
  rw [hs] at h
  exact census_input_assemble C before c.bind.2 c.bind.1 e.tag c.slots.2.1 sps cur e.mah.1 e.token.1 e.token.2 p h

/-- The original accepted block contains its SAME body, and installs that body's EXACT census.
This cut retains the real body success, rather than replacing it with an independently assembled cursor. -/
theorem census_block_stage_cut {L : ℕ} (hL : 2 ^ 20 ≤ L) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidA tidM tidH : JTreeId) (hdM : jTreeDepth tidM = 12) (C : NativeConfig)
    (bad : Fin ZK60.J.blocks → Fp2 × Fp2 × Fp2 → Bool)
    (hStg : ∀ j : Fin ZK60.J.blocks, StgSame (C.middle j) QLTopB.cBlkP)
    (s : NativeSample) (k : Fin ZK60.J.blocks) (active : Bool) (before : WireRun.RunState Committed) (ws : Dig)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (p : WireRun.RunState Committed × Frame × Dig)
    (h : ((jBlkFixedProgGen L hL cs tidA tidM tidH hdM C bad s k active before ws).res H u base).1 = some p) :
    ∃ (act : Bool) (t : Tr) (sps : List SlotProof) (cur : SlotCursor) (mo : Block.MaskOpening) (tr : Tr),
      (jBlkBodyProg L hL C s k before act (blkBga tidA tidM u base)
        (levelsOfV u 12 (base + 2 + treePtLen tidA)) t).res H u (blkSlotBase tidA tidM tidH base) =
        (some (sps,cur),mo,tr) ∧ p.1.joint.census = cur.census := by
  rw [jBlkFixedProgGen_res_eq hL cs tidA tidM tidH hdM C bad hStg s k active before ws H u base
    _ rfl _ rfl _ rfl _ rfl] at h
  generalize hrAM : (jBlkCommitAMProg L hL cs tidA tidM C s k before).res H u base = rAM at h
  have htree0 : rAM.2.2 = levelsOfV u (jTreeDepth tidM) (base + 2 + treePtLen tidA) := by
    rw [← hrAM]
    exact SolB1DMidCode.mid_commit_mtree hL cs tidA tidM C s k before H u base
  have htree := (congrArg (cast (congrArg MerkleLevels hdM)) htree0).trans (SolB1DMidCode.mid_levels_cast hdM u _)
  generalize hrH : (jBlkDrawHProg L hL cs tidH s k rAM.2.1.root rAM.2.2.getRoot rAM.1).res H u
    (base + jBlkCommitAMLen tidA tidM) = rH at h
  have hbga : rH.1 = blkBga tidA tidM u base := by
    rw [← hrH]
    exact jBlkDrawHProg_res_bga hL cs _ _ _ s k _ _ _ H u base
  let act := active && decide (before.cursor = .block k ∧ before.root = some before.owner.sourceSeal.root) &&
    (BlockSources.packSource BlockSources.shieldA (s.middle k).a).isSome &&
    (BlockSources.packSource BlockSources.shieldH ((s.middle k).h rH.1)).isSome && !bad k rH.1
  generalize hrB : (jBlkBodyProg L hL C s k before act rH.1
    (cast (congrArg MerkleLevels hdM) rAM.2.2) rH.2.2).res H u
    (base + jBlkCommitAMLen tidA tidM + jBlkDrawHLen tidH) = rBdy at h
  rw [jBlkEndProg_res_eq hL cs C s k _ before ws _ _ _ _ _ _ H u _ _ rfl _ rfl _ rfl] at h
  rcases rBdy with ⟨_ | ⟨sps,cur⟩,mo,tr⟩
  · rw [B1StageRunIn.jBlkAssemble_none] at h
    cases h
  · have hc := census_block_assemble C k _ before ws _ _ _ _ sps cur mo _ _ p h
    refine ⟨act,rH.2.2,sps,cur,mo,tr,?_,hc⟩
    rw [← hbga,← htree]
    exact hrB

/-- A component getter reads the checked terminal word from the SAME emitted proof.
Changing only the public selected challenge exercises the original refusal check. -/
def censusFixture (bad : Bool) : Option Census :=
  pushAll SolB1DSelected.fixtureCensus .outC [(.input,
    ZkSDJCen.selTc (if bad then ZkSDJCen.nvBad else ZkSDJCen.nvSel)
      (SolB1DSelected.fixtureRun.1.terms.getD 0 Fp2.zero))]

theorem census_fixture_good : censusFixture false = some
    (SolB1DSelected.fixtureCensus ++ [(ZK60.J.sites - 1,SolB1DSelected.fixtureRecord)]) := by
  have hr := census_check_record SolB1DSelected.fixtureP [Fp.zero] Fp2.zero .input 0
    SolB1DSelected.fixtureHist SolB1DSelected.fixtureRun SolB1DSelected.fixtureCheck SolB1DSelected.fixture_check
  change SolB1DSelected.fixtureRecord = ZkSDJCen.selTc ZkSDJCen.nvSel
    (SolB1DSelected.fixtureRun.1.terms.getD 0 Fp2.zero) at hr
  unfold censusFixture
  simp only [Bool.false_eq_true,ite_false]
  rw [← hr]
  exact SolB1DSelected.fixture_push

theorem census_fixture_bad : censusFixture true = none := by decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises bad := bad = false
  honestAccepts bad := censusFixture bad = some
    (SolB1DSelected.fixtureCensus ++ [(ZK60.J.sites - 1,SolB1DSelected.fixtureRecord)])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨false,rfl,census_fixture_good⟩

/-- The changed challenge loses the entire original census result. -/
theorem nonVacuity_discriminates : ¬ nonVacuitySpec.honestAccepts true := by
  change censusFixture true ≠ some _
  rw [census_fixture_bad]
  intro h
  cases h

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DCensus
