/-
Route (b1), D110: the IN-C stage's tagged twin (`incStageT`), forgetting to `QLInC.incStageOC` and honest at every
oracle.

* `InCI`: position information exported by `incStageT` (offsets and stored levels of `A`, `M`, `H`, head and `H`-root
  offsets, slot infos, `OpenMAHI`, and token PCS block offsets) for the final receipt verifier's re-run.
* **`fgt_incStageT`**: forgets to `QLInC.incStageOC`, with no premise.
* **`honest_incStageT`**: honest at every oracle given the leaf count, deployed table row counts, `64 ≤ L`, and the
  stored token tree `lvTok` at offset `offTok`.

Fixture: `checkTokenEpOC_ok_queries` on one well-placed claim matches `rhosOC`; failure control: the empty token claim
list refuses with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1OpenMAH
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLInC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1InCStage

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab ofOZ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened readSlots)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC rhosOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (openMAHOC pcsStoredOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (pcsAtOC openingChallengesOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incHeadOps rootAbsOps checkTokenEpOC incShape tokShape geoA geoH incSlotD
  incStageOC ncTokClaim)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI b1sl_run_ret honest_bindC_ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (liftI ebindC proveLoopT fgt_proveLoopT honest_proveLoopT
  proveLoopT_some fgt_bindC_liftI fgt_ebindC liftI_ok honest_ebindC)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (openingChallengesOC_ok_queries groupZclaims_sum_eq_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (vStLoopT toOC_vStLoopT honest_vStLoopT pcsProveT pcsStoredT
  toOC_pcsStoredT honest_pcsProveT pcsAtT toOC_pcsAtT honest_pcsAtT OpenMAHI openMAHT fgt_openMAHT honest_openMAHT)

private theorem b1in_fgt_bC {Q D α β γ : Type} {f : β → γ} {A : OC Q D α} {K : α → OC Q D γ} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, fgt f (k a m) = K a) :
    fgt f (bindC t c k) = A.bind K := by
  rw [fgt_bindC_eq t c k hk, ht]

private theorem b1in_honest_bind {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

/-! ## 1. Token check query identity -/

section TokCheck

variable {L : ℕ}

theorem checkTokenEpOC_ok_queries (G : QB L → Dig) (cl : List Block.ZClaim) (data n rows logN : ℕ) (t : Tr)
    (hrows : data + epMaskRows = rows)
    (hok : (checkTokenEpOC (L := L) cl data n t).run G = .ok ()) :
    OC.queries G (checkTokenEpOC (L := L) cl data n t) =
      OC.queries G (rhosOC (L := L) rows (groupZclaims (cl.map toZClaim) rows logN) t) := by
  unfold checkTokenEpOC at hok ⊢
  rcases cl with _ | ⟨c, _ | _⟩
  · cases hok
  · dsimp only at hok ⊢
    rcases hcp : c.parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
    · simp only [hcp] at hok; cases hok
    · simp only [hcp] at hok; cases hok
    · simp only [hcp] at hok; cases hok
    · simp only [hcp] at hok ⊢
      split_ifs at hok with hg
      · rw [ite_eq_left hg]
        have hsum : ([1] : List ℕ).sum = ((groupZclaims ([c].map toZClaim) rows logN).map fun g => g.2.length).sum := by
          rw [groupZclaims_sum_eq_length]; rfl
        rw [hrows] at hok ⊢
        exact openingChallengesOC_ok_queries G [1] rows (data + 2) _ t hsum hok
      · cases hok
    · simp only [hcp] at hok; cases hok
  · cases hok

end TokCheck

/-! ## 2. The IN-C stage twin -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- Position information exported by `incStageT` for the final receipt verifier's re-run. -/
structure InCI where
  offA : ℕ
  lvA : List (Array Dig)
  offM : ℕ
  lvM : List (Array Dig)
  offHead : ℕ
  offDraws : ℕ
  offH : ℕ
  lvH : List (Array Dig)
  offRootH : ℕ
  slotIs : List SlotI
  mahI : OpenMAHI
  cTok1 : ℕ
  cTok3 : ℕ
  deriving Inhabited

/-- **The IN-C stage's twin** (`QLInC.incStageOC`), returning `InCI` alongside the stage result. -/
noncomputable def incStageT (C : NativeConfig) (s : NativeSample) (lvTok : List (Array Dig))
    (lr' q elr eq : ℕ) (before : WireRun.RunState Committed) (cL offTok c : ℕ) :
    TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × InCI)) :=
  bindC (ofOC (tableTreeOC lo C.stageTag (incShape C).depth s.input.a)) c fun lvA cA =>
  bindC (ofOC (tableTreeOC lo C.stageTag 12 (mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m))) cA fun lvM cM =>
  let ar := (readRoot lvA).getD zeroDig
  let mr := (readRoot lvM).getD zeroDig
  bindC (ofOC (jOpsOC before.transcript (incHeadOps C.input ar mr))) cM fun t1 c1 =>
  bindC (ofOC (jcChVecOC t1 (incHeadDraws C.input.pub))) c1 fun p c2 =>
  if incAlphaBad (incCtx C.input.pub p.1) = true then ret (.error "joint IN-C owned slot failed") else
  bindC (ofOC (tableTreeOC lo C.stageTag (incShape C).depth (s.input.h p.1))) c2 fun lvH cH =>
  let hr := (readRoot lvH).getD zeroDig
  bindC (ofOC (jOpsOC p.2 (rootAbsOps labH hr C.input.lay.hRows C.input.lay.logN))) cH fun tH c3 =>
  let head : EndpointSlotHead := ⟨ar, mr, hr, p.1, tH⟩
  ebindC (bindC (proveLoopT (C.input.bp (incCtx C.input.pub p.1)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      (incSlotD (lr := lr) U hbij C s p.1) before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
      C.input.lay.ns 0 (slotStart head before.owner.pairs before.joint.census) c3) c3 fun x _ =>
        ret (liftI (liftLocal "joint IN-C owned slot failed") x)) c3 fun sr c4 =>
  bindC (vStLoopT (C.input.bp (incCtx C.input.pub p.1)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
      Fp2.zero Fp2.zero Fp2.zero [] 0 sr.1.1 {} [] tH sr.2 c4) c4 fun fnat c5 =>
  match fnat with
  | .error e => ret (.error e)
  | .ok native =>
  match readSlots sr.1.2 native with
  | .error e => ret (.error e)
  | .ok r =>
  bindC (openMAHT lo U hbij C.stageTag 4 C.input.lay.ns s.input.m lvM (incShape C) (incShape C) s.input.a
      (s.input.h p.1) lvA lvH (geoA C.input) (geoH C.input) C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows
      ar hr mr C.input.lay.nFunctionals false C.input.lay.logupSumClaim r cL cA c c2 c5) c5 fun fop c6 =>
  match fop with
  | .error e => ret (.error e)
  | .ok (opened, mahI) =>
  bindC (ofOC (checkTokenEpOC r.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN opened.afterH)) c6 fun fck c7 =>
  match fck with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (pcsStoredT lvTok (tokShape C) s.token C.tokenRoot r.acc.claims.inp opened.afterH c6 c7 c7) c7 fun fcl c8 =>
  match fcl with
  | .error e => ret (.error e)
  | .ok close =>
  bindC (pcsAtT lo C.stageTag C.input.pub.epLogN elr eq C.tokenRoot C.input.geo.epRows r.acc.claims.inp close
      opened.afterH cL (tokShape C).depth offTok lvTok c6 c8 c8) c8 fun fat _ =>
  match fat with
  | .error e => ret (.error e)
  | .ok afterToken =>
  ret (if (!r.acc.claims.out.isEmpty) = true then .error "unexpected pending IN-C boundary claim" else
    .ok ((⟨none, opened.core head sr.1.1, [close]⟩, r.pairs, r.census, afterToken),
      ⟨c, lvA, cA, lvM, cM, c1, c2, lvH, cH, sr.2, mahI, c6, c8⟩))

/-- **`incStageT` forgets to `QLInC.incStageOC`**, with no premise. -/
theorem fgt_incStageT (C : NativeConfig) (s : NativeSample) (lvTok : List (Array Dig))
    (lr' q elr eq : ℕ) (before : WireRun.RunState Committed) (cL offTok c : ℕ) :
    fgt (Except.map Prod.fst) (incStageT lo U hbij C s lvTok lr' q elr eq before cL offTok c) =
      incStageOC lo U hbij C s lvTok lr' q elr eq before := by
  unfold incStageT incStageOC
  refine b1in_fgt_bC _ c _ (toOC_ofOC _) fun lvA cA => ?_
  refine b1in_fgt_bC _ cA _ (toOC_ofOC _) fun lvM cM => ?_
  refine b1in_fgt_bC _ cM _ (toOC_ofOC _) fun t1 c1 => ?_
  refine b1in_fgt_bC _ c1 _ (toOC_ofOC _) fun p c2 => ?_
  dsimp only
  by_cases hb : incAlphaBad (incCtx C.input.pub p.1) = true
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  rw [ite_eq_right hb, ite_eq_right hb]
  refine b1in_fgt_bC _ c2 _ (toOC_ofOC _) fun lvH cH => ?_
  refine b1in_fgt_bC _ cH _ (toOC_ofOC _) fun tH c3 => ?_
  refine fgt_ebindC _ c3 _ _ _ (fgt_bindC_liftI _ c3 _ _ (fgt_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ c3)) fun sr c4 => ?_
  unfold ebind
  refine b1in_fgt_bC _ c4 _ (toOC_vStLoopT _ _ _ _ _ _ _ _ _ _ _ _ sr.2 c4) fun fnat c5 => ?_
  rcases fnat with e | native
  · rfl
  dsimp only
  rcases readSlots sr.1.2 native with e | r
  · rfl
  dsimp only [OC.bind]
  have hfm := fgt_openMAHT lo U hbij C.stageTag 4 C.input.lay.ns s.input.m lvM (incShape C) (incShape C) s.input.a
      (s.input.h p.1) lvA lvH (geoA C.input) (geoH C.input) C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows
      ((readRoot lvA).getD zeroDig) ((readRoot lvH).getD zeroDig) ((readRoot lvM).getD zeroDig)
      C.input.lay.nFunctionals false C.input.lay.logupSumClaim r cL cA c c2 c5
  unfold fgt at hfm
  rw [← hfm, b1_oc_bind_assoc]
  refine fgt_bindC_eq _ c5 _ fun fop c6 => ?_
  rcases fop with e | ⟨opened, mahI⟩
  · rfl
  dsimp only
  refine b1in_fgt_bC _ c6 _ (toOC_ofOC _) fun fck c7 => ?_
  rcases fck with e | u
  · rfl
  dsimp only
  refine b1in_fgt_bC _ c7 _ (toOC_pcsStoredT _ _ _ _ _ _ _ _ _) fun fcl c8 => ?_
  rcases fcl with e | close
  · rfl
  dsimp only
  refine b1in_fgt_bC _ c8 _ (toOC_pcsAtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun fat _ => ?_
  rcases fat with e | afterToken
  · rfl
  · dsimp only; split_ifs <;> rfl

/-- **Honesty of `incStageT`** at every oracle. -/
theorem honest_incStageT (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample)
    (lr' q elr eq : ℕ) (before : WireRun.RunState Committed) (cL offTok c : ℕ) (log : List (QB L))
    (hc : log.length = c) (hSv : 4 = C.input.lay.ns)
    (hlogN : (incShape C).logN = C.input.lay.logN) (hdepth : (incShape C).depth = C.input.lay.logN + lr')
    (hq : (incShape C).checks = q)
    (hrowsA : s.input.a.rows.length = C.input.lay.aRows)
    (hrowsH : ∀ ch, (s.input.h ch).rows.length = C.input.lay.hRows)
    (htlogN : (tokShape C).logN = C.input.pub.epLogN) (htdepth : (tokShape C).depth = C.input.pub.epLogN + elr)
    (htq : (tokShape C).checks = eq)
    (htrows1 : C.input.geo.epDataRows + epMaskRows = C.input.geo.epRows)
    (htrows2 : s.token.rows.length = C.input.geo.epRows)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries Gr (colLeafOC lo C.stageTag ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).cols i)
        ((mTab C.input.lay.ns (cosetPt (rootFp 12)) s.input.m).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ (incShape C).depth,
      (OC.queries Gr (colLeafOC lo C.stageTag (s.input.a.cols i) (s.input.a.salts i))).length = cL)
    (hHLC : ∀ ch, ∀ i < 2 ^ (incShape C).depth,
      (OC.queries Gr (colLeafOC lo C.stageTag ((s.input.h ch).cols i) ((s.input.h ch).salts i))).length = cL)
    (hTLC : ∀ i < 2 ^ (tokShape C).depth,
      (OC.queries Gr (colLeafOC lo C.stageTag (s.token.cols i) (s.token.salts i))).length = cL)
    (h64 : 64 ≤ L)
    (hlogTok : ∀ x qv, (OC.queries Gr (tableTreeOC lo C.stageTag (tokShape C).depth s.token))[x]? = some qv →
      log[offTok + x]? = some qv) :
    Honest Gr (incStageT lo U hbij C s ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run Gr)
      lr' q elr eq before cL offTok c) log := by
  unfold incStageT
  refine honest_bindC_ofOC Gr _ c _ log fun lvA cA logA hlvA hcA hlogA => ?_
  have hlogA_len : logA.length = cA := by rw [hlogA, List.length_append, hc, hcA]
  refine honest_bindC_ofOC Gr _ cA _ logA fun lvM cM logM hlvM hcM hlogM => ?_
  have hlogM_len : logM.length = cM := by rw [hlogM, List.length_append, hlogA_len, hcM]
  refine honest_bindC_ofOC Gr _ cM _ logM fun t1 c1 log1 _ hc1 hlog1 => ?_
  refine honest_bindC_ofOC Gr _ c1 _ log1 fun p c2 log2 _ hc2 hlog2 => ?_
  have hlog2_len : log2.length = c2 := by
    simp only [hlog2, hlog1, hc2, hc1, List.length_append, hlogM_len, Nat.add_assoc]
  have hpfx_M2 : logM <+: log2 := by
    rw [hlog2, hlog1]; simp only [List.append_assoc]; exact List.prefix_append _ _
  have hpfx_A2 : logA <+: log2 := (hlogM ▸ List.prefix_append _ _).trans hpfx_M2
  have hpfx_02 : log <+: log2 := (hlogA ▸ List.prefix_append _ _).trans hpfx_A2
  dsimp only
  by_cases hb : incAlphaBad (incCtx C.input.pub p.1) = true
  · rw [ite_eq_left hb]; trivial
  rw [ite_eq_right hb]
  refine honest_bindC_ofOC Gr _ c2 _ log2 fun lvH cH logH hlvH hcH hlogH => ?_
  have hlogH_len : logH.length = cH := by rw [hlogH, List.length_append, hlog2_len, hcH]
  refine honest_bindC_ofOC Gr _ cH _ logH fun tH c3 log3 _ hc3 hlog3 => ?_
  have hlog3_len : log3.length = c3 := by rw [hlog3, List.length_append, hlogH_len, hc3]
  refine b1in_honest_bind Gr _ c3 _ log3 ?_ fun r3 c4 log4 hr3 hc4 hlog4 => ?_
  · refine b1in_honest_bind Gr _ c3 _ log3 (honest_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlog3_len)
      fun _ _ _ _ _ _ => trivial
  cases r3 with
  | error e => trivial
  | ok sr =>
      dsimp only
      have hsr : (bindC (proveLoopT (C.input.bp (incCtx C.input.pub p.1)) (incElog C.input.pub C.input.geo.bLogN) jIncSel
          (incSlotD (lr := lr) U hbij C s p.1) before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero
          C.input.lay.ns 0 (slotStart ⟨(readRoot lvA).getD zeroDig, (readRoot lvM).getD zeroDig,
            (readRoot lvH).getD zeroDig, p.1, tH⟩ before.owner.pairs before.joint.census) c3) c3 fun x _ =>
          ret (liftI (liftLocal "joint IN-C owned slot failed") x)).run Gr = .ok sr := hr3.symm
      rw [run_bindC] at hsr
      obtain ⟨⟨slots, st'⟩, hpl, hok_sr⟩ := liftI_ok (liftLocal "joint IN-C owned slot failed")
        (fun _ _ h => by cases h) _ sr hsr
      have hsr1 : sr.1 = (slots, st') := by unfold liftLocal at hok_sr; exact (Except.ok.inj hok_sr).symm
      have hlog4_eq : log4 = log3 ++ rlog Gr (proveLoopT (C.input.bp (incCtx C.input.pub p.1))
          (incElog C.input.pub C.input.geo.bLogN) jIncSel (incSlotD (lr := lr) U hbij C s p.1)
          before.owner.sourceSeal.prepared .inC Fp2.zero Fp2.zero Fp2.zero C.input.lay.ns 0
          (slotStart ⟨(readRoot lvA).getD zeroDig, (readRoot lvM).getD zeroDig,
            (readRoot lvH).getD zeroDig, p.1, tH⟩ before.owner.pairs before.joint.census) c3) := by
        rw [hlog4, rlog_bindC, b1_rlog_ret, List.append_nil]
      have hslots := proveLoopT_some Gr (C.input.bp _) _ _ _ _ _ _ _ _ _ 0 _ _ slots st' sr.2 hpl log3 hlog3_len
      have hlog4_len : log4.length = c4 := by rw [hlog4, List.length_append, hlog3_len, hc4]
      refine b1in_honest_bind Gr _ c4 _ log4 ?_ fun fnat c5 log5 _ hc5 hlog5 => ?_
      · rw [hsr1, hlog4_eq]
        exact honest_vStLoopT Gr (C.input.bp _) _ _ _ _ _ [] 0 slots {} [] tH sr.2 c4 _ hslots.1
      have hlog5_len : log5.length = c5 := by rw [hlog5, List.length_append, hlog4_len, hc5]
      have hpfx_H5 : logH <+: log5 := (hlog3 ▸ List.prefix_append _ _).trans
        ((hlog4 ▸ List.prefix_append _ _).trans (hlog5 ▸ List.prefix_append _ _))
      have hpfx_25 : log2 <+: log5 := (hlogH ▸ List.prefix_append _ _).trans hpfx_H5
      rcases fnat with e | native
      · trivial
      dsimp only
      rcases readSlots sr.1.2 native with e | r
      · trivial
      dsimp only
      refine b1in_honest_bind Gr _ c5 _ log5 ?_ fun fop c6 log6 _ hc6 hlog6 => ?_
      · rw [hlvM, hlvA, hlvH]
        exact honest_openMAHT lo U hbij Gr C.stageTag 4 C.input.lay.ns s.input.m (incShape C) (incShape C) s.input.a
          (s.input.h p.1) (geoA C.input) (geoH C.input) C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows _ _ _
          C.input.lay.nFunctionals false C.input.lay.logupSumClaim r cL cA c c2 c5 log5 hlog5_len hSv
          hlogN hdepth hq hrowsA rfl hlogN hdepth hq (hrowsH p.1) rfl hMaskLC hALC (hHLC p.1) h64
          (fun x qv hx => b1_get_pfx (hpfx_M2.trans hpfx_25) (by rw [hlogM, b1_getElem?_off _ _ _ _ hlogA_len]; exact hx))
          (fun x qv hx => b1_get_pfx (hpfx_A2.trans hpfx_25) (by rw [hlogA, b1_getElem?_off _ _ _ _ hc]; exact hx))
          (fun x qv hx => b1_get_pfx hpfx_H5 (by rw [hlogH, b1_getElem?_off _ _ _ _ hlog2_len]; exact hx))
      have hlog6_len : log6.length = c6 := by rw [hlog6, List.length_append, hlog5_len, hc6]
      have hpfx_06 : log <+: log6 := (hpfx_02.trans hpfx_25).trans (hlog6 ▸ List.prefix_append _ _)
      rcases fop with e | ⟨opened, mahI⟩
      · trivial
      dsimp only
      refine honest_bindC_ofOC Gr _ c6 _ log6 fun fck c7 log7 hfck hc7 hlog7 => ?_
      have hlog7_len : log7.length = c7 := by rw [hlog7, List.length_append, hlog6_len, hc7]
      have hpfx_07 : log <+: log7 := hpfx_06.trans (hlog7 ▸ List.prefix_append _ _)
      rcases fck with e | uTok
      · trivial
      dsimp only
      have hckTq := checkTokenEpOC_ok_queries Gr r.acc.claims.inp C.input.geo.epDataRows C.input.pub.epN
        C.input.geo.epRows C.input.pub.epLogN opened.afterH htrows1 hfck.symm
      have hpcsT_h : Honest Gr (pcsStoredT ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run Gr) (tokShape C)
          s.token C.tokenRoot r.acc.claims.inp opened.afterH c6 c7 c7) log7 := by
        unfold pcsStoredT
        split_ifs
        · trivial
        · trivial
        · refine b1in_honest_bind Gr _ c7 _ log7 ?_ fun _ _ _ _ _ _ => trivial
          refine honest_pcsProveT Gr _ _ s.token (r.acc.claims.inp.map toZClaim) opened.afterH c6 c7 c7 log7 ?_
            (fun i hi => ?_)
          · rw [hc7, Nat.add_sub_cancel_left, hckTq, HonestOpen.pGroups, htrows2, htlogN]
          · simp only [HonestOpen.pGroups, htrows2, htlogN] at hi ⊢
            rw [hlog7, b1_getElem?_off _ _ _ _ hlog6_len, hckTq]
      refine b1in_honest_bind Gr _ c7 _ log7 hpcsT_h fun fcl c8 log8 hfcl hc8 hlog8 => ?_
      have hpfx_08 : log <+: log8 := hpfx_07.trans (hlog8 ▸ List.prefix_append _ _)
      rcases fcl with e | close
      · trivial
      dsimp only
      have hfcl' := hfcl.symm
      unfold pcsStoredT at hfcl'
      split_ifs at hfcl' with hgT1 hgT2
      · cases hfcl'
      · cases hfcl'
      rw [run_bindC, b1sl_run_ret] at hfcl'
      cases hfcl'
      have hrlogT_eq : rlog Gr (pcsStoredT ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run Gr) (tokShape C)
          s.token C.tokenRoot r.acc.claims.inp opened.afterH c6 c7 c7) =
          rlog Gr (pcsProveT ((tableTreeOC lo C.stageTag (tokShape C).depth s.token).run Gr)
            ⟨(tokShape C).logN, 2 ^ ((tokShape C).depth - (tokShape C).logN), (tokShape C).checks, (tokShape C).checks⟩
            s.token (r.acc.claims.inp.map toZClaim) opened.afterH c6 c7 c7) := by
        unfold pcsStoredT
        rw [ite_eq_right hgT1, ite_eq_right hgT2, rlog_bindC, b1_rlog_ret, List.append_nil]
      refine b1in_honest_bind Gr _ c8 _ log8 ?_ fun fat _ _ _ _ _ => by rcases fat with e | afterToken <;> trivial
      exact honest_pcsAtT lo Gr C.stageTag (tokShape C) s.token C.input.pub.epLogN elr eq C.tokenRoot C.input.geo.epRows
        r.acc.claims.inp opened.afterH cL offTok c6 c7 c8 c8 log8 htlogN htdepth htq htrows2
        (by rw [hc7, Nat.add_sub_cancel_left, hckTq]) (by rw [hc8, hrlogT_eq])
        (fun i hi => by
          have h1 : log7[c6 + i]? = (OC.queries Gr (rhosOC C.input.geo.epRows
              (groupZclaims (r.acc.claims.inp.map toZClaim) C.input.geo.epRows C.input.pub.epLogN) opened.afterH))[i]? := by
            rw [hlog7, b1_getElem?_off _ _ _ _ hlog6_len, hckTq]
          rw [List.getElem?_eq_getElem hi] at h1 ⊢
          exact b1_get_pfx (hlog8 ▸ List.prefix_append _ _) h1)
        (fun i hi => by
          rw [← hrlogT_eq] at hi ⊢
          rw [hlog8, b1_getElem?_off _ _ _ _ hlog7_len])
        hTLC h64 (fun x qv hx => b1_get_pfx hpfx_08 (hlogTok x qv hx)) (by omega)

end Stage

/-! ## 3. Non-vacuity: token check query match + empty-claim failure control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := InCI × List Block.ZClaim
  premises p := p.1.offA = 0 ∧ p.1.offM = 1 ∧ p.2 = [ncTokClaim]
  honestAccepts p :=
    p.1.offA < p.1.offM ∧
    (∀ (G : QB 64 → Dig) (t : Tr),
      (checkTokenEpOC (L := 64) p.2 1 1 t).run G = .ok () →
      OC.queries G (checkTokenEpOC (L := 64) p.2 1 1 t) =
        OC.queries G (rhosOC (L := 64) (1 + epMaskRows) (groupZclaims (p.2.map toZClaim) (1 + epMaskRows) 0) t)) ∧
    ∀ (G : QB 64 → Dig) (t : Tr),
      (checkTokenEpOC (L := 64) p.2.tail 1 1 t).run G = .error
        "token I/O: a token endpoint claim differs from the declared schedule (one claim, its own terminal pair)"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨({ (default : InCI) with offA := 0, offM := 1 }, [ncTokClaim]), ⟨rfl, rfl, rfl⟩, by decide,
    fun G t hok => checkTokenEpOC_ok_queries G [ncTokClaim] 1 1 (1 + epMaskRows) 0 t rfl hok,
    fun _ _ => rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1InCStage
