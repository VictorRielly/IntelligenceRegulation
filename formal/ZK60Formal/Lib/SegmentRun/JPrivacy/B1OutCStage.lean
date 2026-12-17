/-
Route (b1), D110: the OUT-C stage's tagged twin (`outcStageT`), forgetting to `QLOutC.outcStageOC` and honest at every
oracle.

* `OutCI`: position information exported by `outcStageT` (offsets and stored levels of `A`, `M`, `H`, head and `H`-root
  offsets, slot infos, and `OpenMAHI`) for the final receipt verifier's re-run.
* **`fgt_outcStageT`**: forgets to `QLOutC.outcStageOC`, with no premise.
* **`honest_outcStageT`**: honest at every oracle given the leaf count, deployed table row counts, and `64 ≤ L`.

Fixture: `OutCI` carries the head offset and `openMAHI`; failure control: `outcAlphaBad` refuses the zero-entry draw
pair.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1OpenMAH
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOutC

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened readSlots)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcChVecOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot colLeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (rootAbsOps)
open ZK60.Lib.SegmentRun.JPrivacy.QLOutC (outcHeadOps outShape geoA geoH outSlotD outcStageOC ncOutcAlpha_bad)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI honest_bindC_ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (liftI ebindC proveLoopT fgt_proveLoopT honest_proveLoopT
  proveLoopT_some fgt_bindC_liftI fgt_ebindC liftI_ok honest_ebindC)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (vStLoopT toOC_vStLoopT honest_vStLoopT OpenMAHI openMAHT fgt_openMAHT
  honest_openMAHT)

private theorem b1out_fgt_bC {Q D α β γ : Type} {f : β → γ} {A : OC Q D α} {K : α → OC Q D γ} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, fgt f (k a m) = K a) :
    fgt f (bindC t c k) = A.bind K := by
  rw [fgt_bindC_eq t c k hk, ht]

private theorem b1out_honest_bind {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

/-! ## 1. The OUT-C stage twin -/

section Stage

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- Position information exported by `outcStageT` for the final receipt verifier's re-run. -/
structure OutCI where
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
  deriving Inhabited

/-- **The OUT-C stage's twin** (`QLOutC.outcStageOC`), returning `OutCI` alongside the stage result. -/
noncomputable def outcStageT (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (before : WireRun.RunState Committed) (cL c : ℕ) :
    TOC (QB L) Dig (Except String ((StageSeg × LivePairs × Census × Tr) × OutCI)) :=
  bindC (ofOC (tableTreeOC lo C.stageTag (outShape C).depth s.output.a)) c fun lvA cA =>
  bindC (ofOC (tableTreeOC lo C.stageTag 12 (mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m))) cA fun lvM cM =>
  let ar := (readRoot lvA).getD zeroDig
  let mr := (readRoot lvM).getD zeroDig
  bindC (ofOC (jOpsOC before.transcript (outcHeadOps C.output ar mr))) cM fun t1 c1 =>
  bindC (ofOC (jcChVecOC t1 2)) c1 fun p c2 =>
  if outcAlphaBad p.1 = true then ret (.error "joint OUT-C owned slot failed") else
  bindC (ofOC (tableTreeOC lo C.stageTag (outShape C).depth (s.output.h p.1))) c2 fun lvH cH =>
  let hr := (readRoot lvH).getD zeroDig
  bindC (ofOC (jOpsOC p.2 (rootAbsOps labH hr C.output.bp.hRows C.output.bp.logCols))) cH fun tH c3 =>
  let head : EndpointSlotHead := ⟨ar, mr, hr, p.1, tH⟩
  ebindC (bindC (proveLoopT C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
      (outSlotD (lr := lr) U hbij C s) before.owner.sourceSeal.prepared .outC (OutcV.bga p.1).1 (OutcV.bga p.1).2.1
      (OutcV.bga p.1).2.2 C.output.lay.ns 0 (slotStart head before.owner.pairs before.joint.census) c3) c3 fun x _ =>
        ret (liftI (liftLocal "joint OUT-C owned slot failed") x)) c3 fun sr c4 =>
  bindC (vStLoopT C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel (OutcV.bga p.1).1 (OutcV.bga p.1).2.1
      (OutcV.bga p.1).2.2 [] 0 sr.1.1 {} [] tH sr.2 c4) c4 fun fnat c5 =>
  match (match fnat with
    | .ok r => (.ok (p.1, r) : Except String (List Fp2 × List SlotRec × Acc × List (Lane × TermClaim) × Tr))
    | .error e => .error e) with
  | .error e => ret (.error e)
  | .ok native =>
  match readSlots sr.1.2 native.2 with
  | .error e => ret (.error e)
  | .ok r =>
  bindC (openMAHT lo U hbij C.stageTag 8 C.output.lay.ns s.output.m lvM (outShape C) (outShape C) s.output.a
      (s.output.h p.1) lvA lvH (geoA C.output) (geoH C.output) C.output.lay.logN lr' q C.output.lay.aRows
      C.output.lay.hRows ar hr mr C.output.lay.nFunctionals true C.output.lay.logupSumClaim r cL cA c c2 c5) c5
    fun fop _ =>
  match fop with
  | .error e => ret (.error e)
  | .ok (opened, mahI) =>
  ret (if (!r.acc.claims.inp.isEmpty) = true then .error "unexpected legacy OUT-C input boundary claim" else
    .ok ((⟨none, opened.core head sr.1.1, []⟩, r.pairs, r.census, opened.afterH),
      ⟨c, lvA, cA, lvM, cM, c1, c2, lvH, cH, sr.2, mahI⟩))

/-- **`outcStageT` forgets to `QLOutC.outcStageOC`**, with no premise. -/
theorem fgt_outcStageT (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (before : WireRun.RunState Committed) (cL c : ℕ) :
    fgt (Except.map Prod.fst) (outcStageT lo U hbij C s lr' q before cL c) =
      outcStageOC lo U hbij C s lr' q before := by
  unfold outcStageT outcStageOC
  refine b1out_fgt_bC _ c _ (toOC_ofOC _) fun lvA cA => ?_
  refine b1out_fgt_bC _ cA _ (toOC_ofOC _) fun lvM cM => ?_
  refine b1out_fgt_bC _ cM _ (toOC_ofOC _) fun t1 c1 => ?_
  refine b1out_fgt_bC _ c1 _ (toOC_ofOC _) fun p c2 => ?_
  dsimp only
  by_cases hb : outcAlphaBad p.1 = true
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  rw [ite_eq_right hb, ite_eq_right hb]
  refine b1out_fgt_bC _ c2 _ (toOC_ofOC _) fun lvH cH => ?_
  refine b1out_fgt_bC _ cH _ (toOC_ofOC _) fun tH c3 => ?_
  refine fgt_ebindC _ c3 _ _ _ (fgt_bindC_liftI _ c3 _ _ (fgt_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ c3)) fun sr c4 => ?_
  unfold ebind
  rw [b1_oc_bind_assoc]
  refine b1out_fgt_bC _ c4 _ (toOC_vStLoopT _ _ _ _ _ _ _ _ _ _ _ _ sr.2 c4) fun fnat c5 => ?_
  rcases fnat with e | native
  · rfl
  dsimp only [OC.bind]
  rcases readSlots sr.1.2 native with e | r
  · rfl
  dsimp only [OC.bind]
  have hfm := fgt_openMAHT lo U hbij C.stageTag 8 C.output.lay.ns s.output.m lvM (outShape C) (outShape C) s.output.a
      (s.output.h p.1) lvA lvH (geoA C.output) (geoH C.output) C.output.lay.logN lr' q C.output.lay.aRows
      C.output.lay.hRows ((readRoot lvA).getD zeroDig) ((readRoot lvH).getD zeroDig) ((readRoot lvM).getD zeroDig)
      C.output.lay.nFunctionals true C.output.lay.logupSumClaim r cL cA c c2 c5
  unfold fgt at hfm
  rw [← hfm, b1_oc_bind_assoc]
  refine fgt_bindC_eq _ c5 _ fun fop _ => ?_
  rcases fop with e | ⟨opened, mahI⟩
  · rfl
  · dsimp only; split_ifs <;> rfl

/-- **Honesty of `outcStageT`** at every oracle. -/
theorem honest_outcStageT (Gr : QB L → Dig) (C : NativeConfig) (s : NativeSample) (lr' q : ℕ)
    (before : WireRun.RunState Committed) (cL c : ℕ) (log : List (QB L)) (hc : log.length = c) (hSv : 8 = C.output.lay.ns)
    (hlogN : (outShape C).logN = C.output.lay.logN) (hdepth : (outShape C).depth = C.output.lay.logN + lr')
    (hq : (outShape C).checks = q)
    (hrowsA : s.output.a.rows.length = C.output.lay.aRows)
    (hrowsH : ∀ ch, (s.output.h ch).rows.length = C.output.lay.hRows)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries Gr (colLeafOC lo C.stageTag ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).cols i)
        ((mTab C.output.lay.ns (cosetPt (rootFp 12)) s.output.m).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ (outShape C).depth,
      (OC.queries Gr (colLeafOC lo C.stageTag (s.output.a.cols i) (s.output.a.salts i))).length = cL)
    (hHLC : ∀ ch, ∀ i < 2 ^ (outShape C).depth,
      (OC.queries Gr (colLeafOC lo C.stageTag ((s.output.h ch).cols i) ((s.output.h ch).salts i))).length = cL)
    (h64 : 64 ≤ L) :
    Honest Gr (outcStageT lo U hbij C s lr' q before cL c) log := by
  unfold outcStageT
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
  dsimp only
  by_cases hb : outcAlphaBad p.1 = true
  · rw [ite_eq_left hb]; trivial
  rw [ite_eq_right hb]
  refine honest_bindC_ofOC Gr _ c2 _ log2 fun lvH cH logH hlvH hcH hlogH => ?_
  have hlogH_len : logH.length = cH := by rw [hlogH, List.length_append, hlog2_len, hcH]
  refine honest_bindC_ofOC Gr _ cH _ logH fun tH c3 log3 _ hc3 hlog3 => ?_
  have hlog3_len : log3.length = c3 := by rw [hlog3, List.length_append, hlogH_len, hc3]
  refine b1out_honest_bind Gr _ c3 _ log3 ?_ fun r3 c4 log4 hr3 hc4 hlog4 => ?_
  · refine b1out_honest_bind Gr _ c3 _ log3 (honest_proveLoopT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlog3_len)
      fun _ _ _ _ _ _ => trivial
  cases r3 with
  | error e => trivial
  | ok sr =>
      dsimp only
      have hsr : (bindC (proveLoopT C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel (outSlotD (lr := lr) U hbij C s)
          before.owner.sourceSeal.prepared .outC (OutcV.bga p.1).1 (OutcV.bga p.1).2.1 (OutcV.bga p.1).2.2
          C.output.lay.ns 0 (slotStart ⟨(readRoot lvA).getD zeroDig, (readRoot lvM).getD zeroDig,
            (readRoot lvH).getD zeroDig, p.1, tH⟩ before.owner.pairs before.joint.census) c3) c3 fun x _ =>
          ret (liftI (liftLocal "joint OUT-C owned slot failed") x)).run Gr = .ok sr := hr3.symm
      rw [run_bindC] at hsr
      obtain ⟨⟨slots, st'⟩, hpl, hok_sr⟩ := liftI_ok (liftLocal "joint OUT-C owned slot failed")
        (fun _ _ h => by cases h) _ sr hsr
      have hsr1 : sr.1 = (slots, st') := by unfold liftLocal at hok_sr; exact (Except.ok.inj hok_sr).symm
      have hlog4_eq : log4 = log3 ++ rlog Gr (proveLoopT C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel
          (outSlotD (lr := lr) U hbij C s) before.owner.sourceSeal.prepared .outC (OutcV.bga p.1).1 (OutcV.bga p.1).2.1
          (OutcV.bga p.1).2.2 C.output.lay.ns 0 (slotStart ⟨(readRoot lvA).getD zeroDig, (readRoot lvM).getD zeroDig,
            (readRoot lvH).getD zeroDig, p.1, tH⟩ before.owner.pairs before.joint.census) c3) := by
        rw [hlog4, rlog_bindC, b1_rlog_ret, List.append_nil]
      have hslots := proveLoopT_some Gr C.output.bp _ _ _ _ _ _ _ _ _ 0 _ _ slots st' sr.2 hpl log3 hlog3_len
      have hlog4_len : log4.length = c4 := by rw [hlog4, List.length_append, hlog3_len, hc4]
      refine b1out_honest_bind Gr _ c4 _ log4 ?_ fun fnat c5 log5 _ hc5 hlog5 => ?_
      · rw [hsr1, hlog4_eq]
        exact honest_vStLoopT Gr C.output.bp _ _ _ _ _ [] 0 slots {} [] tH sr.2 c4 _ hslots.1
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
      refine b1out_honest_bind Gr _ c5 _ log5 ?_ fun fop _ _ _ _ _ => by rcases fop with e | ⟨opened, mahI⟩ <;> trivial
      rw [hlvM, hlvA, hlvH]
      exact honest_openMAHT lo U hbij Gr C.stageTag 8 C.output.lay.ns s.output.m (outShape C) (outShape C) s.output.a
        (s.output.h p.1) (geoA C.output) (geoH C.output) C.output.lay.logN lr' q C.output.lay.aRows C.output.lay.hRows _ _ _
        C.output.lay.nFunctionals true C.output.lay.logupSumClaim r cL cA c c2 c5 log5 hlog5_len hSv
        hlogN hdepth hq hrowsA rfl hlogN hdepth hq (hrowsH p.1) rfl hMaskLC hALC (hHLC p.1) h64
        (fun x qv hx => b1_get_pfx (hpfx_M2.trans hpfx_25) (by rw [hlogM, b1_getElem?_off _ _ _ _ hlogA_len]; exact hx))
        (fun x qv hx => b1_get_pfx (hpfx_A2.trans hpfx_25) (by rw [hlogA, b1_getElem?_off _ _ _ _ hc]; exact hx))
        (fun x qv hx => b1_get_pfx hpfx_H5 (by rw [hlogH, b1_getElem?_off _ _ _ _ hlog2_len]; exact hx))

end Stage

/-! ## 2. Non-vacuity: `OutCI` witness + `outcAlphaBad` refusal failure control -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := OutCI
  premises i := i.offA = 0 ∧ i.offM = 1
  honestAccepts i := i.offA < i.offM ∧ outcAlphaBad [Fp2.zero, u8Entry Fp2.zero 0] = true

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨{ (default : OutCI) with offA := 0, offM := 1 }, ⟨rfl, rfl⟩, by decide, ncOutcAlpha_bad⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1OutCStage
