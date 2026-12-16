/-
Explicit public mask-functional terms from the original accepted slot loop.
The recurrence keeps all draws and ordinary terms, erasing only private values.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEpReads
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Code

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify
open ZK60.HonestClassify (SlotData slotN)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskTerms (maskAccData maskCursorData)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDr loopHist loopDf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotCPos slotRhoFull)

abbrev CodeTerm := List (ℕ × List Fp2)

/-- Main functionals emitted by the original slot accumulator. -/
def mainTerms (P : BlockParams) (c : ℕ → Fp2) (rho : ℕ → List Fp2) (s : ℕ) : List CodeTerm :=
  let nd := slotShape P s
  let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (c s))
  let ev := [(s,Cfs.evalWeights (rho s) nd.2.2)]
  match P.kind s with
  | .standalone => [[(s,sw)],ev]
  | _ => [ev]

/-- Hosted functional emitted by the original accumulator. Its coefficient
reads the earlier slot challenge, exactly as the original cs.getD does. -/
def maskHostTerms (P : BlockParams) (c : ℕ → Fp2) (df : ℕ → SlotDef) (s : ℕ) : Option CodeTerm :=
  let nd := slotShape P s
  let sw := (Cfs.sumWeights (nd.1 + nd.2.1) nd.2.2).map (fun w => w.mul (c s))
  match P.kind s with
  | .host => some ((s,sw) :: (df s).hosted.map fun hk =>
      (hk.1,(Cfs.sumWeights ((slotShape P hk.1).1 + (slotShape P hk.1).2.1) (slotShape P hk.1).2.2).map
        (fun w => w.mul (hk.2.mul (if hk.1 < s then c hk.1 else Fp2.zero)).neg)))
  | _ => none

/-- Explicit public metadata after a prefix; no fold of private proof data. -/
def maskPrefixData (P : BlockParams) (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef) (n : ℕ) :
    List Fp2 × List CodeTerm × List CodeTerm :=
  ((List.range n).map c,(List.range n).flatMap (mainTerms P c rho),(List.range n).filterMap (maskHostTerms P c df))

theorem maskPrefixData_zero (P : BlockParams) (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef) :
    maskPrefixData P c rho df 0 = ([],[],[]) := rfl

/-- Exact lookup of every preceding slot challenge, including out-of-range
indices; no hosted-list well-formedness premise is hidden here. -/
theorem prefix_cs_getD (c : ℕ → Fp2) (n k : ℕ) :
    ((List.range n).map c).getD k Fp2.zero = if k < n then c k else Fp2.zero := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hk : k < n
  · rw [List.getElem?_range hk,Option.map_some,Option.getD_some,ite_eq_left hk]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk),Option.map_none,Option.getD_none,ite_eq_right hk]

/-- One original slotAcc is exactly one public-prefix extension. -/
theorem slotAcc_prefix (P : BlockParams) (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef)
    (n : ℕ) (a : Acc) (ha : maskAccData a = maskPrefixData P c rho df n) :
    maskAccData (slotAcc P n a (df n) (c n) Fp2.zero Fp2.zero (rho n) []) = maskPrefixData P c rho df (n + 1) := by
  have hc : a.cs = (List.range n).map c := congrArg Prod.fst ha
  have hf : a.fs.map Block.MaskFunctional.terms = (List.range n).flatMap (mainTerms P c rho) := congrArg (fun d => d.2.1) ha
  have hh : a.hostFs.map Block.MaskFunctional.terms = (List.range n).filterMap (maskHostTerms P c df) := congrArg (fun d => d.2.2) ha
  have hhost : (df n).hosted.map (fun hk =>
      (hk.1,(Cfs.sumWeights ((slotShape P hk.1).1 + (slotShape P hk.1).2.1) (slotShape P hk.1).2.2).map
        (fun w => w.mul (hk.2.mul (a.cs.getD hk.1 Fp2.zero)).neg))) =
    (df n).hosted.map (fun hk =>
      (hk.1,(Cfs.sumWeights ((slotShape P hk.1).1 + (slotShape P hk.1).2.1) (slotShape P hk.1).2.2).map
        (fun w => w.mul (hk.2.mul (if hk.1 < n then c hk.1 else Fp2.zero)).neg))) := by
    apply List.map_congr_left
    intro hk _
    rw [hc,prefix_cs_getD]
  cases hk : P.kind n <;>
    simp only [maskAccData,slotAcc,maskPrefixData,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,mainTerms,maskHostTerms,hk]
  all_goals rw [hf,hh]
  all_goals first | rw [hhost] | skip
  all_goals rw [hc]
  all_goals simp only [List.append_assoc,List.singleton_append]

/-- Changing only the endpoint log does not change mask-functional data. -/
theorem slotAcc_mask_atLog (P : BlockParams) (e n : ℕ) (a : Acc) (df : SlotDef) (c : Fp2) (rho : List Fp2) :
    maskAccData (slotAcc (atLog P e) n a df c Fp2.zero Fp2.zero rho []) =
      maskAccData (slotAcc P n a df c Fp2.zero Fp2.zero rho []) := rfl

/-- Prefix positions also split at their last step. -/
theorem slotsLen_succ_last (P : BlockParams) : ∀ s n,
    slotsFixedLen P s (n + 1) = slotsFixedLen P s n + slotFixedLen P (s + n)
  | s,0 => by simp only [slotsFixedLen,Nat.add_zero,Nat.zero_add]
  | s,n + 1 => by
    rw [ZkSD2Def.slotsFixedLen_succ P s (n + 1),ZkSD2Def.slotsFixedLen_succ P s n,
      slotsLen_succ_last P (s + 1) n]
    simp only [Nat.add_assoc,Nat.succ_add,Nat.add_succ]

/-- The public history also extends by its last actual define draw. -/
theorem loopDr_succ_last (P : BlockParams) (u : ℕ → Dig) (base n : ℕ) :
    loopDr P u base 0 (n + 1) = loopDr P u base 0 n ++ [slotDr P u (base + slotsFixedLen P 0 n) n] := by
  unfold loopDr
  rw [List.range_succ,List.map_append,List.map_cons,List.map_nil]
  simp only [Nat.zero_add]

/-- Public CFS challenges at their exact original step positions. -/
def codeCs (P : BlockParams) (u : ℕ → Dig) (base n : ℕ) : Fp2 :=
  challengeFp2Of (u (slotCPos P (base + slotsFixedLen P 0 n) n))

/-- Public sumcheck challenges at their exact original step positions. -/
def codeRhos (P : BlockParams) (u : ℕ → Dig) (base n : ℕ) : List Fp2 :=
  slotRhoFull P u (base + slotsFixedLen P 0 n) n

/-- The SAME existing D2 answer-derived definition, not a replacement. -/
def codeDfs (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2) (base n : ℕ) : SlotDef :=
  loopDf P elog u beta gamma alpha [] base 0 n


/-- One original successful step realizes the next explicit public prefix.
Both public history and functionals are derived from the same execution. -/
theorem owned_step_code {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base s : ℕ) (active : Bool) (cur : SlotCursor)
    (out : SlotProof × SlotCursor)
    (hd0 : cur.recs.map SlotRec.draws = loopDr P u base 0 s)
    (hm0 : maskAccData cur.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
      (codeDfs P elog u beta gamma alpha base) s)
    (hs : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H u
      (base + slotsFixedLen P 0 s)).1 = some out) :
    out.2.recs.map SlotRec.draws = loopDr P u base 0 (s + 1) ∧
    maskAccData out.2.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
      (codeDfs P elog u beta gamma alpha base) (s + 1) := by
  obtain ⟨df,hd,hm⟩ := SolB1DMaskTerms.owned_step_mask_data hL P elog sel D prepared stage beta gamma alpha
    s active cur H u (base + slotsFixedLen P 0 s) out hs
  have hh : histOf beta gamma alpha cur.recs = loopHist P u beta gamma alpha [] base 0 s := by
    change Hist.mk _ _ _ (cur.recs.map SlotRec.draws) = _
    rw [hd0]
    rfl
  change (atLog P (elog s)).define s (histOf beta gamma alpha cur.recs)
    (slotDr P u (base + slotsFixedLen P 0 s) s) = .ok df at hd
  rw [hh] at hd
  have hd' : ZkSD2Def.DefOk P elog u beta gamma alpha [] base 0 s :=
    ⟨df,by simpa only [Nat.zero_add] using hd⟩
  have hchosen := ZkSD2Def.loopDf_spec hd'
  simp only [Nat.zero_add] at hchosen
  have hdf : df = codeDfs P elog u beta gamma alpha base s := Except.ok.inj (hd.symm.trans hchosen)
  have hdr := congrArg Prod.fst hm
  have hac := congrArg Prod.snd hm
  change out.2.recs.map SlotRec.draws = cur.recs.map SlotRec.draws ++ [slotDr P u (base + slotsFixedLen P 0 s) s] at hdr
  change maskAccData out.2.acc = maskAccData (slotAcc (atLog P (elog s)) s cur.acc df (codeCs P u base s)
    Fp2.zero Fp2.zero (codeRhos P u base s) []) at hac
  rw [hd0,← loopDr_succ_last] at hdr
  rw [hdf,slotAcc_mask_atLog] at hac
  exact ⟨hdr,hac.trans (slotAcc_prefix P (codeCs P u base) (codeRhos P u base)
    (codeDfs P elog u beta gamma alpha base) s cur.acc hm0)⟩

/-- Propagation through the ORIGINAL recursive loop, at exact prefix
positions. No private-data fold or ordinary-oracle execution is compared. -/
theorem owned_loop_code {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) :
    ∀ n s active cur sps last,
      cur.recs.map SlotRec.draws = loopDr P u base 0 s →
      maskAccData cur.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
        (codeDfs P elog u beta gamma alpha base) s →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H u
        (base + slotsFixedLen P 0 s)).1 = some (sps,last) →
      maskAccData last.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base)
        (codeDfs P elog u beta gamma alpha base) (s + n)
  | 0,s,active,cur,sps,last,_,hm,h => by
    change (if active then some ([],cur) else none) = some (sps,last) at h
    cases active with
    | false => cases h
    | true => cases Option.some.inj h; simpa only [Nat.add_zero] using hm
  | n + 1,s,active,cur,sps,last,hd,hm,h => by
    obtain ⟨sp,next,tail,hs,ht⟩ := SolB1DMaskTerms.owned_loop_mask_cons hL P elog sel D prepared stage beta gamma alpha
      n active s cur H u (base + slotsFixedLen P 0 s) sps last h
    have hn := owned_step_code hL P elog sel D prepared stage beta gamma alpha H u base s active cur (sp,next) hd hm hs
    have hpos : base + slotsFixedLen P 0 (s + 1) = base + slotsFixedLen P 0 s + slotFixedLen P s := by
      rw [slotsLen_succ_last]
      simp only [Nat.zero_add,Nat.add_assoc]
    have ht' : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n true (s + 1) next).res H u
        (base + slotsFixedLen P 0 (s + 1))).1 = some (tail,last) := by
      rw [hpos]
      exact ht
    have hf := owned_loop_code hL P elog sel D prepared stage beta gamma alpha H u base n (s + 1) true next tail last hn.1 hn.2 ht'
    simpa only [Nat.add_succ,Nat.succ_add] using hf

/-- An original loop starting at the native empty cursor has the explicit
public code functional terms, for any slot count and selected-lane schedule. -/
theorem original_mask_code {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base n : ℕ) (active : Bool) (cur : SlotCursor)
    (sps : List SlotProof) (last : SlotCursor)
    (hd : cur.recs.map SlotRec.draws = []) (hm : maskAccData cur.acc = ([],[],[]))
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active 0 cur).res H u base).1 = some (sps,last)) :
    maskAccData last.acc = maskPrefixData P (codeCs P u base) (codeRhos P u base) (codeDfs P elog u beta gamma alpha base) n := by
  simpa only [Nat.zero_add] using owned_loop_code hL P elog sel D prepared stage beta gamma alpha H u base n 0 active cur sps last hd hm h


/-- Explicit public functional list; private output values are zeroed
because native M public data reads the ordinary terms only. -/
def maskCodeFs (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2) (base n : ℕ) : List Block.MaskFunctional :=
  let d := maskPrefixData P (codeCs P u base) (codeRhos P u base) (codeDfs P elog u beta gamma alpha base) n
  (d.2.1 ++ d.2.2).map fun ts => ⟨ts,Fp2.zero⟩

/-- Exact ordinary-term normalization of the explicit public list. -/
theorem maskCodeFs_terms (P : BlockParams) (elog : ℕ → ℕ) (u : ℕ → Dig) (beta gamma alpha : Fp2) (base n : ℕ) :
    (maskCodeFs P elog u beta gamma alpha base n).map Block.MaskFunctional.terms =
      let d := maskPrefixData P (codeCs P u base) (codeRhos P u base) (codeDfs P elog u beta gamma alpha base) n
      d.2.1 ++ d.2.2 := by
  simp only [maskCodeFs,List.map_map]
  exact List.map_id _

/-- Ordinary term equality implies the native public weights' termsK
identity without any equality of private functional values. -/
theorem code_termsK_congr (a b : List Block.MaskFunctional)
    (h : a.map Block.MaskFunctional.terms = b.map Block.MaskFunctional.terms) :
    a.map ZkSD2Fun.termsK = b.map ZkSD2Fun.termsK := by
  have hm := congrArg (List.map (fun ts : CodeTerm => ts.map (fun t => (t.1,t.2.map (Fp2.toK shdP_U))))) h
  unfold ZkSD2Fun.termsK
  simpa only [List.map_map,Function.comp_def] using hm

/-- Every original accepted slot loop supplies the full public M term
identity, including all hosted functionals and their exact ordering. -/
theorem original_mask_terms {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base n : ℕ) (active : Bool) (cur : SlotCursor)
    (sps : List SlotProof) (last : SlotCursor)
    (hd : cur.recs.map SlotRec.draws = []) (hm : maskAccData cur.acc = ([],[],[]))
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active 0 cur).res H u base).1 = some (sps,last)) :
    (last.acc.fs ++ last.acc.hostFs).map Block.MaskFunctional.terms =
      (maskCodeFs P elog u beta gamma alpha base n).map Block.MaskFunctional.terms := by
  have hx := original_mask_code hL P elog sel D prepared stage beta gamma alpha H u base n active cur sps last hd hm h
  have he := congrArg (fun x => x.2.1 ++ x.2.2) hx
  rw [maskCodeFs_terms]
  simpa only [maskAccData,List.map_append] using he

/-- The original accepted loop's complete public M record equals the
explicit code-functional record; no hfs/P/w premise is added. -/
theorem original_mask_public {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (u : ℕ → Dig) (base n : ℕ) (active : Bool) (cur : SlotCursor)
    (sps : List SlotProof) (last : SlotCursor)
    (hd : cur.recs.map SlotRec.draws = []) (hm : maskAccData cur.acc = ([],[],[]))
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active 0 cur).res H u base).1 = some (sps,last))
    (seg : Fin 28) (theta : Fp2) (rs : List Fp2) (idx : Fin 256 → Fin 4096) :
    ZkSD2Pub.mPub256 seg (last.acc.fs ++ last.acc.hostFs) theta rs idx =
      ZkSD2Pub.mPub256 seg (maskCodeFs P elog u beta gamma alpha base n) theta rs idx :=
  ZkSD2Fun.mPub256_congr_terms seg _ _
    (code_termsK_congr _ _ (original_mask_terms hL P elog sel D prepared stage beta gamma alpha H u base n active cur sps last hd hm h)) theta rs idx

open NativeWiring (NativeConfig NativeSample)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InStageCuts OutStageCuts InPrefixOk OutPrefixOk)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (incSlotBase outcSlotBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0)
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Native input prefix terms at the exact original public loop base. -/
theorem input_prefix_code {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (cs : JFullSaltedCoins rJ tJ rB tB) (smp : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C smp active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    let P := C.input.bp (incCtx C.input.pub c.am.2.2.1)
    let elog := incElog C.input.pub C.input.geo.bLogN
    let b := incSlotBase (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH) base
    (cur.acc.fs ++ cur.acc.hostFs).map Block.MaskFunctional.terms =
      (maskCodeFs P elog u Fp2.zero Fp2.zero Fp2.zero b 4).map Block.MaskFunctional.terms := by
  intro P elog b
  have hl := SolB1DMaskTerms.input_mask_loop hL C hStg cs smp active before H u base c hp sps cur hs
  exact original_mask_terms hL P elog _ _ _ _ _ _ _ H u b 4 _ _ sps cur rfl rfl hl

/-- Native output prefix terms retain both host contributions and their
actual earlier-slot challenge coefficients. -/
theorem output_prefix_code {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (cs : JFullSaltedCoins rJ tJ rB tB) (smp : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (u : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C smp active before H u base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    let P := C.output.bp
    let elog := fun _ => P.endpointLogN
    let b := outcSlotBase (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) (.inl .outH) base
    (cur.acc.fs ++ cur.acc.hostFs).map Block.MaskFunctional.terms =
      (maskCodeFs P elog u (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2 b 8).map Block.MaskFunctional.terms := by
  intro P elog b
  have hl := SolB1DMaskTerms.output_mask_loop hL C hStg cs smp active before H u base c hp sps cur hs
  exact original_mask_terms hL P elog _ _ _ _ _ _ _ H u b 8 _ _ sps cur rfl rfl hl


/-- A native index range is the public finite slot list with values read. -/
theorem code_finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    simp

/-- Exact code-specification terms at standalone segments. Geometry and
challenge identities are pointwise public data; no fs equality is assumed. -/
theorem standalone_spec_terms (seg : Fin 28) (nu : ShdHostCoeffs shdP_K) (P : BlockParams)
    (c : ℕ → Fp2) (rho : ℕ → List Fp2) (df : ℕ → SlotDef)
    (cc : Fin (shdSegNS seg) → Fp2) (rr : Fin (shdSegNS seg) → List Fp2)
    (hkind : ∀ t : Fin (shdSegNS seg), shdSegKind seg t = .standalone)
    (hstand : ∀ t : Fin (shdSegNS seg), P.kind t.val = .standalone)
    (hshape : ∀ t : Fin (shdSegNS seg),
      (slotShape P t.val).1 + (slotShape P t.val).2.1 = (shdP_L2Spec seg).n t + 1 ∧
        (slotShape P t.val).2.2 = (shdP_L2Spec seg).d t)
    (hc : ∀ t : Fin (shdSegNS seg), c t.val = cc t)
    (hr : ∀ t : Fin (shdSegNS seg), rho t.val = rr t) :
    let d := maskPrefixData P c rho df (shdSegNS seg)
    d.2.1 ++ d.2.2 = ZkSD2Code.specTerms seg nu cc rr := by
  change (List.range (shdSegNS seg)).flatMap (mainTerms P c rho) ++
    (List.range (shdSegNS seg)).filterMap (maskHostTerms P c df) = _
  unfold ZkSD2Code.specTerms
  rw [← code_finRange_vals (shdSegNS seg)]
  simp only [List.flatMap_map,List.filterMap_map,Function.comp_def]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro t _
    simp only [mainTerms,hstand t,ZkSD2Code.specBP_kind,hkind t,ZkSD2Code.specBP_slotShape,Nat.add_zero]
    rw [(hshape t).1,(hshape t).2,hc t,hr t]
  · apply List.filterMap_congr
    intro t _
    simp only [maskHostTerms,hstand t,ZkSD2Code.specBP_kind,hkind t]

/-- Endpoint-log casts preserve the complete original sumcheck draw list. -/
theorem slot_rhos_atLog (P : BlockParams) (e : ℕ) (u : ℕ → Dig) (base t : ℕ) :
    slotRhoFull (atLog P e) u base t = slotRhoFull P u base t := rfl

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incBp incEl incB0)

variable {Hdr PB Theta : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Theta R) (vd : ℕ)

/-- Native input CFS draws agree with D2's exact segment reader. -/
theorem input_code_cs (u : ℕ → Dig) (t : Fin (shdSegNS ⟨0,by decide⟩)) :
    codeCs (incBp cfg vd u) u incB0 t.val = ZkSD2Rd.segCs u ⟨0,by decide⟩ t := by
  have hs : StgSame (incBp cfg vd u) jIncP0 := B1StageRunIn.shieldConfigR_inc_stgSame _ _
  change challengeFp2Of (u (incB0 + slotsFixedLen (incBp cfg vd u) 0 t.val + (incBp cfg vd u).draws t.val + 1)) =
    challengeFp2Of (u (incB0 + slotsFixedLen jIncP0 0 t.val + jIncP0.draws t.val + 1))
  rw [slotsFixedLen_of_stgSame hs,hs.1]

/-- Native input sumcheck draws agree with D2's exact segment reader. -/
theorem input_code_rhos (u : ℕ → Dig) (t : Fin (shdSegNS ⟨0,by decide⟩)) :
    codeRhos (incBp cfg vd u) u incB0 t.val = ZkSD2Rd.segRhos u ⟨0,by decide⟩ t :=
  (slot_rhos_atLog (incBp cfg vd u) (incEl cfg vd t.val) u _ _).symm.trans
    (SolB1DEpReads.input_rhos_seg R cfg vd u t)

/-- The explicit native input code functionals are EXACT D2 specFs terms,
not only equal-length or equal across two private runs. -/
theorem input_code_spec (u : ℕ → Dig) (nu : ShdHostCoeffs shdP_K) :
    (maskCodeFs (incBp cfg vd u) (incEl cfg vd) u Fp2.zero Fp2.zero Fp2.zero incB0 4).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs ⟨0,by decide⟩ nu (ZkSD2Rd.segCs u ⟨0,by decide⟩)
        (ZkSD2Rd.segRhos u ⟨0,by decide⟩)).map Block.MaskFunctional.terms := by
  rw [maskCodeFs_terms,ZkSD2Code.specFs_terms]
  apply standalone_spec_terms ⟨0,by decide⟩ nu (incBp cfg vd u)
    (codeCs (incBp cfg vd u) u incB0) (codeRhos (incBp cfg vd u) u incB0)
    (codeDfs (incBp cfg vd u) (incEl cfg vd) u Fp2.zero Fp2.zero Fp2.zero incB0)
    (ZkSD2Rd.segCs u ⟨0,by decide⟩) (ZkSD2Rd.segRhos u ⟨0,by decide⟩)
    ZkSD2IncF.seg0_kind
  · intro t
    fin_cases t <;> rfl
  · intro t
    have hs : StgSame (incBp cfg vd u) jIncP0 := B1StageRunIn.shieldConfigR_inc_stgSame _ _
    rw [stg_slotShape hs]
    refine ⟨ZkSD2Rd.segP_slotN ⟨0,by decide⟩ t,?_⟩
    fin_cases t <;> decide
  · exact input_code_cs cfg vd u
  · exact input_code_rhos cfg vd u


/-- The original bounded sampler is the same ordered getD/mod index reader
used by D2, including repeated columns. -/
theorem sample_mod_getD {k N : ℕ} (l : List ℕ) (hlen : l.length = k)
    (hlt : ∀ j ∈ l, j < N) (q : Fin k) :
    (SolB1DFixedDraws.sample l hlen hlt q).val = l.getD q.val 0 % N := by
  have hq : q.val < l.length := by rw [hlen]; exact q.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hq,Option.getD_some]
  rw [Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hq))]
  rfl

/-- All raw native mask indices are exactly the D2 segment indices;
there is no nodup/count conversion or ignored sample coordinate. -/
theorem mask_indices_segment (u : ℕ → Dig) (seg : Fin 28) :
    SolB1DMProof.maskIndices u (ZkSD2Rd.segMaskBase seg) (shdSegNS seg) = ZkSD2Rd.segIdx u seg := by
  have hsq : sqOf u (SolB1DMProof.maskSampleBase (ZkSD2Rd.segMaskBase seg) (shdSegNS seg)) = ZkSD2Rd.segSq u seg := by
    unfold sqOf SolB1DMProof.maskSampleBase ZkSD2Rd.segSq
    apply List.map_congr_left
    intro j _
    congr 1
  funext q
  apply Fin.ext
  have hget := sample_mod_getD (idxsOf 12 u (SolB1DMProof.maskSampleBase (ZkSD2Rd.segMaskBase seg) (shdSegNS seg)))
    (idxsOf_length 12 u _) (idxsOf_lt 12 u _) q
  change (SolB1DMProof.maskIndices u (ZkSD2Rd.segMaskBase seg) (shdSegNS seg) q).val = _ at hget
  exact hget.trans (by rw [idxsOf,hsq]; rfl)

/-- Exact full native public-M record at D2's named draw readers. -/
theorem mask_public_segment (seg : Fin 28) (fs : List Block.MaskFunctional) (u : ℕ → Dig) :
    SolB1DMProof.maskPub256 seg fs u (ZkSD2Rd.segMaskBase seg) =
      ZkSD2Pub.mPub256 seg fs (ZkSD2Rd.segTheta u seg) (ZkSD2Rd.segRs u seg) (ZkSD2Rd.segIdx u seg) := by
  have hr : SolB1DFixedDraws.fpVec u (ZkSD2Rd.segMaskBase seg + 1 + 1) (2 * shdSegNS seg + 2) =
      ZkSD2Rd.segRs u seg := by
    unfold SolB1DFixedDraws.fpVec ZkSD2Rd.segRs
    apply List.map_congr_left
    intro j _
    congr 1
  rw [SolB1DEndReaders.mask_public_eq,hr,mask_indices_segment]
  rfl

open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf mkStartState jInBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts jInOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders (readerReference readerReference_ok readerReference_verdict)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)

variable {L : ℕ} (hL : 2 ^ 20 ≤ L) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
  (dBase : ShieldSample.Draws) (hx0 : Nonempty (JAdmInput R)) (v : Fin Schedule.jZKShape.pts → Dig)
  (ha : jAccepts L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 rJ tJ rB tB v)
  (hc : Nonempty (ShieldProtocolBridge.AdmissibleFor R vd))

/-- The actual public reference input functionals equal D2 specFs, with
all membership, head, geometry and slot-position premises discharged. -/
theorem reference_input_spec (nu : ShdHostCoeffs shdP_K) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    (r.inCur.acc.fs ++ r.inCur.acc.hostFs).map Block.MaskFunctional.terms =
      (ZkSD2Code.specFs ⟨0,by decide⟩ nu (ZkSD2Rd.segCs (extend v) ⟨0,by decide⟩)
        (ZkSD2Rd.segRhos (extend v) ⟨0,by decide⟩)).map Block.MaskFunctional.terms := by
  intro r
  have he := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  let C := shieldConfigR lrV2 (dInstStatic cfg (verdictOf r.input))
  let smp := dSampleStatic R hR hW hIn hOut cfg dBase r.input r.coins
  let hd := headAt hL cfg hdom hsh r.coins smp (verdictOf r.input) (fun _ => zeroDig) (extend v)
  let st := mkStartState smp hd.header hd.source
  obtain ⟨si,hsi⟩ := he.2.2.2.1
  have hi := input_prefix_code hL C (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf r.input)))
    r.coins smp true st (fun _ => zeroDig) (extend v) jInBase r.ends.input he.2.1 si r.inCur hsi
  have hh := (SolB1DEpReads.reference_heads hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).1
  have hv := readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hC : C = ZkSD2IncF.incCfg cfg vd := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hn : maskCodeFs (C.input.bp (incCtx C.input.pub r.ends.input.am.2.2.1))
      (incElog C.input.pub C.input.geo.bLogN) (extend v) Fp2.zero Fp2.zero Fp2.zero incB0 4 =
      maskCodeFs (incBp cfg vd (extend v)) (incEl cfg vd) (extend v) Fp2.zero Fp2.zero Fp2.zero incB0 4 := by
    rw [hC,hh]
  exact hi.trans ((congrArg (List.map Block.MaskFunctional.terms) hn).trans (input_code_spec cfg vd (extend v) nu))

/-- The actual reference native input M public data is D2's complete
public record, including every weight, pad, row coefficient and sample. -/
theorem reference_input_public (nu : ShdHostCoeffs shdP_K) :
    let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
    SolB1DMProof.maskPub256 ⟨0,by decide⟩ (r.inCur.acc.fs ++ r.inCur.acc.hostFs) (extend v) jInOpenBase =
      (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨0,by decide⟩ nu).P := by
  intro r
  have hterms := reference_input_spec cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hc nu
  have hm := ZkSD2Fun.mPub256_congr_terms ⟨0,by decide⟩ _ _ (code_termsK_congr _ _ hterms)
    (ZkSD2Rd.segTheta (extend v) ⟨0,by decide⟩) (ZkSD2Rd.segRs (extend v) ⟨0,by decide⟩)
    (ZkSD2Rd.segIdx (extend v) ⟨0,by decide⟩)
  exact (mask_public_segment ⟨0,by decide⟩ _ (extend v)).trans hm


/-- At every evaluated admissible input and original native coin, the
actual input mask public record is D2's existing public specification.
The reference input, metadata and code-term correspondence are internal. -/
theorem actual_input_public (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) (nu : ShdHostCoeffs shdP_K) :
    let ci := SolB1DTotalReaders.runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e
    SolB1DMProof.maskPub256 ⟨0,by decide⟩ (ci.acc.fs ++ ci.acc.hostFs) (extend v) jInOpenBase =
      (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨0,by decide⟩ nu).P := by
  intro ci
  let hc : Nonempty (ShieldProtocolBridge.AdmissibleFor R vd) := ⟨y⟩
  let r := readerReference hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hr := readerReference_ok hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc
  have hv : verdictOf (SolB1DGlobalParts.asAdm y) = verdictOf r.input :=
    (SolB1DGlobalParts.verdict_asAdm y).trans (readerReference_verdict hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v vd ha hc).symm
  have hcur := SolB1DMaskTerms.ends_mask_cursor_data hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) r.input hv cs r.coins (fun _ => zeroDig) (extend v) e r.ends he hr
  have ht := SolB1DMaskTerms.cursor_mask_terms hcur.1
  have hm := ZkSD2Fun.mPub256_congr_terms ⟨0,by decide⟩ _ _ (code_termsK_congr _ _ ht)
    (ZkSD2Rd.segTheta (extend v) ⟨0,by decide⟩) (ZkSD2Rd.segRs (extend v) ⟨0,by decide⟩)
    (ZkSD2Rd.segIdx (extend v) ⟨0,by decide⟩)
  have hp := reference_input_public cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha hc nu
  exact (mask_public_segment ⟨0,by decide⟩ _ (extend v)).trans
    (hm.trans ((mask_public_segment ⟨0,by decide⟩ _ (extend v)).symm.trans hp))


/-- The complete native input M auxiliary view uses D2's exact public
record at the original mask coins, not only matching individual weights. -/
theorem actual_input_nativeView (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) (nu : ShdHostCoeffs shdP_K) :
    let ci := SolB1DTotalReaders.runInputCursor hL R hR hW hIn hOut cfg hdom hsh dBase v vd y cs e
    let c := cs.1.2 ⟨0,by decide⟩
    SolB1DMProof.nativeMaskView ⟨0,by decide⟩ c (ci.acc.fs ++ ci.acc.hostFs) (extend v) jInOpenBase =
      Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨0,by decide⟩ nu).P
        (by norm_num) (segMaskW ⟨0,by decide⟩ c.1.1) c.1.2 := by
  intro ci c
  have hp := actual_input_public cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y cs e he nu
  exact congrArg (fun P : Hiding.MOpenPub GF 512 4 256 256 =>
    Hiding.mOpenView (7 : GF) P (by norm_num) (segMaskW ⟨0,by decide⟩ c.1.1) c.1.2) hp

/-- The ORIGINAL full input mask opening is reconstructed with D2's
public record and the original mask coins, salts and cached paths. -/
theorem actual_input_mask_opening (y : ShieldProtocolBridge.AdmissibleFor R vd)
    (cs : JFullSaltedCoins rJ tJ rB tB) (e : SolB1DGlobalParts.Ends)
    (he : SolB1DGlobalParts.EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase
      (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e) (nu : ShdHostCoeffs shdP_K) :
    let c := cs.1.2 ⟨0,by decide⟩
    e.inOpen.maskProof = SolB1DMProof.openMask256 4 (ZkSD2Rd.segIdx (extend v) ⟨0,by decide⟩)
      (levelsOfV (extend v) 12 (jInBase + 4 + B1TowerSuffix.treePtLen (.inl .inA)))
      (Hiding.mOpenView (7 : GF) (ZkSD2Rd.pubOfAcc L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 v ha ⟨0,by decide⟩ nu).P
        (by norm_num) (segMaskW ⟨0,by decide⟩ c.1.1) c.1.2) c.2 := by
  intro c
  have hm := (SolB1DMProof.ends_native_masks hL R hR hW hIn hOut cfg hdom hsh dBase
    (SolB1DGlobalParts.asAdm y) cs (fun _ => zeroDig) (extend v) e he).1
  have hv := actual_input_nativeView cfg vd hL hR hW hIn hOut hdom hsh dBase hx0 v ha y cs e he nu
  dsimp only [SolB1DTotalReaders.runInputCursor] at hv
  have hi : SolB1DMProof.maskIndices (extend v) jInOpenBase 4 = ZkSD2Rd.segIdx (extend v) ⟨0,by decide⟩ :=
    mask_indices_segment (extend v) ⟨0,by decide⟩
  rw [hv,hi] at hm
  exact hm

/-- Native input geometry for the public code fixture. -/
def codeMaskNVP : BlockParams := ZkSD2Code.specBP ⟨0,by decide⟩
def codeMaskNVDef : SlotDef := ⟨[],fun _ => Fp2.zero,[]⟩
def codeMaskNVAcc (value : Fp2) : Acc :=
  slotAcc codeMaskNVP 0 {} codeMaskNVDef Fp2.one value value [] []

theorem code_mask_nv_prefix : maskAccData (codeMaskNVAcc Fp2.zero) =
    maskPrefixData codeMaskNVP (fun _ => Fp2.one) (fun _ => []) (fun _ => codeMaskNVDef) 1 :=
  slotAcc_prefix codeMaskNVP (fun _ => Fp2.one) (fun _ => []) (fun _ => codeMaskNVDef) 0 {} rfl

/-- The original slotAcc changes its private values while preserving the
new explicit public metadata. -/
theorem code_mask_nv_private : maskAccData (codeMaskNVAcc Fp2.one) = maskAccData (codeMaskNVAcc Fp2.zero) :=
  SolB1DMaskTerms.slotAcc_mask_congr codeMaskNVP 0 {} {} codeMaskNVDef codeMaskNVDef Fp2.one
    Fp2.one Fp2.zero Fp2.one Fp2.zero [] [] [] rfl rfl

theorem code_mask_nv_values : (codeMaskNVAcc Fp2.one).fs ≠ (codeMaskNVAcc Fp2.zero).fs := by
  intro h
  have hh := congrArg (fun fs : List Block.MaskFunctional => (fs.headD ⟨[],Fp2.zero⟩).value) h
  change Fp2.one = Fp2.zero at hh
  exact (by decide : Fp2.one ≠ Fp2.zero) hh

def codeMaskNVFs : List Block.MaskFunctional :=
  maskCodeFs codeMaskNVP (fun _ => 0) (fun _ => zeroDig) Fp2.zero Fp2.zero Fp2.zero 0 1

def codeMaskNVBad : List Block.MaskFunctional :=
  codeMaskNVFs.map fun f => {f with terms := f.terms.map fun t => (t.1 + 1,t.2)}

/-- Same-length functionals with a shifted slot index fail the required
ordinary-term identity, even though all private output values are zero. -/
theorem code_mask_nv_refuses : codeMaskNVBad.length = codeMaskNVFs.length ∧
    codeMaskNVBad.map Block.MaskFunctional.terms ≠ codeMaskNVFs.map Block.MaskFunctional.terms := by
  refine ⟨by simp only [codeMaskNVBad,List.length_map],?_⟩
  intro h
  have hh := congrArg (fun ts : List CodeTerm => ((ts.headD []).headD (0,[])).1) h
  change (1 : ℕ) = 0 at hh
  exact (by decide : (1 : ℕ) ≠ 0) hh

/-- Component fixture at native input geometry, with actual slotAcc value
variation and a rejected same-length slot-index mutation. The final
production witness still needs its actual honest-sample instance. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := maskAccData (codeMaskNVAcc Fp2.zero) =
      maskPrefixData codeMaskNVP (fun _ => Fp2.one) (fun _ => []) (fun _ => codeMaskNVDef) 1 ∧
      (codeMaskNVAcc Fp2.one).fs ≠ (codeMaskNVAcc Fp2.zero).fs
  honestAccepts _ := maskAccData (codeMaskNVAcc Fp2.one) = maskAccData (codeMaskNVAcc Fp2.zero) ∧
    codeMaskNVBad.length = codeMaskNVFs.length ∧
    codeMaskNVBad.map Block.MaskFunctional.terms ≠ codeMaskNVFs.map Block.MaskFunctional.terms

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨code_mask_nv_prefix,code_mask_nv_values⟩,code_mask_nv_private,code_mask_nv_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DMaskCode
