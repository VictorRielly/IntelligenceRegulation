/-
Route (b1), D110: tagged twins for endpoint stage slot verification (`vStSlotT`, `vStLoopT`), PCS open/verify
(`pcsProveT`, `pcsStoredT`, `pcsAtT`), and the endpoint `openM_A_H` phase (`openMAHT`).

* `vStSlotT` / `vStLoopT` (twins of `QLStSlots.jcStSlotStepOC` / `jcStSlotsLoopOC`): re-ask the prover's slot loop
  using `B1Slot.slotSpine`/`slotTerm` and `B1SlotLoop.SlotsOk`.
* `pcsProveT` / `pcsStoredT`: re-asks `checkOpeningOC` / `checkTokenEpOC`'s `rhosOC` draw block at `cChk..cEnd` and
  asks the remaining PCS opener queries (`absorbVecsOC`, `jcAbOC`, `jcChIdxOC`) fresh, yielding a contiguous `pvPQ`
  transcript block at `cChk..cFinal`.
* `pcsAtT`: re-asks `pvPQ` at `cChk..cFinal` and the stored table tree at `off`, adding zero fresh points.
* `openMAHT` (twin of `QLOpenAH.openMAHOC`): combines mask prove/verify, A check/open/verify, and H check/open/verify,
  returning `OpenMAHI` offsets for the final receipt verifier's re-run.

Fixture: `vStLoopT` on the empty slot list asks nothing and returns `.ok`; failure control: `pcsStoredT` with
`depth < logN` refuses with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1SlotLoop
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1Block
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1EpReask
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLStSlots
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLOpenAH

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab pGroups combVec ofMO ofOZ toMO_ofMO toOZ_ofOZ)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcSlotB)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind queries_ret)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC readRoot readPath colLeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC rhosOC absorbVecsOC pcsProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskFieldOC maskVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC openingChallengesOC pcsVerifyOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC openMAHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcJStSlotStepX jcStSlotStepOC jcStSlotsLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCAuth (b1QBInhabited)
open ZK60.Lib.SegmentRun.JPrivacy.B1Block (b1_get_pfx)
open ZK60.Lib.SegmentRun.JPrivacy.B1Later (b1_getElem?_off b1_rlog_ret)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (mColsPs maskVerifyOC_reaskOk mvPQ)
open ZK60.Lib.SegmentRun.JPrivacy.B1EpReask (maskProveOC_queries maskProveOC_cols_ok pcsColsPs pcsVerifyOC_reaskOk
  pvPQ pcsProveOC_queries pcsProveOC_cols_ok openingChallengesOC_ok_queries groupZclaims_sum_eq_length
  openingGroupsAt_sum_eq_length)
open ZK60.Lib.SegmentRun.JPrivacy.B1Slot (SlotI exOk tagIf toOC_tagIf run_tagIf vFirst vFirst_prefix slotSpine
  slotTerm reaskOk_blk b1sl_blk_ext b1sl_bind_ok b1sl_ret_bind b1sl_run_ret jcSlotStepX_ok honest_bindC_ofOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1SlotLoop (SlotsOk slotsOk_mono)

private theorem b1om_toOC_bC {Q D α β : Type} {A : OC Q D α} {K : α → OC Q D β} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, toOC (k a m) = K a) :
    toOC (bindC t c k) = A.bind K := by
  rw [toOC_bindC_eq (G := K) t c k hk, ht]

private theorem b1om_fgt_bC {Q D α β γ : Type} {f : β → γ} {A : OC Q D α} {K : α → OC Q D γ} (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (ht : toOC t = A) (hk : ∀ a m, fgt f (k a m) = K a) :
    fgt f (bindC t c k) = A.bind K := by
  rw [fgt_bindC_eq t c k hk, ht]

private theorem b1om_honest_bind {Q D α β : Type} [Inhabited Q] (H : Q → D) (t : TOC Q D α) (c : ℕ)
    (k : α → ℕ → TOC Q D β) (log : List Q) (ht : Honest H t log)
    (hk : ∀ a m l, a = t.run H → m = c + (rlog H t).length → l = log ++ rlog H t → Honest H (k a m) l) :
    Honest H (bindC t c k) log :=
  (honest_bindC H t c k log).mpr ⟨ht, hk _ _ _ rfl rfl rfl⟩

/-! ## 1. Endpoint stage slot verifier twin (`QLStSlots.jcStSlotsLoopOC`) -/

section StSlots

variable {L : ℕ}

/-- **One stage verifier slot's twin** (`QLStSlots.jcStSlotStepOC`). -/
def vStSlotT (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr)
    (i : SlotI) (c : ℕ) : TOC (QB L) Dig (Except String (SlotRec × Acc × List (Lane × TermClaim) × Tr)) :=
  bindC (reaskL ((List.range (jcSlotB P s)).map (i.1 + ·)) (vFirst P s hist sp acc t)) c fun r c1 =>
  bindC (tagIf (exOk r.2.2.1) i.2 (jcAbOC r.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes))) c1 fun t6 _ =>
    ret (jcJStSlotStepX P sel s hist sp acc r.1 (challengeFp2Of r.2.1.1, r.2.1.2) r.2.2 t6)

theorem toOC_vStSlotT (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (t : Tr) (i : SlotI) (c : ℕ) :
    toOC (vStSlotT (L := L) P sel s hist sp acc t i c) = jcStSlotStepOC P sel s hist sp acc t := by
  unfold vStSlotT
  rw [toOC_bindC_eq (G := fun r => (jcAbOC r.2.2.2 labPbTerm (sp.terms.flatMap Fp2.toBytes)).bind fun t6 =>
      .ret (jcJStSlotStepX P sel s hist sp acc r.1 (challengeFp2Of r.2.1.1, r.2.1.2) r.2.2 t6)) _ c _
    (fun r c1 => by
      rw [toOC_bindC_eq (G := fun t6 =>
        .ret (jcJStSlotStepX P sel s hist sp acc r.1 (challengeFp2Of r.2.1.1, r.2.1.2) r.2.2 t6)) _ c1 _
        (fun _ _ => rfl), toOC_tagIf]), toOC_reaskL]
  unfold vFirst jcStSlotStepOC
  simp only [b1_oc_bind_assoc, b1sl_ret_bind]

theorem honest_vStSlotT (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ) (log : List (QB L))
    (hS : ∀ j < (OC.queries G (slotSpine (L := L) (P.draws s) s sp t)).length,
      log[i.1 + j]? = (OC.queries G (slotSpine (L := L) (P.draws s) s sp t))[j]?)
    (hT : ∀ j < (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G))).length,
      log[i.2 + j]? = (OC.queries G (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G)))[j]?) :
    Honest G (vStSlotT P sel s hist sp acc t i c) log := by
  have hp := vFirst_prefix G P s hist sp acc t
  unfold vStSlotT
  rw [honest_bindC]
  refine ⟨honest_reaskL G _ _ _ (reaskOk_blk G _ _ _ _ _ hp.1 hS), ?_⟩
  rw [honest_bindC, run_reaskL]
  refine ⟨?_, trivial⟩
  unfold tagIf
  split
  · rename_i hok
    obtain ⟨_, ht⟩ := hp.2 hok
    refine honest_reaskL G _ _ _ ?_
    have hb := reaskOk_blk G (jcAbOC (L := L) ((vFirst P s hist sp acc t).run G).2.2.2 labPbTerm
      (sp.terms.flatMap Fp2.toBytes)) _ (log ++ rlog G (reaskL ((List.range (jcSlotB P s)).map (i.1 + ·))
        (vFirst P s hist sp acc t))) i.2 1 (by rw [ht]; exact List.prefix_refl _)
      (b1sl_blk_ext _ _ _ _ hT)
    simpa using hb
  · exact honest_ofOC G _ _

theorem jcJStSlotStepX_ok (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc)
    (dr : List Fp2 × Tr) (ct : Fp2 × Tr) (sv : Except ScErr (Fp2 × List Fp2) × Tr) (t6 : Tr)
    (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jcJStSlotStepX P sel s hist sp acc dr ct sv t6 = .ok y) : y.2.2.2 = t6 ∧ exOk sv.1 = true := by
  unfold jcJStSlotStepX at h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨⟨r, acc', t'⟩, hst, h⟩ := b1sl_bind_ok h
  obtain ⟨_, -, h⟩ := b1sl_bind_ok h
  obtain ⟨⟨cl, recs⟩, -, h⟩ := b1sl_bind_ok h
  cases h
  exact jcSlotStepX_ok P s hist sp acc dr ct sv t6 _ hst

theorem vStSlotT_ok (G : QB L → Dig) (P : BlockParams) (sel : Option Lane) (s : ℕ) (hist : Hist) (sp : SlotProof)
    (acc : Acc) (t : Tr) (i : SlotI) (c : ℕ) (y : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : (vStSlotT (L := L) P sel s hist sp acc t i c).run G = .ok y) :
    y.2.2.2 = (slotTerm (L := L) sp ((slotSpine (L := L) (P.draws s) s sp t).run G)).run G := by
  unfold vStSlotT at h
  rw [run_bindC, run_reaskL, run_bindC, run_tagIf, b1sl_run_ret] at h
  obtain ⟨h1, h2⟩ := jcJStSlotStepX_ok _ _ _ _ _ _ _ _ _ _ y h
  obtain ⟨_, ht⟩ := (vFirst_prefix G P s hist sp acc t).2 h2
  rw [h1, ← ht]
  rfl

/-- **The stage verifier slot loop's twin** (`QLStSlots.jcStSlotsLoopOC`). -/
def vStLoopT (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    List SlotRec → ℕ → List SlotProof → Acc → List (Lane × TermClaim) → Tr → List SlotI → ℕ →
      TOC (QB L) Dig (Except String (List SlotRec × Acc × List (Lane × TermClaim) × Tr))
  | recs, _, [], acc, ios, t, _, _ => ret (.ok (recs, acc, ios, t))
  | recs, s, sp :: sps, acc, ios, t, is, c =>
      bindC (vStSlotT (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t (is.headD (0, 0)) c) c fun x c' =>
        match x with
        | .error e => ret (.error e)
        | .ok (r, acc', new, t') =>
            vStLoopT P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t' is.tail c'

theorem toOC_vStLoopT (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI) (c : ℕ),
      toOC (vStLoopT (L := L) P elog selOf b g a recs s sps acc ios t is c) =
        jcStSlotsLoopOC P elog selOf b g a recs s sps acc ios t
  | _, _, [], _, _, _, _, _ => rfl
  | recs, s, sp :: sps, acc, ios, t, is, c => by
      rw [vStLoopT, jcStSlotsLoopOC]
      rw [toOC_bindC_eq (G := fun x => match x with
        | .error e => .ret (.error e)
        | .ok (r, acc', new, t') => jcStSlotsLoopOC P elog selOf b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t')
        _ c _ (fun x c' => by
          rcases x with e | ⟨r, acc', new, t'⟩
          · rfl
          · exact toOC_vStLoopT P elog selOf b g a _ _ sps _ _ t' is.tail c'), toOC_vStSlotT]
      rfl

theorem honest_vStLoopT (G : QB L → Dig) (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr)
      (is : List SlotI) (c : ℕ) (log : List (QB L)),
      SlotsOk G log P.draws s t sps is →
      Honest G (vStLoopT P elog selOf b g a recs s sps acc ios t is c) log
  | _, _, [], _, _, _, _, _, _, _ => trivial
  | _, _, _ :: _, _, _, _, [], _, _, h => (h : False).elim
  | recs, s, sp :: sps, acc, ios, t, i :: is, c, log, ⟨h1, h2, h3⟩ => by
      rw [vStLoopT, honest_bindC]
      have hdraws : (atLog P (elog s)).draws s = P.draws s := rfl
      refine ⟨honest_vStSlotT G (atLog P (elog s)) (selOf s) s _ sp acc t i c log (hdraws ▸ h1) (hdraws ▸ h2), ?_⟩
      rcases hx : (vStSlotT (L := L) (atLog P (elog s)) (selOf s) s (histOf b g a recs) sp acc t
          ((i :: is).headD (0, 0)) c).run G with e | ⟨r, acc', new, t'⟩
      · trivial
      · have ht := vStSlotT_ok G (atLog P (elog s)) (selOf s) s _ sp acc t i c _ hx
        rw [hdraws] at ht
        dsimp only at ht ⊢
        rw [ht]
        exact honest_vStLoopT G P elog selOf b g a _ _ sps _ _ _ is _ _ (slotsOk_mono G log _ P.draws _ _ sps is h3)

end StSlots

/-! ## 2. PCS opener and verifier twins (`pcsProveT`, `pcsStoredT`, `pcsAtT`) -/

section Pcs

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-- **The PCS opener twin**: re-asks `rhosOC` from the `checkOpeningOC` / `checkTokenEpOC` block `cChk..cEnd`, then
asks the vector absorbs, proximity absorb, and index draws fresh. -/
def pcsProveT (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List Exec.ZClaim) (t : Tr)
    (cChk cEnd c : ℕ) : TOC (QB L) Dig (Exec.OpeningZk × Tr) :=
  bindC (reaskL ((List.range (cEnd - cChk)).map (cChk + ·)) (rhosOC T.rows.length (pGroups prm T claims) t)) c
    fun rh c1 =>
  bindC (ofOC (absorbVecsOC ((rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).take
      (pGroups prm T claims).length) rh.2.2)) c1 fun t1 c2 =>
  bindC (ofOC (jcAbOC t1 pcsProxLabel (((rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).getD
      (pGroups prm T claims).length []).flatMap Fp2.toBytes))) c2 fun t2 c3 =>
  bindC (ofOC (jcChIdxOC t2 prm.nQ prm.nn)) c3 fun io _ =>
    ret (⟨(rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).take (pGroups prm T claims).length,
      (rh.1.map fun rho => combVec (prm.n + prm.qPad) rho T.rows).getD (pGroups prm T claims).length [],
      (io.getD ([], t2)).1.map fun j => (j, T.cols j, T.salts j, readPath zeroDig lv j)⟩, (io.getD ([], t2)).2)

theorem toOC_pcsProveT (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List Exec.ZClaim) (t : Tr)
    (cChk cEnd c : ℕ) :
    toOC (pcsProveT (L := L) lv prm T claims t cChk cEnd c) = pcsProveOC lv prm T claims t := by
  unfold pcsProveT pcsProveOC
  refine b1om_toOC_bC _ c _ (toOC_reaskL _ _) fun rh c1 => ?_
  refine b1om_toOC_bC _ c1 _ (toOC_ofOC _) fun t1 c2 => ?_
  refine b1om_toOC_bC _ c2 _ (toOC_ofOC _) fun t2 c3 => ?_
  refine b1om_toOC_bC _ c3 _ (toOC_ofOC _) fun io _ => rfl

theorem honest_pcsProveT (G : QB L → Dig) (lv : List (Array Dig)) (prm : PcsPrm) (T : Table) (claims : List Exec.ZClaim)
    (t : Tr) (cChk cEnd c : ℕ) (log : List (QB L))
    (hrho : cEnd - cChk = (OC.queries G (rhosOC T.rows.length (pGroups prm T claims) t)).length)
    (hseg : ∀ i < (OC.queries G (rhosOC T.rows.length (pGroups prm T claims) t)).length,
      log[cChk + i]? = (OC.queries G (rhosOC T.rows.length (pGroups prm T claims) t))[i]?) :
    Honest G (pcsProveT lv prm T claims t cChk cEnd c) log := by
  unfold pcsProveT
  rw [honest_bindC]
  refine ⟨honest_reaskL G _ _ _ ?_, ?_⟩
  · rw [hrho]
    exact reaskOk_blk G _ _ log cChk _ (List.prefix_refl _) hseg
  · rw [honest_bindC]; refine ⟨honest_ofOC G _ _, ?_⟩
    rw [honest_bindC]; refine ⟨honest_ofOC G _ _, ?_⟩
    rw [honest_bindC]; exact ⟨honest_ofOC G _ _, trivial⟩

/-- **The stored PCS opener twin** (`QLOpenAH.pcsStoredOC`). -/
def pcsStoredT (lv : List (Array Dig)) (g : CommitShape) (table : Table) (root : Dig) (cs : List Block.ZClaim)
    (t : Tr) (cChk cEnd c : ℕ) : TOC (QB L) Dig (Except String Block.OpeningZk) :=
  if g.depth < g.logN then ret (.error "endpoint table root or rate differs")
  else if (readRoot lv).getD zeroDig ≠ root then ret (.error "endpoint table root or rate differs")
  else bindC (pcsProveT lv ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ table (cs.map toZClaim) t cChk cEnd c) c
    fun r _ => ret (.ok (ofOZ r.1))

theorem toOC_pcsStoredT (lv : List (Array Dig)) (g : CommitShape) (table : Table) (root : Dig) (cs : List Block.ZClaim)
    (t : Tr) (cChk cEnd c : ℕ) :
    toOC (pcsStoredT (L := L) lv g table root cs t cChk cEnd c) = pcsStoredOC lv g table root cs t := by
  unfold pcsStoredT pcsStoredOC
  split_ifs
  · rfl
  · rfl
  · rw [toOC_bindC_eq (G := fun r => OC.ret (.ok (ofOZ r.1))) _ c _ (fun _ _ => rfl), toOC_pcsProveT]

/-- The PCS verifier re-ask list: contiguous transcript block `cChk..cFinal`, then the stored tree's columns. -/
def pcsList (cL depth off : ℕ) (lv : List (Array Dig)) (cChk cFinal : ℕ) (o : Block.OpeningZk) : List ℕ :=
  (List.range (cFinal - cChk)).map (cChk + ·) ++ pcsColsPs cL depth off lv (toOZ o).columns

/-- **The PCS verifier twin** (`QLEpV.pcsAtOC`), re-asking `cChk..cFinal` and the stored tree at `off`. -/
def pcsAtT (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk)
    (t : Tr) (cL depth off : ℕ) (lv : List (Array Dig)) (cChk cFinal c : ℕ) : TOC (QB L) Dig (Except String Tr) :=
  bindC (reaskL (pcsList cL depth off lv cChk cFinal o)
      (pcsVerifyOC lo tag ⟨logN, 2 ^ lr', q, q⟩ (cosetPt (rootFp (logN + lr'))) (colEncLag (rootFp logN) (2 ^ logN) q)
        root rows logN (cl.map toZClaim) (toOZ o) t)) c fun e _ =>
    ret (mapErr (pcsErrMsg o (groupZclaims (cl.map toZClaim) rows logN).length (logN + lr')) e)

theorem toOC_pcsAtT (tag : MTag) (logN lr' q : ℕ) (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (o : Block.OpeningZk)
    (t : Tr) (cL depth off : ℕ) (lv : List (Array Dig)) (cChk cFinal c : ℕ) :
    toOC (pcsAtT lo tag logN lr' q root rows cl o t cL depth off lv cChk cFinal c) =
      pcsAtOC lo tag logN lr' q root rows cl o t := by
  unfold pcsAtT pcsAtOC
  rw [toOC_bindC_eq (G := fun e => OC.ret (mapErr (pcsErrMsg o (groupZclaims (cl.map toZClaim) rows logN).length
    (logN + lr')) e)) _ c _ (fun _ _ => rfl), toOC_reaskL]

/-- **Honesty of `pcsAtT`** right after `checkOpeningOC` (`cChk..cEnd`) and `pcsStoredT` (`cEnd..cFinal`). -/
theorem honest_pcsAtT (G : QB L → Dig) (tag : MTag) (g : CommitShape) (T : Table) (logN lr' q : ℕ)
    (root : Dig) (rows : ℕ) (cl : List Block.ZClaim) (t : Tr) (cL off cChk cEnd cFinal c : ℕ) (log : List (QB L))
    (hlogN : g.logN = logN) (hdepth : g.depth = logN + lr') (hq : g.checks = q) (hrows : T.rows.length = rows)
    (hEnd : cEnd - cChk = (OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)).length)
    (hFin : cFinal = cEnd + (rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
      ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd)).length)
    (hseg1 : ∀ i < (OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)).length,
      log[cChk + i]? = (OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t))[i]?)
    (hseg2 : ∀ i < (rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
      ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd)).length,
      log[cEnd + i]? = (rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
      ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd))[i]?)
    (hc : ∀ i < 2 ^ g.depth, (OC.queries G (colLeafOC lo tag (T.cols i) (T.salts i))).length = cL) (h64 : 64 ≤ L)
    (hlogT : ∀ x qv, (OC.queries G (tableTreeOC lo tag g.depth T))[x]? = some qv → log[off + x]? = some qv)
    (hcChk_le : cChk ≤ cEnd) :
    Honest G (pcsAtT lo tag logN lr' q root rows cl
      (ofOZ ((pcsProveT ((tableTreeOC lo tag g.depth T).run G)
        ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd).run G).1)
      t cL g.depth off ((tableTreeOC lo tag g.depth T).run G) cChk cFinal c) log := by
  have hprm : (⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ : PcsPrm) = ⟨logN, 2 ^ lr', q, q⟩ := by
    rw [hlogN, hdepth, hq, Nat.add_sub_cancel_left]
  have hnn : (⟨logN, 2 ^ lr', q, q⟩ : PcsPrm).nn = 2 ^ g.depth := by
    show 2 ^ logN * 2 ^ lr' = 2 ^ g.depth
    rw [← pow_add, hdepth]
  have hrun_eq : (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
        ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd).run G =
      (pcsProveOC ((tableTreeOC lo tag g.depth T).run G) ⟨logN, 2 ^ lr', q, q⟩ T (cl.map toZClaim) t).run G := by
    rw [← toOC_run, toOC_pcsProveT, hprm]
  set prm : PcsPrm := ⟨logN, 2 ^ lr', q, q⟩
  set op := ((pcsProveOC ((tableTreeOC lo tag g.depth T).run G) prm T (cl.map toZClaim) t).run G).1
  have hrlog_eq : rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
        ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd) =
      OC.queries G (absorbVecsOC op.groupVecs ((rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t).run G).2.2) ++
        (OC.queries G (jcAbOC ((absorbVecsOC op.groupVecs ((rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t).run G).2.2).run G)
          pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)) ++
        OC.queries G (jcChIdxOC ((jcAbOC ((absorbVecsOC op.groupVecs ((rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t).run G).2.2).run G)
          pcsProxLabel (op.proxVec.flatMap Fp2.toBytes)).run G) prm.nQ prm.nn)) := by
    rw [hprm]
    unfold pcsProveT op pcsProveOC pGroups
    dsimp only [prm]
    rw [hrows]
    have hrl0 : rlog G (reaskL ((List.range (cEnd - cChk)).map (cChk + ·))
        (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)) = [] := by
      refine rlog_reaskL_of_le G _ _ ?_
      rw [List.length_map, List.length_range, hEnd]
    simp only [rlog_bindC, hrl0, rlog_ofOC, b1_rlog_ret, run_reaskL, run_ofOC, OC.run_bind, OC.run,
      List.nil_append, List.append_nil]
  have hpv : pvPQ G prm rows (cl.map toZClaim) op t =
      OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t) ++
        rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
          ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd) := by
    rw [hrlog_eq]
    rfl
  unfold pcsAtT
  rw [honest_bindC]
  refine ⟨honest_reaskL G _ _ _ ?_, trivial⟩
  unfold pcsList
  rw [hrun_eq, toOZ_ofOZ]
  have hlen : cFinal - cChk = (pvPQ G prm rows (cl.map toZClaim) op t).length := by
    rw [hpv, List.length_append, hFin]
    omega
  rw [hlen]
  refine pcsVerifyOC_reaskOk lo G tag g.depth T prm _ _ root rows logN (cl.map toZClaim) op t cChk log
    (fun i hi => ?_) cL hc h64 off hlogT
    (pcsProveOC_cols_ok lo G tag g.depth T prm hnn (cl.map toZClaim) t)
  rw [hpv] at hi ⊢
  by_cases hlt : i < (OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)).length
  · rw [List.getElem?_append_left hlt]
    exact hseg1 i hlt
  · have hj : i - (OC.queries G (rhosOC rows (groupZclaims (cl.map toZClaim) rows logN) t)).length <
        (rlog G (pcsProveT ((tableTreeOC lo tag g.depth T).run G)
          ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T (cl.map toZClaim) t cChk cEnd cEnd)).length := by
      rw [List.length_append] at hi; omega
    rw [List.getElem?_append_right (by omega), show cChk + i = cEnd + (i - (OC.queries G (rhosOC rows
      (groupZclaims (cl.map toZClaim) rows logN) t)).length) by omega]
    exact hseg2 _ hj

end Pcs

/-! ## 3. The `openM_A_H` twin (`openMAHT`) -/

section OpenMAH

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- Position information exported by `openMAHT` for the final receipt verifier's re-run. -/
structure OpenMAHI where
  cM1 : ℕ
  cM2 : ℕ
  cA1 : ℕ
  cA3 : ℕ
  cH1 : ℕ
  cH3 : ℕ
  deriving Inhabited

/-- **The `openM_A_H` twin** (`QLOpenAH.openMAHOC`). -/
noncomputable def openMAHT (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape)
    (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (cL offM offA offH c : ℕ) : TOC (QB L) Dig (Except String (Opened × OpenMAHI)) :=
  if (st.acc.fs ++ st.acc.hostFs).length ≠ nF then ret (.error "classifier stage functional count") else
  bindC (ofOC (maskProveOC U hbij (rootFp 9) (rootFp 12) lvM Tm ns ((st.acc.fs ++ st.acc.hostFs).map toMF) st.tr)) c
    fun mp cM2 =>
  bindC (bindC (reaskL ((List.range (cM2 - c)).map (c + ·) ++ mColsPs cL offM lvM (toMO (ofMO mp.1)).columns)
      (maskVerifyOC lo tag (rootFp 9) (rootFp 12) mroot Sv ((st.acc.fs ++ st.acc.hostFs).map toMF) (toMO (ofMO mp.1))
        st.tr)) cM2 fun e _ => ret (mapErr (mErrMsg (ofMO mp.1)) e)) cM2 fun fm cM3 =>
  match fm with
  | .error e => ret (.error e)
  | .ok afterM =>
  if (outStage && !st.acc.claims.out.isEmpty) = true then
    ret (.error "classifier stage OUT-C: output endpoint claim") else
  bindC (ofOC (checkOpeningOC oA logN st.acc.claims.a afterM)) cM3 fun ckA cA2 =>
  match ckA with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (pcsStoredT lvA gA TA aroot st.acc.claims.a afterM cM3 cA2 cA2) cA2 fun fa cA3 =>
  match fa with
  | .error e => ret (.error e)
  | .ok a =>
  bindC (pcsAtT lo tag logN lr' q aroot rowsA st.acc.claims.a a afterM cL gA.depth offA lvA cM3 cA3 cA3) cA3
    fun fA cA4 =>
  match fA with
  | .error e => ret (.error e)
  | .ok afterA =>
  bindC (ofOC (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) afterA)) cA4 fun ckH cH2 =>
  match ckH with
  | .error e => ret (.error e)
  | .ok _ =>
  bindC (pcsStoredT lvH gH TH hroot (st.acc.claims.h ++ [logup]) afterA cA4 cH2 cH2) cH2 fun fh cH3 =>
  match fh with
  | .error e => ret (.error e)
  | .ok h =>
  bindC (pcsAtT lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) h afterA cL gH.depth offH lvH cA4 cH3 cH3) cH3
    fun fH _ =>
  match fH with
  | .error e => ret (.error e)
  | .ok afterH =>
  ret (.ok (⟨ofMO mp.1, a, h, afterM, afterA, afterH⟩, ⟨c, cM2, cM3, cA3, cA4, cH3⟩))

/-- **`openMAHT` forgets to `QLOpenAH.openMAHOC`**, with no premise. -/
theorem fgt_openMAHT (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape)
    (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (cL offM offA offH c : ℕ) :
    fgt (Except.map Prod.fst) (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
        aroot hroot mroot nF outStage logup st cL offM offA offH c) =
      openMAHOC lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH aroot hroot mroot nF
        outStage logup st := by
  unfold openMAHT openMAHOC
  by_cases hnf : (st.acc.fs ++ st.acc.hostFs).length ≠ nF
  · rw [ite_eq_left hnf, ite_eq_left hnf]; rfl
  rw [ite_eq_right hnf, ite_eq_right hnf]
  refine b1om_fgt_bC _ c _ (toOC_ofOC _) fun mp cM2 => ?_
  unfold ebind
  refine b1om_fgt_bC _ cM2 _ (by
    unfold maskFieldOC
    rw [toOC_bindC_eq (G := fun e => OC.ret (mapErr (mErrMsg (ofMO mp.1)) e)) _ cM2 _ (fun _ _ => rfl),
      toOC_reaskL]) fun fm cM3 => ?_
  rcases fm with e | afterM
  · rfl
  dsimp only
  by_cases hout : (outStage && !st.acc.claims.out.isEmpty) = true
  · rw [ite_eq_left hout, ite_eq_left hout]; rfl
  rw [ite_eq_right hout, ite_eq_right hout]
  refine b1om_fgt_bC _ cM3 _ (toOC_ofOC _) fun ckA cA2 => ?_
  rcases ckA with e | u
  · rfl
  dsimp only
  refine b1om_fgt_bC _ cA2 _ (toOC_pcsStoredT _ _ _ _ _ _ _ _ _) fun fa cA3 => ?_
  rcases fa with e | a
  · rfl
  dsimp only
  refine b1om_fgt_bC _ cA3 _ (toOC_pcsAtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun fA cA4 => ?_
  rcases fA with e | afterA
  · rfl
  dsimp only
  refine b1om_fgt_bC _ cA4 _ (toOC_ofOC _) fun ckH cH2 => ?_
  rcases ckH with e | u
  · rfl
  dsimp only
  refine b1om_fgt_bC _ cH2 _ (toOC_pcsStoredT _ _ _ _ _ _ _ _ _) fun fh cH3 => ?_
  rcases fh with e | h
  · rfl
  dsimp only
  refine b1om_fgt_bC _ cH3 _ (toOC_pcsAtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun fH _ => ?_
  rcases fH with e | afterH <;> rfl

/-- **`checkOpeningOC` accepted implies its queries equal `rhosOC` queries.** -/
theorem checkOpeningOC_ok_queries (G : QB L → Dig) (g : OpenGeom) (logN : ℕ) (claims : List Block.ZClaim) (t : Tr)
    (hok : (checkOpeningOC (L := L) g logN claims t).run G = .ok ()) :
    OC.queries G (checkOpeningOC (L := L) g logN claims t) =
      OC.queries G (rhosOC (L := L) g.rows (groupZclaims (claims.map toZClaim) g.rows logN) t) := by
  unfold checkOpeningOC at hok ⊢
  rw [QLBase.ebind_run] at hok
  cases ha : auditClaims claims (2 ^ logN) g.rows g.siteRows g.sumRows g.prox with
  | error e => rw [ha] at hok; cases hok
  | ok u =>
      rw [ha] at hok
      rw [QLBase.ebind_queries]
      simp only [OC.run, queries_ret, List.nil_append, Except.bind] at hok ⊢
      rw [QLBase.ebind_run] at hok
      cases hg : openingGroupsAt claims logN with
      | error e => rw [hg] at hok; cases hok
      | ok groups =>
          rw [hg] at hok
          rw [QLBase.ebind_queries]
          simp only [OC.run, queries_ret, List.nil_append, Except.bind] at hok ⊢
          by_cases hlen : groups.length ≠ g.groups
          · rw [ite_eq_left hlen] at hok; cases hok
          · rw [ite_eq_right hlen] at hok ⊢
            have hsum1 := openingGroupsAt_sum_eq_length claims logN groups hg
            have hsum2 := groupZclaims_sum_eq_length (claims.map toZClaim) g.rows logN
            rw [List.length_map] at hsum2
            exact openingChallengesOC_ok_queries G (groups.map (·.2)) g.rows g.prox _ t (hsum1.trans hsum2.symm) hok

/-- **Honesty of `openMAHT`** given the stored `M`, `A`, `H` trees at offsets `offM`, `offA`, `offH`. -/
theorem honest_openMAHT (Gr : QB L → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (gA gH : CommitShape)
    (TA TH : Table) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (cL offM offA offH c : ℕ) (log : List (QB L)) (hc : log.length = c) (hSv : Sv = ns)
    (hlogNA : gA.logN = logN) (hdepthA : gA.depth = logN + lr') (hqA : gA.checks = q)
    (hrowsA : TA.rows.length = rowsA) (hoAr : oA.rows = rowsA)
    (hlogNH : gH.logN = logN) (hdepthH : gH.depth = logN + lr') (hqH : gH.checks = q)
    (hrowsH : TH.rows.length = rowsH) (hoHr : oH.rows = rowsH)
    (hMaskLC : ∀ i < 2 ^ 12,
      (OC.queries Gr (colLeafOC lo tag ((mTab ns (cosetPt (rootFp 12)) Tm).cols i)
        ((mTab ns (cosetPt (rootFp 12)) Tm).salts i))).length = cL)
    (hALC : ∀ i < 2 ^ gA.depth, (OC.queries Gr (colLeafOC lo tag (TA.cols i) (TA.salts i))).length = cL)
    (hHLC : ∀ i < 2 ^ gH.depth, (OC.queries Gr (colLeafOC lo tag (TH.cols i) (TH.salts i))).length = cL)
    (h64 : 64 ≤ L)
    (hlogM : ∀ x qv, (OC.queries Gr (tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)))[x]? = some qv →
      log[offM + x]? = some qv)
    (hlogA : ∀ x qv, (OC.queries Gr (tableTreeOC lo tag gA.depth TA))[x]? = some qv → log[offA + x]? = some qv)
    (hlogH : ∀ x qv, (OC.queries Gr (tableTreeOC lo tag gH.depth TH))[x]? = some qv → log[offH + x]? = some qv) :
    Honest Gr (openMAHT lo U hbij tag Sv ns Tm
      ((tableTreeOC lo tag 12 (mTab ns (cosetPt (rootFp 12)) Tm)).run Gr) gA gH TA TH
      ((tableTreeOC lo tag gA.depth TA).run Gr) ((tableTreeOC lo tag gH.depth TH).run Gr)
      oA oH logN lr' q rowsA rowsH aroot hroot mroot nF outStage logup st cL offM offA offH c) log := by
  subst hSv
  unfold openMAHT
  by_cases hnf : (st.acc.fs ++ st.acc.hostFs).length ≠ nF
  · rw [ite_eq_left hnf]; trivial
  rw [ite_eq_right hnf]
  set lvM := (tableTreeOC lo tag 12 (mTab Sv (cosetPt (rootFp 12)) Tm)).run Gr
  set lvA := (tableTreeOC lo tag gA.depth TA).run Gr
  set lvH := (tableTreeOC lo tag gH.depth TH).run Gr
  refine honest_bindC_ofOC Gr _ c _ log fun mp cM2 logM2 hmp hcM2 hlogM2 => ?_
  have hlogM2_len : logM2.length = cM2 := by rw [hlogM2, List.length_append, hc, hcM2]
  have hpfx_0M2 : log <+: logM2 := hlogM2 ▸ List.prefix_append _ _
  refine b1om_honest_bind Gr _ cM2 _ logM2 ?_ fun fm cM3 logM3 _ hcM3 hlogM3 => ?_
  · refine b1om_honest_bind Gr _ cM2 _ logM2 ?_ fun _ _ _ _ _ _ => trivial
    refine honest_reaskL Gr _ _ _ ?_
    rw [hcM2, hmp, toMO_ofMO, Nat.add_sub_cancel_left]
    have hmq := maskProveOC_queries U hbij Gr lvM Tm Sv ((st.acc.fs ++ st.acc.hostFs).map toMF) st.tr
    rw [hmq]
    refine maskVerifyOC_reaskOk lo Gr tag (mTab Sv (cosetPt (rootFp 12)) Tm) (rootFp 9) (rootFp 12) mroot Sv _ _
      st.tr c logM2 (fun i hi => ?_) cL hMaskLC h64 offM
      (fun x qv hx => b1_get_pfx hpfx_0M2 (hlogM x qv hx))
      (maskProveOC_cols_ok lo U hbij Gr tag Tm Sv _ st.tr)
    rw [← hmq] at hi ⊢
    rw [hlogM2, b1_getElem?_off _ _ _ _ hc]
  have hlogM3_len : logM3.length = cM3 := by rw [hlogM3, List.length_append, hlogM2_len, hcM3]
  have hpfx_0M3 : log <+: logM3 := hpfx_0M2.trans (hlogM3 ▸ List.prefix_append _ _)
  rcases fm with e | afterM
  · trivial
  dsimp only
  by_cases hout : (outStage && !st.acc.claims.out.isEmpty) = true
  · rw [ite_eq_left hout]; trivial
  rw [ite_eq_right hout]
  refine honest_bindC_ofOC Gr _ cM3 _ logM3 fun ckA cA2 logA2 hckA hcA2 hlogA2 => ?_
  have hlogA2_len : logA2.length = cA2 := by rw [hlogA2, List.length_append, hlogM3_len, hcA2]
  have hpfx_0A2 : log <+: logA2 := hpfx_0M3.trans (hlogA2 ▸ List.prefix_append _ _)
  rcases ckA with e | uA
  · trivial
  dsimp only
  have hckAq := checkOpeningOC_ok_queries Gr oA logN st.acc.claims.a afterM hckA.symm
  rw [hoAr] at hckAq
  have hpcsA_h : Honest Gr (pcsStoredT lvA gA TA aroot st.acc.claims.a afterM cM3 cA2 cA2) logA2 := by
    unfold pcsStoredT
    split_ifs
    · trivial
    · trivial
    · refine b1om_honest_bind Gr _ cA2 _ logA2 ?_ fun _ _ _ _ _ _ => trivial
      refine honest_pcsProveT Gr lvA _ TA (st.acc.claims.a.map toZClaim) afterM cM3 cA2 cA2 logA2 ?_ (fun i hi => ?_)
      · rw [hcA2, Nat.add_sub_cancel_left, hckAq, pGroups, hrowsA, hlogNA]
      · simp only [pGroups, hrowsA, hlogNA] at hi ⊢
        rw [hlogA2, b1_getElem?_off _ _ _ _ hlogM3_len, hckAq]
  refine b1om_honest_bind Gr _ cA2 _ logA2 hpcsA_h fun fa cA3 logA3 hfa hcA3 hlogA3 => ?_
  have hlogA3_len : logA3.length = cA3 := by rw [hlogA3, List.length_append, hlogA2_len, hcA3]
  have hpfx_0A3 : log <+: logA3 := hpfx_0A2.trans (hlogA3 ▸ List.prefix_append _ _)
  rcases fa with e | a
  · trivial
  dsimp only
  have hfa' := hfa.symm
  unfold pcsStoredT at hfa'
  split_ifs at hfa' with hgA1 hgA2
  · cases hfa'
  · cases hfa'
  rw [run_bindC, b1sl_run_ret] at hfa'
  cases hfa'
  have hrlogA_eq : rlog Gr (pcsStoredT lvA gA TA aroot st.acc.claims.a afterM cM3 cA2 cA2) =
      rlog Gr (pcsProveT lvA ⟨gA.logN, 2 ^ (gA.depth - gA.logN), gA.checks, gA.checks⟩ TA
        (st.acc.claims.a.map toZClaim) afterM cM3 cA2 cA2) := by
    unfold pcsStoredT
    rw [ite_eq_right hgA1, ite_eq_right hgA2, rlog_bindC, b1_rlog_ret, List.append_nil]
  refine b1om_honest_bind Gr _ cA3 _ logA3 ?_ fun fA cA4 logA4 _ hcA4 hlogA4 => ?_
  · exact honest_pcsAtT lo Gr tag gA TA logN lr' q aroot rowsA st.acc.claims.a afterM cL offA cM3 cA2 cA3 cA3
      logA3 hlogNA hdepthA hqA hrowsA (by rw [hcA2, Nat.add_sub_cancel_left, hckAq]) (by rw [hcA3, hrlogA_eq])
      (fun i hi => by
        have h1 : logA2[cM3 + i]? = (OC.queries Gr (rhosOC rowsA
            (groupZclaims (st.acc.claims.a.map toZClaim) rowsA logN) afterM))[i]? := by
          rw [hlogA2, b1_getElem?_off _ _ _ _ hlogM3_len, hckAq]
        rw [List.getElem?_eq_getElem hi] at h1 ⊢
        exact b1_get_pfx (hlogA3 ▸ List.prefix_append _ _) h1)
      (fun i hi => by
        rw [← hrlogA_eq] at hi ⊢
        rw [hlogA3, b1_getElem?_off _ _ _ _ hlogA2_len])
      hALC h64 (fun x qv hx => b1_get_pfx hpfx_0A3 (hlogA x qv hx)) (by omega)
  have hlogA4_len : logA4.length = cA4 := by rw [hlogA4, List.length_append, hlogA3_len, hcA4]
  have hpfx_0A4 : log <+: logA4 := hpfx_0A3.trans (hlogA4 ▸ List.prefix_append _ _)
  rcases fA with e | afterA
  · trivial
  dsimp only
  refine honest_bindC_ofOC Gr _ cA4 _ logA4 fun ckH cH2 logH2 hckH hcH2 hlogH2 => ?_
  have hlogH2_len : logH2.length = cH2 := by rw [hlogH2, List.length_append, hlogA4_len, hcH2]
  have hpfx_0H2 : log <+: logH2 := hpfx_0A4.trans (hlogH2 ▸ List.prefix_append _ _)
  rcases ckH with e | uH
  · trivial
  dsimp only
  have hckHq := checkOpeningOC_ok_queries Gr oH logN (st.acc.claims.h ++ [logup]) afterA hckH.symm
  rw [hoHr] at hckHq
  have hpcsH_h : Honest Gr (pcsStoredT lvH gH TH hroot (st.acc.claims.h ++ [logup]) afterA cA4 cH2 cH2) logH2 := by
    unfold pcsStoredT
    split_ifs
    · trivial
    · trivial
    · refine b1om_honest_bind Gr _ cH2 _ logH2 ?_ fun _ _ _ _ _ _ => trivial
      refine honest_pcsProveT Gr lvH _ TH ((st.acc.claims.h ++ [logup]).map toZClaim) afterA cA4 cH2 cH2 logH2 ?_
        (fun i hi => ?_)
      · rw [hcH2, Nat.add_sub_cancel_left, hckHq, pGroups, hrowsH, hlogNH]
      · simp only [pGroups, hrowsH, hlogNH] at hi ⊢
        rw [hlogH2, b1_getElem?_off _ _ _ _ hlogA4_len, hckHq]
  refine b1om_honest_bind Gr _ cH2 _ logH2 hpcsH_h fun fh cH3 logH3 hfh hcH3 hlogH3 => ?_
  have hpfx_0H3 : log <+: logH3 := hpfx_0H2.trans (hlogH3 ▸ List.prefix_append _ _)
  rcases fh with e | h
  · trivial
  dsimp only
  have hfh' := hfh.symm
  unfold pcsStoredT at hfh'
  split_ifs at hfh' with hgH1 hgH2
  · cases hfh'
  · cases hfh'
  rw [run_bindC, b1sl_run_ret] at hfh'
  cases hfh'
  have hrlogH_eq : rlog Gr (pcsStoredT lvH gH TH hroot (st.acc.claims.h ++ [logup]) afterA cA4 cH2 cH2) =
      rlog Gr (pcsProveT lvH ⟨gH.logN, 2 ^ (gH.depth - gH.logN), gH.checks, gH.checks⟩ TH
        ((st.acc.claims.h ++ [logup]).map toZClaim) afterA cA4 cH2 cH2) := by
    unfold pcsStoredT
    rw [ite_eq_right hgH1, ite_eq_right hgH2, rlog_bindC, b1_rlog_ret, List.append_nil]
  refine b1om_honest_bind Gr _ cH3 _ logH3 ?_ fun fH _ _ _ _ _ => by rcases fH with e | afterH <;> trivial
  exact honest_pcsAtT lo Gr tag gH TH logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) afterA cL offH cA4 cH2 cH3 cH3
    logH3 hlogNH hdepthH hqH hrowsH (by rw [hcH2, Nat.add_sub_cancel_left, hckHq]) (by rw [hcH3, hrlogH_eq])
    (fun i hi => by
      have h1 : logH2[cA4 + i]? = (OC.queries Gr (rhosOC rowsH
          (groupZclaims ((st.acc.claims.h ++ [logup]).map toZClaim) rowsH logN) afterA))[i]? := by
        rw [hlogH2, b1_getElem?_off _ _ _ _ hlogA4_len, hckHq]
      rw [List.getElem?_eq_getElem hi] at h1 ⊢
      exact b1_get_pfx (hlogH3 ▸ List.prefix_append _ _) h1)
    (fun i hi => by
      rw [← hrlogH_eq] at hi ⊢
      rw [hlogH3, b1_getElem?_off _ _ _ _ hlogH2_len])
    hHLC h64 (fun x qv hx => b1_get_pfx hpfx_0H3 (hlogH x qv hx)) (by omega)

end OpenMAH

/-! ## 4. Non-vacuity: empty stage slot loop + invalid-rate PCS refusal -/

section NonVac

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := CommitShape
  premises g := g.depth < g.logN
  honestAccepts g :=
    (∀ (G : QB 64 → Dig) (P : BlockParams) (elog : ℕ → ℕ) (selOf : ℕ → Option Lane) (b g0 a : Fp2)
      (recs : List SlotRec) (s : ℕ) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      (vStLoopT (L := 64) P elog selOf b g0 a recs s [] acc ios t [] 0).run G = .ok (recs, acc, ios, t)) ∧
    ∀ (G : QB 64 → Dig) (lv : List (Array Dig)) (table : Table) (root : Dig) (cs : List Block.ZClaim) (t : Tr),
      (pcsStoredT (L := 64) lv g table root cs t 0 0 0).run G = .error "endpoint table root or rate differs"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨1, 0, 1⟩, show (⟨1, 0, 1⟩ : CommitShape).depth < (⟨1, 0, 1⟩ : CommitShape).logN by decide,
    fun G P elog selOf b g0 a recs s acc ios t => rfl, fun G lv table root cs t => ?_⟩
  unfold pcsStoredT
  have h : (⟨1, 0, 1⟩ : CommitShape).depth < (⟨1, 0, 1⟩ : CommitShape).logN := by decide
  simp only [h, ↓reduceIte]
  rfl

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH
