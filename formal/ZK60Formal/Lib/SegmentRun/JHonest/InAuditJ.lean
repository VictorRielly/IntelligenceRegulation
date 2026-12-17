/-
Item 4 of the J8 lane record, the opening audit at IN-C: after the honest IN-C loop, the `A` claims and the `H` claims
with the LogUp sum claim pass `ExecOpeningBlock.auditClaims` at the stage's layout.

* Layout at J's logs (`tiLog = 12`, `vocLog = 17`, `lt = 12`): `incL_aLog`, `incL_hLog`, `incL_aOff`, `incL_hOff`,
  `incL_aMB` (`33`), `incL_hMB` (`68`), `incL_preA` / `incL_preH` (the site prefixes `[1, 1, 1, 0]`, `[0, 1, 1, 1]`),
  `incL_ext` (every slot has one extension challenge), `incL_sum` (the LogUp sum claim's parts; its zero-sum pair is
  rows `66`, `67`).
* **`inc_slotAud`**: `AuditJ.SlotAudOk` at every IN-C slot (closed evaluation of each slot's pushed tables after
  `AuditJ.normC`).
* **`inc_audit`**, **`inc_audit_J`** (at `inInstanceV P`, no premise): both audits succeed, and the loop pushes `3`
  `A` and `3` `H` claims.

Non-vacuity: the prefix lists step by the slots' site counts and end at `3`; failure control: the `A` prefix at slot `1`
is not `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelCJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.InAuditJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (incDefQZC_eq_of_ok incDefTZC_eq_of_ok chalVec_canon SurvivingAuditClaim
  sumClaim_audit_of_parts)
open ZK60.HonestOpen (chalVec_length)
open ZK60.Exec.StageCheck (kI)
open ZK60.ProtocolClassify (incDefIO_ok incDefZS_ok shdP_incPub_logs shdP_clog2_256 shdP_incPub)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.AuditJ

/-! ## 1. The layout at J's logs -/

section Layout

variable (I : IncPub) (b : ℕ) (hti : I.tiLog = 12) (hvoc : I.vocLog = 17) (hlt : I.lt = 12)

include hti hvoc in
theorem incL_aLog : (incLay I b).aLog = [12, 17] := by
  show [I.tiLog, I.vocLog] = _
  rw [hti, hvoc]

include hti hvoc hlt in
theorem incL_hLog : (incLay I b).hLog = [12, 17, 12] := by
  show [I.tiLog, I.vocLog, I.lt] = _
  rw [hti, hvoc, hlt]

include hti hvoc hlt in
theorem incL_aRowsL : (incLay I b).aRowsL = [1, 32] := by
  unfold Lay.aRowsL
  rw [incL_aLog I b hti hvoc, show (incLay I b).logN = 12 from hlt]
  decide

include hti hvoc hlt in
theorem incL_hRowsL : (incLay I b).hRowsL = [1, 32, 1] := by
  unfold Lay.hRowsL
  rw [incL_hLog I b hti hvoc hlt, show (incLay I b).logN = 12 from hlt]
  decide

include hti hvoc hlt in
theorem incL_aMB : (incLay I b).aMaskBase = 33 := by
  unfold Lay.aMaskBase Lay.aDataRows
  rw [incL_aRowsL I b hti hvoc hlt]
  rfl

include hti hvoc hlt in
theorem incL_hMB : (incLay I b).hMaskBase = 68 := by
  unfold Lay.hMaskBase Lay.hDataRows
  rw [incL_hRowsL I b hti hvoc hlt]
  rfl

include hti hvoc hlt in
theorem incL_aOff (k : ℕ) : (incLay I b).aOff k = ([1, 32].take k).sum * 4096 := by
  unfold Lay.aOff Lay.n
  rw [incL_aRowsL I b hti hvoc hlt, show (incLay I b).logN = 12 from hlt]
  rfl

include hti hvoc hlt in
theorem incL_hOff (k : ℕ) : (incLay I b).hOff k =
    (2 * ([1, 32, 1].take k).sum * 4096, (2 * ([1, 32, 1].take k).sum + [1, 32, 1].getD k 0) * 4096) := by
  unfold Lay.hOff Lay.n
  rw [incL_hRowsL I b hti hvoc hlt, show (incLay I b).logN = 12 from hlt]
  rfl

theorem incL_preA (k : ℕ) : (incLay I b).prefixA k = ([1, 1, 1, 0].take k).sum := by
  unfold Lay.prefixA
  rw [List.map_take]
  rfl

theorem incL_preH (k : ℕ) : (incLay I b).prefixH k = ([0, 1, 1, 1].take k).sum := by
  unfold Lay.prefixH
  rw [List.map_take]
  rfl

theorem incL_ext (s : ℕ) (hs : s < 4) : ((incLay I b).geomSlots.getD s (0, 0, 0)).2.1 = 1 := by
  interval_cases s <;> rfl

theorem incL_ns : (incLay I b).ns = 4 := rfl

end Layout

/-- The prefix sums step and stay below the total. -/
theorem take_sum_mono (l : List ℕ) : ∀ s, (l.take s).sum ≤ (l.take (s + 1)).sum ∧ (l.take (s + 1)).sum ≤ l.sum := by
  induction l with
  | nil => intro s; simp
  | cons a t ih =>
    intro s
    cases s with
    | zero => simp
    | succ s =>
      have h := ih s
      simp only [List.take_succ_cons, List.sum_cons]
      omega

/-! ## 2. Each slot's audit facts -/

section Slots

variable (I : IncPub) (G : IncGeo) (cx : IncCtx) (hti : I.tiLog = 12) (hvoc : I.vocLog = 17) (hlt : I.lt = 12)
  (hlw : clog2 I.inEpWords = 8)

/-- `A` prefixes of IN-C. -/
def incPreA (s : ℕ) : ℕ := ([1, 1, 1, 0].take s).sum
/-- `H` prefixes of IN-C. -/
def incPreH (s : ℕ) : ℕ := ([0, 1, 1, 1].take s).sum

include hti hvoc hlt hlw in
theorem inc0_aud (dr : List Fp2) (df : SlotDef) (hdf : incDefIO I G dr = .ok df) :
    slotAudB 12 33 (incPreA 0) (incPreA 1 - incPreA 0) (jIncSel 0) .a df.tabs = true ∧
      slotAudB 12 68 (incPreH 0) (incPreH 1 - incPreH 0) (jIncSel 0) .h df.tabs = true := by
  have h := incDefIO_ok I G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, incL_aOff I G.bLogN hti hvoc hlt, incL_aLog I G.bLogN hti hvoc,
      incL_aMB I G.bLogN hti hvoc hlt, incL_preA, hti, hlw, reduceCtorEq, ↓reduceIte] <;>
    decide

include hti hvoc hlt in
theorem inc1_aud (dr : List Fp2) (hlen : dr.length = 17) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : incDefQZC I G cx dr = .ok df) :
    slotAudB 12 33 (incPreA 1) (incPreA 2 - incPreA 1) (jIncSel 1) .a df.tabs = true ∧
      slotAudB 12 68 (incPreH 1) (incPreH 2 - incPreH 1) (jIncSel 1) .h df.tabs = true := by
  have h := incDefQZC_eq_of_ok I G cx hti dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, incL_aOff I G.bLogN hti hvoc hlt, incL_hOff I G.bLogN hti hvoc hlt,
      incL_aLog I G.bLogN hti hvoc, incL_hLog I G.bLogN hti hvoc hlt, incL_aMB I G.bLogN hti hvoc hlt,
      incL_hMB I G.bLogN hti hvoc hlt, incL_preA, incL_preH, reduceCtorEq, ↓reduceIte] <;>
    decide

include hti hvoc hlt in
theorem inc2_aud (dr : List Fp2) (hlen : dr.length = 20) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : incDefTZC I G cx dr = .ok df) :
    slotAudB 12 33 (incPreA 2) (incPreA 3 - incPreA 2) (jIncSel 2) .a df.tabs = true ∧
      slotAudB 12 68 (incPreH 2) (incPreH 3 - incPreH 2) (jIncSel 2) .h df.tabs = true := by
  have h := incDefTZC_eq_of_ok I G cx hvoc dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, incL_aOff I G.bLogN hti hvoc hlt, incL_hOff I G.bLogN hti hvoc hlt,
      incL_aLog I G.bLogN hti hvoc, incL_hLog I G.bLogN hti hvoc hlt, incL_aMB I G.bLogN hti hvoc hlt,
      incL_hMB I G.bLogN hti hvoc hlt, incL_preA, incL_preH, reduceCtorEq, ↓reduceIte] <;>
    decide

include hti hvoc hlt in
theorem inc3_aud (df : SlotDef) (hdf : incDefZS I G = .ok df) :
    slotAudB 12 33 (incPreA 3) (incPreA 4 - incPreA 3) (jIncSel 3) .a df.tabs = true ∧
      slotAudB 12 68 (incPreH 3) (incPreH 4 - incPreH 3) (jIncSel 3) .h df.tabs = true := by
  have h := incDefZS_ok I G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, incL_hOff I G.bLogN hti hvoc hlt,
      incL_hLog I G.bLogN hti hvoc hlt, incL_hMB I G.bLogN hti hvoc hlt, incL_preH, reduceCtorEq, ↓reduceIte] <;>
    decide

end Slots

/-- **Every IN-C slot passes the audit facts.** -/
theorem inc_slotAud (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hlt : V.pub.lt = 12) (hlw : clog2 V.pub.inEpWords = 8) (s : ℕ) :
    SlotAudOk H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel 12 33 68 incPreA incPreH s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  have hlen := chalVec_length H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  change incDefine V.pub V.geo cx s hist _ = .ok df at hdf
  change _ = incDraws V.pub s at hlen
  have hext : ∀ s' < 4, 0 < (slotShape (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s')) s').2.1 := by
    intro s' hs'
    change 0 < ((incLay V.pub V.geo.bLogN).geomSlots.getD s' (0, 0, 0)).2.1
    rw [incL_ext V.pub V.geo.bLogN s' hs']
    exact Nat.one_pos
  match s, hdf, hlen with
  | 0, hdf, _ =>
    exact ⟨(inc0_aud V.pub V.geo hti hvoc hlt hlw _ df hdf).1, (inc0_aud V.pub V.geo hti hvoc hlt hlw _ df hdf).2,
      hext 0 (by decide)⟩
  | 1, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 1)).draws 1)).1.length = 17 := by
      rw [hlen]
      show V.pub.tiLog + 4 + 1 = 17
      rw [hti]
    have h := inc1_aud V.pub V.geo cx hti hvoc hlt _ hl hcan df hdf
    exact ⟨h.1, h.2, hext 1 (by decide)⟩
  | 2, hdf, hlen =>
    have hl : (Tr.challengeFp2Vec H t ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN 2)).draws 2)).1.length = 20 := by
      rw [hlen]
      show V.pub.vocLog + 2 + 1 = 20
      rw [hvoc]
    have h := inc2_aud V.pub V.geo cx hti hvoc hlt _ hl hcan df hdf
    exact ⟨h.1, h.2, hext 2 (by decide)⟩
  | 3, hdf, _ =>
    have h := inc3_aud V.pub V.geo hti hvoc hlt df hdf
    exact ⟨h.1, h.2, hext 3 (by decide)⟩
  | k + 4, hdf, _ => cases hdf

/-! ## 3. The audits -/

/-- **IN-C's audits after the honest loop**, with the claim counts. -/
theorem inc_audit (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hlt : V.pub.lt = 12) (hlw : clog2 V.pub.inEpWords = 8)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 =
      .ok (slots, cur1)) :
    auditClaims cur1.acc.claims.a (2 ^ 12) V.lay.aRows V.lay.aSiteRows none V.lay.aProx = .ok () ∧
    auditClaims (cur1.acc.claims.h ++ [V.lay.logupSumClaim]) (2 ^ 12) V.lay.hRows V.lay.hSiteRows
      (some V.lay.hURows) V.lay.hProx = .ok () ∧
    cur1.acc.claims.a.length = 3 ∧ cur1.acc.claims.h.length = 3 := by
  have hrA : ∀ s, rowLog (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) .a = 12 := fun _ => hlt
  have hrH : ∀ s, rowLog (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) .h = 12 := fun _ => hlt
  have hLay : V.lay = incLay V.pub V.geo.bLogN := rfl
  have haMB := incL_aMB V.pub V.geo.bLogN hti hvoc hlt
  have hhMB := incL_hMB V.pub V.geo.bLogN hti hvoc hlt
  have haPr : V.lay.aProx = 39 := by
    rw [hLay]
    unfold Lay.aProx
    rw [haMB, incL_preA, incL_ns]
    rfl
  have hhPr : V.lay.hProx = 74 := by
    rw [hLay]
    unfold Lay.hProx
    rw [hhMB, incL_preH, incL_ns]
    rfl
  obtain ⟨iA, lA, iH, lH⟩ := loop_audInv H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a
    12 33 68 39 74 3 3 none (some V.lay.hURows) incPreA incPreH hrA hrH (by norm_num) rfl rfl
    (fun s => take_sum_mono _ s) (fun s => take_sum_mono _ s)
    (inc_slotAud H V cx hti hvoc hlt hlw) 4 0 cur0 cur1 slots
    (by rw [hA0]; exact audInv_nil _ _ _ _) (by rw [hA0]; rfl) (by rw [hH0]; exact audInv_nil _ _ _ _)
    (by rw [hH0]; rfl) hl
  refine ⟨?_, ?_, lA, lH⟩
  · have hS : V.lay.aSiteRows = List.range' 33 (39 - 33) := by
      rw [hLay]
      unfold Lay.aSiteRows
      rw [haMB, show (incLay V.pub V.geo.bLogN).aProx = 39 from haPr]
    have hR : V.lay.aRows = 41 := by
      unfold Lay.aRows
      rw [haPr]
    rw [hS, hR, haPr]
    exact audit_final 12 33 39 41 3 none _ iA lA rfl rfl
  · have hS : V.lay.hSiteRows = List.range' 68 (74 - 68) := by
      rw [hLay]
      unfold Lay.hSiteRows
      rw [hhMB, show (incLay V.pub V.geo.bLogN).hProx = 74 from hhPr]
    have hR : V.lay.hRows = 76 := by
      unfold Lay.hRows
      rw [hhPr]
    have hU : V.lay.hURows = (66, 67) := by
      rw [hLay]
      unfold Lay.hURows Lay.n
      rw [show (incLay V.pub V.geo.bLogN).hU = incH_U from rfl, incL_hOff V.pub V.geo.bLogN hti hvoc hlt,
        show (incLay V.pub V.geo.bLogN).logN = 12 from hlt]
      decide
    have hparts : V.lay.logupSumClaim.parts =
        [⟨0, 12, kI 1, []⟩, ⟨4096, 12, (kI 1).mul fp2U, []⟩, ⟨8192, 17, kI (-1), []⟩,
          ⟨139264, 17, (kI (-1)).mul fp2U, []⟩] ++
        [⟨66 * 2 ^ 12, 12, Fp2.one, []⟩, ⟨67 * 2 ^ 12, 12, Fp2.one.mul fp2U, []⟩] := by
      rw [hLay]
      unfold Lay.logupSumClaim
      have hlen3 : (incLay V.pub V.geo.bLogN).hLog.length = 3 := by rw [incL_hLog V.pub V.geo.bLogN hti hvoc hlt]; rfl
      rw [hlen3, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, incL_hOff V.pub V.geo.bLogN hti hvoc hlt,
        incL_hOff V.pub V.geo.bLogN hti hvoc hlt, incL_hOff V.pub V.geo.bLogN hti hvoc hlt,
        incL_hLog V.pub V.geo.bLogN hti hvoc hlt]
      have hk1 : kI 1 = Fp2.one := by decide
      have hs0 : (incLay V.pub V.geo.bLogN).hSign.getD 0 0 = 1 := rfl
      have hs1 : (incLay V.pub V.geo.bLogN).hSign.getD 1 0 = -1 := rfl
      have hs2 : (incLay V.pub V.geo.bLogN).hSign.getD 2 0 = 1 := rfl
      rw [hs0, hs1, hs2]
      rw [hk1]
      rfl
    have hsum := sumClaim_audit_of_parts 12 66 67 68 74 cur1.acc.claims.h.length V.lay.logupSumClaim _ rfl rfl
      (by norm_num) hparts (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by norm_num, by unfold partHi; norm_num⟩)
    dsimp only at hsum
    rw [hS, hR, hU, hhPr]
    exact audit_final_sum 12 68 74 76 3 (some (66, 67)) _ _ (by rw [← hU]; exact iH) lH rfl rfl hsum.1
      hsum.2.1

/-- **At J's IN-C instance**, no premise. -/
theorem inc_audit_J (P : NativeWiring.ShieldInstance) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub
      (inInstanceV P).geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop P.H ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel D
      prepared .inC b g a 4 0 cur0 = .ok (slots, cur1)) :
    auditClaims cur1.acc.claims.a (2 ^ 12) (inInstanceV P).lay.aRows (inInstanceV P).lay.aSiteRows none
      (inInstanceV P).lay.aProx = .ok () ∧
    auditClaims (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (2 ^ 12) (inInstanceV P).lay.hRows
      (inInstanceV P).lay.hSiteRows (some (inInstanceV P).lay.hURows) (inInstanceV P).lay.hProx = .ok () ∧
    cur1.acc.claims.a.length = 3 ∧ cur1.acc.claims.h.length = 3 := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
  exact inc_audit P.H (inInstanceV P) cx hti hvoc rfl (by
      show clog2 (shdP_incPub P.statement P.embeddingDigest P.embeddingFold).inEpWords = 8
      rw [hep, shdP_clog2_256]) D prepared b g a cur0 cur1 slots hA0 hH0 hl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the IN-C prefix lists; the `A` prefix steps `0, 1, 2, 3, 3` and the `H` prefix
`0, 0, 1, 2, 3`, both ending at the stage's `3` claims. Failure control: the `A` prefix at slot `1` is not `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ × List ℕ
  premises x := x = ([1, 1, 1, 0], [0, 1, 1, 1])
  honestAccepts x := (List.range 5).map (fun s => (x.1.take s).sum) = [0, 1, 2, 3, 3] ∧
    (List.range 5).map (fun s => (x.2.take s).sum) = [0, 0, 1, 2, 3] ∧ (x.1.take 1).sum ≠ 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.InAuditJ
