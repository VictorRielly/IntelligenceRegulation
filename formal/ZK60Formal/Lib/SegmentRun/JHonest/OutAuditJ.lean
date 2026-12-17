/-
Item 4 of the J8 lane record, the opening audit at OUT-C: after the honest OUT-C loop, the `A` claims and the `H`
claims with the LogUp sum claim pass `ExecOpeningBlock.auditClaims` at the stage's layout.

* Layout at J's logs (`lt = llo = ldo = ltab = dBits = 12`): every `A` and `H` plane is one row (`outL_aRowsL`,
  `outL_hRowsL`), `outL_aMB` (`16`), `outL_hMB` (`18`), `outL_aOff`, `outL_hOff`, `outL_preA` / `outL_preH` (site
  counts `[1, 1, 11, 1, 1, 13, 1, 0]`, `[0, 0, 0, 0, 1, 6, 1, 1]`), `outL_ext`, the LogUp sum claim's parts (its
  zero-sum pair is rows `16`, `17`).
* **`outc_slotAud`**: `AuditJ.SlotAudOk` at every OUT-C slot (closed evaluation after `AuditJ.normC`; the builder loops
  of slots 2 and 5 are evaluated through `HonestShield.outcDefTZC_eq_of_ok` / `outcDefDZC_eq_of_ok`).
* **`outc_audit`**, **`outc_audit_J`** (at `outInstanceV P`, no premise): both audits succeed, and the loop pushes
  `29` `A` and `9` `H` claims.

Non-vacuity: the prefix lists end at the stage's `29` `A` and `9` `H` claims; failure control: the `A` prefix past
slot `2` is not `3`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InAuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutKeysJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.OutAuditJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (outcDefTZC_eq_of_ok outcDefLZC_eq_of_ok outcDefDZC_eq_of_ok outcDefTAB_eq_of_ok
  chalVec_canon sumClaim_audit_of_parts)
open ZK60.HonestOpen (chalVec_length)
open ZK60.Exec.StageCheck (kI)
open ZK60.ProtocolClassify (outcDefIO_ok outcDefSS_ok outcDefPD_ok outcDefZS_ok shdP_outcPub_logs)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.AuditJ
open ZK60.Lib.SegmentRun.JHonest.InAuditJ (take_sum_mono)
open ZK60.Lib.SegmentRun.JHonest.OutKeysJ (aLog_eq hLog_eq lift_eq)

/-! ## 1. The layout at J's logs -/

section Layout

variable (O : OutcPub) (G : OutcGeo) (hlt : O.lt = 12) (hllo : O.llo = 12) (hldo : O.ldo = 12)
  (hltab : O.ltab = 12)

include hlt hllo hldo hltab in
theorem outL_aRowsL : (outcLay O G.bLogN).aRowsL = List.replicate 16 1 := by
  unfold Lay.aRowsL
  rw [aLog_eq O G hllo hldo hltab, show (outcLay O G.bLogN).logN = 12 from hlt]
  decide

include hlt hllo hldo hltab in
theorem outL_hRowsL : (outcLay O G.bLogN).hRowsL = List.replicate 9 1 := by
  unfold Lay.hRowsL
  rw [hLog_eq O G hlt hllo hldo hltab, show (outcLay O G.bLogN).logN = 12 from hlt]
  decide

include hlt hllo hldo hltab in
theorem outL_aMB : (outcLay O G.bLogN).aMaskBase = 16 := by
  unfold Lay.aMaskBase Lay.aDataRows
  rw [outL_aRowsL O G hlt hllo hldo hltab]
  rfl

include hlt hllo hldo hltab in
theorem outL_hMB : (outcLay O G.bLogN).hMaskBase = 18 := by
  unfold Lay.hMaskBase Lay.hDataRows
  rw [outL_hRowsL O G hlt hllo hldo hltab]
  rfl

include hlt hllo hldo hltab in
theorem outL_aOff (k : ℕ) : (outcLay O G.bLogN).aOff k = ((List.replicate 16 1).take k).sum * 4096 := by
  unfold Lay.aOff Lay.n
  rw [outL_aRowsL O G hlt hllo hldo hltab, show (outcLay O G.bLogN).logN = 12 from hlt]
  rfl

include hlt hllo hldo hltab in
theorem outL_hOff (k : ℕ) : (outcLay O G.bLogN).hOff k =
    (2 * ((List.replicate 9 1).take k).sum * 4096,
      (2 * ((List.replicate 9 1).take k).sum + (List.replicate 9 1).getD k 0) * 4096) := by
  unfold Lay.hOff Lay.n
  rw [outL_hRowsL O G hlt hllo hldo hltab, show (outcLay O G.bLogN).logN = 12 from hlt]
  rfl

theorem outL_preA (b k : ℕ) : (outcLay O b).prefixA k = ([1, 1, 11, 1, 1, 13, 1, 0].take k).sum := by
  unfold Lay.prefixA
  rw [List.map_take]
  rfl

theorem outL_preH (b k : ℕ) : (outcLay O b).prefixH k = ([0, 0, 0, 0, 1, 6, 1, 1].take k).sum := by
  unfold Lay.prefixH
  rw [List.map_take]
  rfl

theorem outL_ext (b s : ℕ) (hs : s < 8) : ((outcLay O b).geomSlots.getD s (0, 0, 0)).2.1 = 1 := by
  interval_cases s <;> rfl

theorem outL_ns (b : ℕ) : (outcLay O b).ns = 8 := rfl

end Layout

/-! ## 2. Each slot's audit facts -/

/-- `A` prefixes of OUT-C. -/
def outPreA (s : ℕ) : ℕ := ([1, 1, 11, 1, 1, 13, 1, 0].take s).sum
/-- `H` prefixes of OUT-C. -/
def outPreH (s : ℕ) : ℕ := ([0, 0, 0, 0, 1, 6, 1, 1].take s).sum

section Slots

variable (O : OutcPub) (G : OutcGeo) (hlt : O.lt = 12) (hllo : O.llo = 12) (hldo : O.ldo = 12)
  (hltab : O.ltab = 12) (hdb : O.dBits = 12)

/-- The slot `s` audit goal. -/
def AudGoal (s : ℕ) (tabs : List Tab) : Prop :=
  slotAudB 12 16 (outPreA s) (outPreA (s + 1) - outPreA s) (jOutcSel s) .a tabs = true ∧
    slotAudB 12 18 (outPreH s) (outPreH (s + 1) - outPreH s) (jOutcSel s) .h tabs = true

include hlt hllo hldo hltab hdb in
theorem outc0_aud (dr : List Fp2) (df : SlotDef) (hdf : outcDefIO O G dr = .ok df) : AudGoal 0 df.tabs := by
  have h := outcDefIO_ok O G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_aOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab,
      outL_aMB O G hlt hllo hldo hltab, outL_preA, lift_eq O hldo hdb, hdb, reduceCtorEq, ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc1_aud (df : SlotDef) (hdf : outcDefSS O G = .ok df) : AudGoal 1 df.tabs := by
  have h := outcDefSS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_aOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab,
      outL_aMB O G hlt hllo hldo hltab, outL_preA, reduceCtorEq, ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc2_aud (dr : List Fp2) (hlen : dr.length = 7) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefTZC O G dr = .ok df) : AudGoal 2 df.tabs := by
  have h := outcDefTZC_eq_of_ok O G dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, normC,
      outL_aOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab, outL_aMB O G hlt hllo hldo hltab, outL_preA,
      reduceCtorEq, ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab hdb in
theorem outc3_aud (df : SlotDef) (hdf : outcDefPD O G = .ok df) : AudGoal 3 df.tabs := by
  have h := outcDefPD_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_aOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab,
      outL_aMB O G hlt hllo hldo hltab, outL_preA, lift_eq O hldo hdb, hdb, reduceCtorEq, ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc4_aud (hist : Hist) (dr : List Fp2) (hlen : dr.length = 15) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefLZC O G hist dr = .ok df) : AudGoal 4 df.tabs := by
  have h := outcDefLZC_eq_of_ok O G hist hllo dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_aOff O G hlt hllo hldo hltab,
      outL_hOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab, hLog_eq O G hlt hllo hldo hltab,
      outL_aMB O G hlt hllo hldo hltab, outL_hMB O G hlt hllo hldo hltab, outL_preA, outL_preH, reduceCtorEq,
      ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc5_aud (hist : Hist) (dr : List Fp2) (hlen : dr.length = 23) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefDZC O G hist dr = .ok df) : AudGoal 5 df.tabs := by
  have h := outcDefDZC_eq_of_ok O G hist hldo dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def, normC,
      outL_aOff O G hlt hllo hldo hltab, outL_hOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab,
      hLog_eq O G hlt hllo hldo hltab, outL_aMB O G hlt hllo hldo hltab, outL_hMB O G hlt hllo hldo hltab, outL_preA,
      outL_preH, reduceCtorEq, ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc6_aud (hist : Hist) (dr : List Fp2) (hlen : dr.length = 15) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefTAB O G hist dr = .ok df) : AudGoal 6 df.tabs := by
  have h := outcDefTAB_eq_of_ok O G hist hltab dr hlen hcan df hdf
  dsimp only at h
  subst h
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_aOff O G hlt hllo hldo hltab,
      outL_hOff O G hlt hllo hldo hltab, aLog_eq O G hllo hldo hltab, hLog_eq O G hlt hllo hldo hltab,
      outL_aMB O G hlt hllo hldo hltab, outL_hMB O G hlt hllo hldo hltab, outL_preA, outL_preH, reduceCtorEq,
      ↓reduceIte] <;>
    decide

include hlt hllo hldo hltab in
theorem outc7_aud (df : SlotDef) (hdf : outcDefZS O G = .ok df) : AudGoal 7 df.tabs := by
  have h := outcDefZS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  refine ⟨?_, ?_⟩ <;> rw [← slotAudB_normC] <;>
    simp only [List.map_cons, List.map_nil, normC, outL_hOff O G hlt hllo hldo hltab, hLog_eq O G hlt hllo hldo hltab,
      outL_hMB O G hlt hllo hldo hltab, outL_preH, reduceCtorEq, ↓reduceIte] <;>
    decide

end Slots

/-- **Every OUT-C slot passes the audit facts.** -/
theorem outc_slotAud (H : HIn → Dig) (V : OutcV) (hlt : V.pub.lt = 12) (hllo : V.pub.llo = 12)
    (hldo : V.pub.ldo = 12) (hltab : V.pub.ltab = 12) (hdb : V.pub.dBits = 12) (s : ℕ) :
    SlotAudOk H V.bp (fun _ => V.bp.endpointLogN) jOutcSel 12 16 18 outPreA outPreH s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog V.bp V.bp.endpointLogN).draws s) t
  have hlen := chalVec_length H ((atLog V.bp V.bp.endpointLogN).draws s) t
  change outcDefine V.pub V.geo s hist _ = .ok df at hdf
  change _ = outcDraws V.pub s at hlen
  have hext : ∀ s' < 8, 0 < (slotShape (atLog V.bp V.bp.endpointLogN) s').2.1 := by
    intro s' hs'
    change 0 < ((outcLay V.pub V.geo.bLogN).geomSlots.getD s' (0, 0, 0)).2.1
    rw [outL_ext V.pub V.geo.bLogN s' hs']
    exact Nat.one_pos
  have pack : ∀ s' < 8, AudGoal s' df.tabs →
      slotAudB 12 16 (outPreA s') (outPreA (s' + 1) - outPreA s') (jOutcSel s') .a df.tabs = true ∧
        slotAudB 12 18 (outPreH s') (outPreH (s' + 1) - outPreH s') (jOutcSel s') .h df.tabs = true ∧
        0 < (slotShape (atLog V.bp V.bp.endpointLogN) s').2.1 :=
    fun s' hs' h => ⟨h.1, h.2, hext s' hs'⟩
  match s, hdf, hlen with
  | 0, hdf, _ => exact pack 0 (by decide) (outc0_aud V.pub V.geo hlt hllo hldo hltab hdb _ df hdf)
  | 1, hdf, _ => exact pack 1 (by decide) (outc1_aud V.pub V.geo hlt hllo hldo hltab df hdf)
  | 2, hdf, hlen => exact pack 2 (by decide) (outc2_aud V.pub V.geo hlt hllo hldo hltab _ hlen hcan df hdf)
  | 3, hdf, _ => exact pack 3 (by decide) (outc3_aud V.pub V.geo hlt hllo hldo hltab hdb df hdf)
  | 4, hdf, hlen =>
    refine pack 4 (by decide) (outc4_aud V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf)
    rw [hlen]
    show V.pub.llo + 2 + 1 = 15
    rw [hllo]
  | 5, hdf, hlen =>
    refine pack 5 (by decide) (outc5_aud V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf)
    rw [hlen]
    show V.pub.ldo + 10 + 1 = 23
    rw [hldo]
  | 6, hdf, hlen =>
    refine pack 6 (by decide) (outc6_aud V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf)
    rw [hlen]
    show V.pub.ltab + 2 + 1 = 15
    rw [hltab]
  | 7, hdf, _ => exact pack 7 (by decide) (outc7_aud V.pub V.geo hlt hllo hldo hltab df hdf)
  | k + 8, hdf, _ => cases hdf

/-! ## 3. The audits -/

/-- **OUT-C's audits after the honest loop**, with the claim counts. -/
theorem outc_audit (H : HIn → Dig) (V : OutcV) (hlt : V.pub.lt = 12) (hllo : V.pub.llo = 12)
    (hldo : V.pub.ldo = 12) (hltab : V.pub.ltab = 12) (hdb : V.pub.dBits = 12)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN)) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 8 0 cur0 =
      .ok (slots, cur1)) :
    auditClaims cur1.acc.claims.a (2 ^ 12) V.lay.aRows V.lay.aSiteRows none V.lay.aProx = .ok () ∧
    auditClaims (cur1.acc.claims.h ++ [V.lay.logupSumClaim]) (2 ^ 12) V.lay.hRows V.lay.hSiteRows
      (some V.lay.hURows) V.lay.hProx = .ok () ∧
    cur1.acc.claims.a.length = 29 ∧ cur1.acc.claims.h.length = 9 := by
  have hrA : ∀ s : ℕ, rowLog (atLog V.bp ((fun _ : ℕ => V.bp.endpointLogN) s)) .a = 12 := fun _ => hlt
  have hrH : ∀ s : ℕ, rowLog (atLog V.bp ((fun _ : ℕ => V.bp.endpointLogN) s)) .h = 12 := fun _ => hlt
  have hLay : V.lay = outcLay V.pub V.geo.bLogN := rfl
  have haMB := outL_aMB V.pub V.geo hlt hllo hldo hltab
  have hhMB := outL_hMB V.pub V.geo hlt hllo hldo hltab
  have haPr : (outcLay V.pub V.geo.bLogN).aProx = 74 := by
    unfold Lay.aProx
    rw [haMB, outL_preA, outL_ns]
    rfl
  have hhPr : (outcLay V.pub V.geo.bLogN).hProx = 36 := by
    unfold Lay.hProx
    rw [hhMB, outL_preH, outL_ns]
    rfl
  obtain ⟨iA, lA, iH, lH⟩ := loop_audInv H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a
    12 16 18 74 36 29 9 none (some (16, 17)) outPreA outPreH hrA hrH (by norm_num) rfl rfl
    (fun s => take_sum_mono _ s) (fun s => take_sum_mono _ s)
    (outc_slotAud H V hlt hllo hldo hltab hdb) 8 0 cur0 cur1 slots
    (by rw [hA0]; exact audInv_nil _ _ _ _) (by rw [hA0]; rfl) (by rw [hH0]; exact audInv_nil _ _ _ _)
    (by rw [hH0]; rfl) hl
  rw [hLay]
  refine ⟨?_, ?_, lA, lH⟩
  · have hS : (outcLay V.pub V.geo.bLogN).aSiteRows = List.range' 16 (74 - 16) := by
      unfold Lay.aSiteRows
      rw [haMB, haPr]
    have hR : (outcLay V.pub V.geo.bLogN).aRows = 76 := by
      unfold Lay.aRows
      rw [haPr]
    rw [hS, hR, haPr]
    exact audit_final 12 16 74 76 29 none _ iA lA rfl rfl
  · have hS : (outcLay V.pub V.geo.bLogN).hSiteRows = List.range' 18 (36 - 18) := by
      unfold Lay.hSiteRows
      rw [hhMB, hhPr]
    have hR : (outcLay V.pub V.geo.bLogN).hRows = 38 := by
      unfold Lay.hRows
      rw [hhPr]
    have hU : (outcLay V.pub V.geo.bLogN).hURows = (16, 17) := by
      unfold Lay.hURows Lay.n
      rw [show (outcLay V.pub V.geo.bLogN).hU = ocH_U from rfl, outL_hOff V.pub V.geo hlt hllo hldo hltab,
        show (outcLay V.pub V.geo.bLogN).logN = 12 from hlt]
      decide
    have hk1 : kI 1 = Fp2.one := by decide
    have hparts0 : (outcLay V.pub V.geo.bLogN).logupSumClaim.parts =
        ((List.range 8).flatMap (fun p =>
          [(⟨2 * p * 4096, 12, kI ([1, 1, 1, 1, 1, 1, 1, -1].getD p 0), []⟩ : Exec.Block.ZPart),
            ⟨(2 * p + 1) * 4096, 12, (kI ([1, 1, 1, 1, 1, 1, 1, -1].getD p 0)).mul fp2U, []⟩])) ++
        [⟨16 * 2 ^ 12, 12, kI 1, []⟩, ⟨17 * 2 ^ 12, 12, (kI 1).mul fp2U, []⟩] := by
      unfold Lay.logupSumClaim
      have hlen9 : (outcLay V.pub V.geo.bLogN).hLog.length = 9 := by
        rw [hLog_eq V.pub V.geo hlt hllo hldo hltab]; rfl
      simp only [hlen9, outL_hOff V.pub V.geo hlt hllo hldo hltab, hLog_eq V.pub V.geo hlt hllo hldo hltab]
      rfl
    have hparts := hparts0
    rw [hk1] at hparts
    have hsum := sumClaim_audit_of_parts 12 16 17 18 36 cur1.acc.claims.h.length
      (outcLay V.pub V.geo.bLogN).logupSumClaim _ rfl rfl (by norm_num) hparts (fun q hq => by
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
        obtain ⟨p, hp, hq⟩ := hq
        rcases hq with rfl | rfl <;> exact ⟨rfl, le_refl _, by interval_cases p <;> norm_num [partHi]⟩)
    dsimp only at hsum
    rw [hS, hR, hU, hhPr]
    exact audit_final_sum 12 18 36 38 9 (some (16, 17)) _ _ iH lH rfl rfl hsum.1 hsum.2.1

/-- **At J's OUT-C instance**, no premise. -/
theorem outc_audit_J (P : NativeWiring.ShieldInstance)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel D prepared .outC
      b g a 8 0 cur0 = .ok (slots, cur1)) :
    auditClaims cur1.acc.claims.a (2 ^ 12) (outInstanceV P).lay.aRows (outInstanceV P).lay.aSiteRows none
      (outInstanceV P).lay.aProx = .ok () ∧
    auditClaims (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (2 ^ 12) (outInstanceV P).lay.hRows
      (outInstanceV P).lay.hSiteRows (some (outInstanceV P).lay.hURows) (outInstanceV P).lay.hProx = .ok () ∧
    cur1.acc.claims.a.length = 29 ∧ cur1.acc.claims.h.length = 9 := by
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs P.statement P.weightsDigest
  exact outc_audit P.H (outInstanceV P) rfl hllo hldo hltab hdb D prepared b g a cur0 cur1 slots hA0 hH0 hl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the OUT-C site-count lists; their prefixes end at the stage's `29` `A` and `9` `H` claims.
Failure control: the `A` prefix past slot `2` is `13`, not `3`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ × List ℕ
  premises x := x = ([1, 1, 11, 1, 1, 13, 1, 0], [0, 0, 0, 0, 1, 6, 1, 1])
  honestAccepts x := x.1.sum = 29 ∧ x.2.sum = 9 ∧ (x.1.take 3).sum ≠ 3

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.OutAuditJ
