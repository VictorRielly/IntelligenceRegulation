/-
FINDING 9 of the J8 lane record (ruling (a)), the inhabitation part at IN-C: the honest IN-C loop's `A` and `H`
claims are keyed by exactly the designated keys (`CollSiteJ.repsInA`, `repsInH`), so `openingGroupsAt` accepts, its
group count is the schedule's or two designated keys collide, and the counts sum to the claim count.

* Per slot (`inc0_keys` .. `inc3_keys`): wherever the slot's definition accepts at canonical draws, its `A` / `H`
  tables pass `ClaimKeyJ.tabsOkB` and push exactly the designated keys the slot owns (`ownInA = [0, 1, 2]`,
  `ownInH = [1, 2, 3, 4]`; the LogUp sum claim, owned past the loop, is appended after it). At J's logs
  (`tiLog = 12`, `vocLog = 17`, `lt = 12`, endpoint words `2^8`): slot 0 `TOK` at `0^4 ++ ρ_0`, slot 1 `TOK` and
  `h_q` at `ρ_1`, slot 2 `MULT` and `h_tab` at `ρ_2[5..17)`, slot 3 `u` at `ρ_3`.
* **`inc_slotKeys`**: `ClaimKeyJ.SlotKeysOk` at every slot of `V.bp cx` (no premise beyond the four logs).
* **`inc_groups`**: after the loop from the empty start, the `A` claims and the `H` claims with the LogUp sum claim
  give `openingGroupsAt` success, `count = incAGroups ∨ KeyColl repsInA` (resp. `incHGroups`, `repsInH`), and the
  count sum. **`inc_groups_J`**: at J's IN-C instance (`inInstanceV P`), no premise.

Non-vacuity: the IN-C ownership lists fit the designated keys (`OwnB`), and slot 1's two pushed keys match;
failure control: slot 0's key does not match slot 1's ownership.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimKeyJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelCJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.InKeysJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (incDefQZC_eq_of_ok incDefTZC_eq_of_ok chalVec_canon)
open ZK60.HonestOpen (chalVec_length)
open ZK60.ProtocolClassify (incDefIO_ok incDefZS_ok shdP_incPub_logs shdP_clog2_256 shdP_incPub)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV)
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (RepK repKey repsInA repsInH)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ

/-- Owners of IN-C's designated `A` keys. -/
def ownInA : List ℕ := [0, 1, 2]
/-- Owners of IN-C's designated `H` keys (the LogUp sum claim past the loop). -/
def ownInH : List ℕ := [1, 2, 3, 4]

theorem ownInA_ok : OwnB repsInA ownInA = true := by decide
theorem ownInH_ok : OwnB repsInH ownInH = true := by decide

section Slots

variable (I : IncPub) (G : IncGeo) (cx : IncCtx) (hti : I.tiLog = 12) (hvoc : I.vocLog = 17) (hlt : I.lt = 12)
  (hlw : clog2 I.inEpWords = 8)

include hti hlw in
theorem inc0_keys (dr : List Fp2) (df : SlotDef) (hdf : incDefIO I G dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsInA ownInA 0 (pushedSyms 12 (jIncSel 0) .a df.tabs) = true ∧
      MatchB repsInH ownInH 0 (pushedSyms 12 (jIncSel 0) .h df.tabs) = true := by
  have h := incDefIO_ok I G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  have e1 : (incLay I G.bLogN).aLog.getD incA_TOK 0 = 12 := hti
  rw [e1, hti, hlw]
  exact ⟨rfl, rfl, rfl⟩

include hti in
theorem inc1_keys (dr : List Fp2) (hlen : dr.length = 17) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : incDefQZC I G cx dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsInA ownInA 1 (pushedSyms 12 (jIncSel 1) .a df.tabs) = true ∧
      MatchB repsInH ownInH 1 (pushedSyms 12 (jIncSel 1) .h df.tabs) = true := by
  have h := incDefQZC_eq_of_ok I G cx hti dr hlen hcan df hdf
  dsimp only at h
  subst h
  have e1 : (incLay I G.bLogN).aLog.getD incA_TOK 0 = 12 := hti
  have e2 : (incLay I G.bLogN).hLog.getD incH_Q 0 = 12 := hti
  rw [e1, e2]
  exact ⟨rfl, rfl, rfl⟩

include hvoc in
theorem inc2_keys (dr : List Fp2) (hlen : dr.length = 20) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : incDefTZC I G cx dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsInA ownInA 2 (pushedSyms 12 (jIncSel 2) .a df.tabs) = true ∧
      MatchB repsInH ownInH 2 (pushedSyms 12 (jIncSel 2) .h df.tabs) = true := by
  have h := incDefTZC_eq_of_ok I G cx hvoc dr hlen hcan df hdf
  dsimp only at h
  subst h
  have e1 : (incLay I G.bLogN).aLog.getD incA_MULT 0 = 17 := hvoc
  have e2 : (incLay I G.bLogN).hLog.getD incH_TAB 0 = 17 := hvoc
  rw [e1, e2]
  exact ⟨rfl, rfl, rfl⟩

include hlt in
theorem inc3_keys (df : SlotDef) (hdf : incDefZS I G = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsInA ownInA 3 (pushedSyms 12 (jIncSel 3) .a df.tabs) = true ∧
      MatchB repsInH ownInH 3 (pushedSyms 12 (jIncSel 3) .h df.tabs) = true := by
  have h := incDefZS_ok I G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  have e1 : (incLay I G.bLogN).hLog.getD incH_U 0 = 12 := hlt
  rw [e1]
  exact ⟨rfl, rfl, rfl⟩

end Slots

/-- **Every IN-C slot pushes exactly its designated keys**, at any context. -/
theorem inc_slotKeys (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hlt : V.pub.lt = 12) (hlw : clog2 V.pub.inEpWords = 8) (s : ℕ) :
    SlotKeysOk H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel 12 repsInA repsInH ownInA ownInH s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  have hlen := chalVec_length H ((atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)).draws s) t
  change incDefine V.pub V.geo cx s hist _ = .ok df at hdf
  change _ = incDraws V.pub s at hlen
  match s, hdf, hlen with
  | 0, hdf, _ => exact inc0_keys V.pub V.geo hti hlw _ df hdf
  | 1, hdf, hlen =>
    refine inc1_keys V.pub V.geo cx hti _ ?_ hcan df hdf
    rw [hlen]
    show V.pub.tiLog + 4 + 1 = 17
    rw [hti]
  | 2, hdf, hlen =>
    refine inc2_keys V.pub V.geo cx hvoc _ ?_ hcan df hdf
    rw [hlen]
    show V.pub.vocLog + 2 + 1 = 20
    rw [hvoc]
  | 3, hdf, _ => exact inc3_keys V.pub V.geo hlt df hdf
  | k + 4, hdf, _ => cases hdf

/-- **IN-C's opening groups after the honest loop**: success, the count or a collision, the count sum. -/
theorem inc_groups (H : HIn → Dig) (V : IncV) (cx : IncCtx) (hti : V.pub.tiLog = 12) (hvoc : V.pub.vocLog = 17)
    (hlt : V.pub.lt = 12) (hlw : clog2 V.pub.inEpWords = 8)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (h0 : cur0.recs = [])
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 =
      .ok (slots, cur1)) :
    (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ), openingGroupsAt cur1.acc.claims.a V.lay.logN = .ok gA ∧
      (gA.length = incAGroups ∨ CollFireJ.KeyColl repsInA cur1.recs) ∧
      (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
    (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
      openingGroupsAt (cur1.acc.claims.h ++ [V.lay.logupSumClaim]) V.lay.logN = .ok gH ∧
      (gH.length = incHGroups ∨ CollFireJ.KeyColl repsInH cur1.recs) ∧
      (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [V.lay.logupSumClaim]).length) := by
  have hN : V.lay.logN = 12 := hlt
  rw [hN]
  have hrA : ∀ s, rowLog (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) .a = 12 := fun _ => hlt
  have hrH : ∀ s, rowLog (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) .h = 12 := fun _ => hlt
  obtain ⟨-, hIA, hIH⟩ := loop_keyInv H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 12 hrA
    hrH repsInA repsInH ownInA ownInH ownInA_ok ownInH_ok (inc_slotKeys H V cx hti hvoc hlt hlw) 4 0 cur0 cur1 slots
    (by simp [h0]) (by rw [hA0]; exact keyInv_zero _ _ _ _) (by rw [hH0]; exact keyInv_zero _ _ _ _) hl
  have hlsc := logupSum_key V.lay 12 (by
      intro p hp
      have e : V.lay.hLog = [V.pub.tiLog, V.pub.vocLog, V.pub.lt] := rfl
      rw [e] at hp ⊢
      rw [hti, hvoc, hlt]
      simp only [List.length_cons, List.length_nil] at hp
      interval_cases p <;> decide) (by
      show 0 < [V.pub.tiLog, V.pub.vocLog, V.pub.lt].length
      simp)
  refine ⟨?_, ?_⟩
  · obtain ⟨gs, h1, h2, h3⟩ := final_cover 12 repsInA ownInA 4 cur1.acc.claims.a [] cur1.recs hIA
      (fun _ h => by cases h) (fun i hi hge => by
        exfalso
        have hi' : i < 3 := hi
        interval_cases i <;> simp [ownInA] at hge)
    rw [List.append_nil] at h1 h3
    exact ⟨gs, h1, h2, h3⟩
  · refine final_cover 12 repsInH ownInH 4 cur1.acc.claims.h [V.lay.logupSumClaim] cur1.recs hIH ?_ ?_
    · intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨hlsc.1, 3, by decide, hlsc.2.trans rfl⟩
    · intro i hi hge
      have hi' : i < 4 := hi
      interval_cases i <;> simp [ownInH] at hge
      exact ⟨_, List.mem_singleton_self _, hlsc.2.trans rfl⟩

/-- **At J's IN-C instance**, no premise. -/
theorem inc_groups_J (P : NativeWiring.ShieldInstance) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub
      (inInstanceV P).geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (h0 : cur0.recs = []) (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop P.H ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel D
      prepared .inC b g a 4 0 cur0 = .ok (slots, cur1)) :
    (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ), openingGroupsAt cur1.acc.claims.a (inInstanceV P).lay.logN = .ok gA ∧
      (gA.length = incAGroups ∨ CollFireJ.KeyColl repsInA cur1.recs) ∧
      (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
    (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
      openingGroupsAt (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]) (inInstanceV P).lay.logN = .ok gH ∧
      (gH.length = incHGroups ∨ CollFireJ.KeyColl repsInH cur1.recs) ∧
      (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(inInstanceV P).lay.logupSumClaim]).length) := by
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs P.statement P.embeddingDigest P.embeddingFold
  exact inc_groups P.H (inInstanceV P) cx hti hvoc rfl (by
      show clog2 (shdP_incPub P.statement P.embeddingDigest P.embeddingFold).inEpWords = 8
      rw [hep, shdP_clog2_256]) D prepared b g a cur0 cur1 slots h0 hA0 hH0 hl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the IN-C `A` ownership `[0, 1, 2]`; it fits the designated keys, and slot 1's pushed key
(`ρ_1[0..12)`, window `(0, 2^12)`) matches its ownership. Failure control: slot 0's key (`0^4 ++ ρ_0`) does not match
slot 1's ownership. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises o := o = ownInA
  honestAccepts o := OwnB repsInA o = true ∧
    MatchB repsInA o 1 [((List.range' 0 12).map Coord.rho, 0, 4096)] = true ∧
    MatchB repsInA o 1 [(List.replicate 4 (Coord.fixed Fp2.zero) ++ (List.range' 0 8).map Coord.rho, 0, 4096)] = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨ownInA_ok, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.InKeysJ
