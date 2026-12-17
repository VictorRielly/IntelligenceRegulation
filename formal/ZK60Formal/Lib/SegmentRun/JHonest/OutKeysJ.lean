/-
FINDING 9 of the J8 lane record (ruling (a)), the inhabitation part at OUT-C: the honest OUT-C loop's `A` and `H`
claims are keyed by exactly the designated keys (`CollSiteJ.repsOutA`, `repsOutH`), so `openingGroupsAt` accepts,
its group count is the schedule's or two designated keys collide, and the counts sum to the claim count.

* Per slot (`outc0_keys` .. `outc7_keys`), at J's logs (`lt = llo = ldo = ltab = dBits = 12`, so `lift = 0`; `A`
  plane offsets `0`, `2^12`, `2^13` for `D`, `Dsq`, the limb plane): slot 0 `X` at `ρ_0`; slot 1 `X` at `ρ_1`;
  slot 2 `D`, `Dsq` and the nine limb slices (log `1`) at `[ρ_2[0]]`, windows `(2kk, 2)`, `D`, `Dsq` and limb `0`
  sharing window `0`; slot 3 `Y` at `ρ_3`; slot 4 `LIMB`, `h_lo` at `ρ_4`; slot 5 the twelve `Do` planes and six
  helpers at `ρ_5`, `D` at the fixed point `[0]`; slot 6 `MULT`, `h_gu8` at `ρ_6`; slot 7 `u` at `ρ_7`. The builder
  loops of slots 2 and 5 are read through `HonestShield.outcDefTZC_eq_of_ok` / `outcDefDZC_eq_of_ok`.
* **`outc_slotKeys`**: `ClaimKeyJ.SlotKeysOk` at every slot of `V.bp`.
* **`outc_groups`**, **`outc_groups_J`** (at `outInstanceV P`, no premise): `openingGroupsAt` success, the count
  `outcAGroups` / `outcHGroups` or a collision (`KeyColl repsOutA` / `repsOutH`), the count sum.

Non-vacuity: the OUT-C ownership lists fit the designated keys; failure control: shifting slot 2's ownership to
slot 3 breaks the fit.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.ClaimKeyJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelCJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.OutKeysJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData)
open ZK60.HonestShield (outcDefTZC_eq_of_ok outcDefLZC_eq_of_ok outcDefDZC_eq_of_ok outcDefTAB_eq_of_ok chalVec_canon)
open ZK60.HonestOpen (chalVec_length)
open ZK60.ProtocolClassify (outcDefIO_ok outcDefSS_ok outcDefPD_ok outcDefZS_ok shdP_outcPub_logs)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (RepK repKey repsOutA repsOutH repsOutA_length)
open ZK60.Lib.SegmentRun.JHonest.ClaimKeyJ

/-- Owners of OUT-C's designated `A` keys. -/
def ownOutA : List ℕ := [0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 5, 5, 6]
/-- Owners of OUT-C's designated `H` keys (the LogUp sum claim past the loop). -/
def ownOutH : List ℕ := [4, 5, 6, 7, 8]

theorem ownOutA_ok : OwnB repsOutA ownOutA = true := by decide
theorem ownOutH_ok : OwnB repsOutH ownOutH = true := by decide

/-- A table with its mask row and extension round cleared, and every non-private table replaced by an empty
public one (the pushed keys read neither). -/
def normT : Tab → Tab
  | .priv p => .priv ⟨p.cm, p.slices, p.log, p.coords, 0, 0⟩
  | .eq _ _ => .pub []
  | .pub _ => .pub []

theorem pushedSyms_norm (N : ℕ) (sel : Option Lane) (cm : Cm) (ts : List Tab) :
    pushedSyms N sel cm (ts.map normT) = pushedSyms N sel cm ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | priv p =>
      show (_ ++ pushedSyms N sel cm (ts.map normT)) = _
      rw [ih]
      rfl
    | eq _ _ => exact ih
    | pub _ => exact ih

theorem tabsOkB_norm (N : ℕ) (ts : List Tab) : tabsOkB N (ts.map normT) = tabsOkB N ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | priv p =>
      show (_ && tabsOkB N (ts.map normT)) = _
      rw [ih]
      rfl
    | eq _ _ => exact ih
    | pub _ => exact ih

section Slots

variable (O : OutcPub) (G : OutcGeo) (hlt : O.lt = 12) (hllo : O.llo = 12) (hldo : O.ldo = 12)
  (hltab : O.ltab = 12) (hdb : O.dBits = 12)

include hllo hldo hltab in
theorem aLog_eq : (outcLay O G.bLogN).aLog = [1, 1, 12] ++ List.replicate 12 12 ++ [12] := by
  show [OutcPub.toLog, OutcPub.toLog, O.llo] ++ List.replicate 12 O.ldo ++ [O.ltab] = _
  rw [hllo, hldo, hltab]
  rfl

include hlt hllo hldo hltab in
theorem hLog_eq : (outcLay O G.bLogN).hLog = [12] ++ List.replicate 6 12 ++ [12, 12] := by
  show [O.llo] ++ List.replicate 6 O.ldo ++ [O.ltab, O.lt] = _
  rw [hlt, hllo, hldo, hltab]

include hlt hllo hldo hltab in
theorem aOff_eq (p : ℕ) (_hp : p ≤ 2) :
    (outcLay O G.bLogN).aOff p = ((([1, 1, 12] ++ List.replicate 12 12 ++ [12]).map (fun l => rowsOf l 12)).take p).sum
      * 2 ^ 12 := by
  unfold Lay.aOff Lay.aRowsL Lay.n
  rw [aLog_eq O G hllo hldo hltab]
  show _ * 2 ^ O.lt = _
  rw [show (outcLay O G.bLogN).logN = 12 from hlt, hlt]

include hldo hdb in
theorem lift_eq : O.lift = 0 := by
  show O.ldo - O.dBits = 0
  omega

include hllo hldo hltab hdb in
theorem outc0_keys (dr : List Fp2) (df : SlotDef) (hdf : outcDefIO O G dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 0 (pushedSyms 12 (jOutcSel 0) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 0 (pushedSyms 12 (jOutcSel 0) .h df.tabs) = true := by
  have h := outcDefIO_ok O G dr
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rw [aLog_eq O G hllo hldo hltab, lift_eq O hldo hdb, hdb]
  exact ⟨rfl, rfl, rfl⟩

include hllo hldo hltab in
theorem outc1_keys (df : SlotDef) (hdf : outcDefSS O G = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 1 (pushedSyms 12 (jOutcSel 1) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 1 (pushedSyms 12 (jOutcSel 1) .h df.tabs) = true := by
  have h := outcDefSS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rw [aLog_eq O G hllo hldo hltab]
  exact ⟨rfl, rfl, rfl⟩

include hlt hllo hldo hltab in
theorem outc2_keys (dr : List Fp2) (hlen : dr.length = 7) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefTZC O G dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 2 (pushedSyms 12 (jOutcSel 2) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 2 (pushedSyms 12 (jOutcSel 2) .h df.tabs) = true := by
  have h := outcDefTZC_eq_of_ok O G dr hlen hcan df hdf
  dsimp only at h
  subst h
  rw [aOff_eq O G hlt hllo hldo hltab ocC_D (by decide), aOff_eq O G hlt hllo hldo hltab ocC_DSQ (by decide),
    aOff_eq O G hlt hllo hldo hltab ocC_LIMB (by decide), aLog_eq O G hllo hldo hltab]
  -- the limb slices' column offsets meet a free mask row inside the builder loop; clear it first
  refine ⟨?_, ?_, rfl⟩
  · rw [← tabsOkB_norm]
    simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, normT]
    rfl
  · rw [← pushedSyms_norm]
    simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def, normT]
    rfl

include hllo hldo hltab hdb in
theorem outc3_keys (df : SlotDef) (hdf : outcDefPD O G = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 3 (pushedSyms 12 (jOutcSel 3) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 3 (pushedSyms 12 (jOutcSel 3) .h df.tabs) = true := by
  have h := outcDefPD_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rw [aLog_eq O G hllo hldo hltab, lift_eq O hldo hdb, hdb]
  exact ⟨rfl, rfl, rfl⟩

include hlt hllo hldo hltab in
theorem outc4_keys (hist : Hist) (dr : List Fp2) (hlen : dr.length = 15) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefLZC O G hist dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 4 (pushedSyms 12 (jOutcSel 4) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 4 (pushedSyms 12 (jOutcSel 4) .h df.tabs) = true := by
  have h := outcDefLZC_eq_of_ok O G hist hllo dr hlen hcan df hdf
  dsimp only at h
  subst h
  rw [aLog_eq O G hllo hldo hltab, hLog_eq O G hlt hllo hldo hltab]
  exact ⟨rfl, rfl, rfl⟩

include hlt hllo hldo hltab in
theorem outc5_keys (hist : Hist) (dr : List Fp2) (hlen : dr.length = 23) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefDZC O G hist dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 5 (pushedSyms 12 (jOutcSel 5) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 5 (pushedSyms 12 (jOutcSel 5) .h df.tabs) = true := by
  have h := outcDefDZC_eq_of_ok O G hist hldo dr hlen hcan df hdf
  dsimp only at h
  subst h
  rw [aOff_eq O G hlt hllo hldo hltab ocC_D (by decide), aLog_eq O G hllo hldo hltab,
    hLog_eq O G hlt hllo hldo hltab]
  exact ⟨rfl, rfl, rfl⟩

include hlt hllo hldo hltab in
theorem outc6_keys (hist : Hist) (dr : List Fp2) (hlen : dr.length = 15) (hcan : ∀ a ∈ dr, a.Canon) (df : SlotDef)
    (hdf : outcDefTAB O G hist dr = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 6 (pushedSyms 12 (jOutcSel 6) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 6 (pushedSyms 12 (jOutcSel 6) .h df.tabs) = true := by
  have h := outcDefTAB_eq_of_ok O G hist hltab dr hlen hcan df hdf
  dsimp only at h
  subst h
  rw [aLog_eq O G hllo hldo hltab, hLog_eq O G hlt hllo hldo hltab]
  exact ⟨rfl, rfl, rfl⟩

include hlt hllo hldo hltab in
theorem outc7_keys (df : SlotDef) (hdf : outcDefZS O G = .ok df) :
    tabsOkB 12 df.tabs = true ∧ MatchB repsOutA ownOutA 7 (pushedSyms 12 (jOutcSel 7) .a df.tabs) = true ∧
      MatchB repsOutH ownOutH 7 (pushedSyms 12 (jOutcSel 7) .h df.tabs) = true := by
  have h := outcDefZS_ok O G
  dsimp only at h
  rw [h] at hdf
  cases hdf
  rw [hLog_eq O G hlt hllo hldo hltab]
  exact ⟨rfl, rfl, rfl⟩

end Slots

/-- **Every OUT-C slot pushes exactly its designated keys.** -/
theorem outc_slotKeys (H : HIn → Dig) (V : OutcV) (hlt : V.pub.lt = 12) (hllo : V.pub.llo = 12)
    (hldo : V.pub.ldo = 12) (hltab : V.pub.ltab = 12) (hdb : V.pub.dBits = 12) (s : ℕ) :
    SlotKeysOk H V.bp (fun _ => V.bp.endpointLogN) jOutcSel 12 repsOutA repsOutH ownOutA ownOutH s := by
  intro hist t df hdf
  have hcan := chalVec_canon H ((atLog V.bp V.bp.endpointLogN).draws s) t
  have hlen := chalVec_length H ((atLog V.bp V.bp.endpointLogN).draws s) t
  change outcDefine V.pub V.geo s hist _ = .ok df at hdf
  change _ = outcDraws V.pub s at hlen
  match s, hdf, hlen with
  | 0, hdf, _ => exact outc0_keys V.pub V.geo hllo hldo hltab hdb _ df hdf
  | 1, hdf, _ => exact outc1_keys V.pub V.geo hllo hldo hltab df hdf
  | 2, hdf, hlen => exact outc2_keys V.pub V.geo hlt hllo hldo hltab _ hlen hcan df hdf
  | 3, hdf, _ => exact outc3_keys V.pub V.geo hllo hldo hltab hdb df hdf
  | 4, hdf, hlen =>
    refine outc4_keys V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf
    rw [hlen]
    show V.pub.llo + 2 + 1 = 15
    rw [hllo]
  | 5, hdf, hlen =>
    refine outc5_keys V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf
    rw [hlen]
    show V.pub.ldo + 10 + 1 = 23
    rw [hldo]
  | 6, hdf, hlen =>
    refine outc6_keys V.pub V.geo hlt hllo hldo hltab hist _ ?_ hcan df hdf
    rw [hlen]
    show V.pub.ltab + 2 + 1 = 15
    rw [hltab]
  | 7, hdf, _ => exact outc7_keys V.pub V.geo hlt hllo hldo hltab df hdf
  | k + 8, hdf, _ => cases hdf

/-- **OUT-C's opening groups after the honest loop**: success, the count or a collision, the count sum. -/
theorem outc_groups (H : HIn → Dig) (V : OutcV) (hlt : V.pub.lt = 12) (hllo : V.pub.llo = 12)
    (hldo : V.pub.ldo = 12) (hltab : V.pub.ltab = 12) (hdb : V.pub.dBits = 12)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN)) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof) (h0 : cur0.recs = [])
    (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 8 0 cur0 =
      .ok (slots, cur1)) :
    (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ), openingGroupsAt cur1.acc.claims.a V.lay.logN = .ok gA ∧
      (gA.length = outcAGroups ∨ CollFireJ.KeyColl repsOutA cur1.recs) ∧
      (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
    (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
      openingGroupsAt (cur1.acc.claims.h ++ [V.lay.logupSumClaim]) V.lay.logN = .ok gH ∧
      (gH.length = outcHGroups ∨ CollFireJ.KeyColl repsOutH cur1.recs) ∧
      (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [V.lay.logupSumClaim]).length) := by
  have hN : V.lay.logN = 12 := hlt
  rw [hN]
  have hrA : ∀ s : ℕ, rowLog (atLog V.bp ((fun _ : ℕ => V.bp.endpointLogN) s)) .a = 12 := fun _ => hlt
  have hrH : ∀ s : ℕ, rowLog (atLog V.bp ((fun _ : ℕ => V.bp.endpointLogN) s)) .h = 12 := fun _ => hlt
  obtain ⟨-, hIA, hIH⟩ := loop_keyInv H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 12 hrA
    hrH repsOutA repsOutH ownOutA ownOutH ownOutA_ok ownOutH_ok (outc_slotKeys H V hlt hllo hldo hltab hdb) 8 0 cur0
    cur1 slots (by simp [h0]) (by rw [hA0]; exact keyInv_zero _ _ _ _) (by rw [hH0]; exact keyInv_zero _ _ _ _) hl
  have hlsc := logupSum_key V.lay 12 (by
      intro p hp
      have e : V.lay.hLog = [12] ++ List.replicate 6 12 ++ [12, 12] := hLog_eq V.pub V.geo hlt hllo hldo hltab
      rw [e] at hp ⊢
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hp
      interval_cases p <;> decide) (by
      rw [show V.lay.hLog = [12] ++ List.replicate 6 12 ++ [12, 12] from hLog_eq V.pub V.geo hlt hllo hldo hltab]
      decide)
  refine ⟨?_, ?_⟩
  · obtain ⟨gs, h1, h2, h3⟩ := final_cover 12 repsOutA ownOutA 8 cur1.acc.claims.a [] cur1.recs hIA
      (fun _ h => by cases h) (fun i hi hge => by
        exfalso
        rw [repsOutA_length] at hi
        have : ownOutA.getD i 0 < 8 := by
          unfold outcAGroups at hi
          interval_cases i <;> decide
        omega)
    rw [List.append_nil] at h1 h3
    rw [repsOutA_length] at h2
    exact ⟨gs, h1, h2, h3⟩
  · refine final_cover 12 repsOutH ownOutH 8 cur1.acc.claims.h [V.lay.logupSumClaim] cur1.recs hIH ?_ ?_
    · intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨hlsc.1, 4, by decide, hlsc.2.trans rfl⟩
    · intro i hi hge
      have hi' : i < 5 := hi
      interval_cases i <;> simp [ownOutH] at hge
      exact ⟨_, List.mem_singleton_self _, hlsc.2.trans rfl⟩

/-- **At J's OUT-C instance**, no premise. -/
theorem outc_groups_J (P : NativeWiring.ShieldInstance)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (h0 : cur0.recs = []) (hA0 : cur0.acc.claims.a = []) (hH0 : cur0.acc.claims.h = [])
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel D prepared .outC
      b g a 8 0 cur0 = .ok (slots, cur1)) :
    (∃ gA : List ((List Fp2 × ℕ × ℕ) × ℕ), openingGroupsAt cur1.acc.claims.a (outInstanceV P).lay.logN = .ok gA ∧
      (gA.length = outcAGroups ∨ CollFireJ.KeyColl repsOutA cur1.recs) ∧
      (gA.map Prod.snd).sum = cur1.acc.claims.a.length) ∧
    (∃ gH : List ((List Fp2 × ℕ × ℕ) × ℕ),
      openingGroupsAt (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]) (outInstanceV P).lay.logN =
        .ok gH ∧
      (gH.length = outcHGroups ∨ CollFireJ.KeyColl repsOutH cur1.recs) ∧
      (gH.map Prod.snd).sum = (cur1.acc.claims.h ++ [(outInstanceV P).lay.logupSumClaim]).length) := by
  obtain ⟨hllo, hldo, hltab, hdb⟩ := shdP_outcPub_logs P.statement P.weightsDigest
  exact outc_groups P.H (outInstanceV P) rfl hllo hldo hltab hdb D prepared b g a cur0 cur1 slots h0 hA0 hH0 hl

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the OUT-C `A` ownership; it fits the designated keys. Failure control: moving slot 2's
first window to slot 3 breaks the fit. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises o := o = ownOutA
  honestAccepts o := OwnB repsOutA o = true ∧ OwnB repsOutA (o.set 2 3) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨ownOutA_ok, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.OutKeysJ
