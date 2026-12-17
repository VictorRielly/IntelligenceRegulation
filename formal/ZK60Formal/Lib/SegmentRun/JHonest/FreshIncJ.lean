/-
J8 completeness, the squeeze-freshness premise, part 10 (item 2 (d) of the session-42 plan): **the counter discipline
of the IN-C stage model** (`QLInC.incStageOC`), the open premise `hin` of `FreshStartJ.disc_stateAtS`.

* the mask: `logBelow_mColsOC` (free under the tag's keys), **`discU_maskProveOC`** (prover fork: below
  `1 + (2·S + 2) + idxSq mQ mQ`), **`discX_maskVerifyOC`**, **`discX_maskFieldOC`** (verifier re-run from the SAME
  transcript: exactly `1 + (2·Sv + 2) + idxSq mQ mQ`), so the fork ends no later when `S ≤ Sv`;
* **`disc_openMAHOC`**: the opening phase (`M`, then `A` and `H`: each a dropped opening check, a dropped prover
  opening on the stored tree, then the verifier's PCS check from the SAME transcript) is disciplined when the mask slot
  count is at most the verifier's, the tables have the verifier's row counts, the shapes' message logs and query counts
  are the verifier's;
* **`disc_incStageOC`**: the whole IN-C stage (trees free, the head absorbs and draws, the prover's slot loop as a fork
  re-run by the verifier's slot loop over the SAME number of slots (`QLBlockB.proveLoopOC_len`), the opening phase, the
  token endpoint's check, prover opening and PCS check) is disciplined from its start transcript to its ending, under
  the same table and shape facts for the token endpoint and `epDataRows + 5 ≤ epRows`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `idxSq 256 256 = 64` (the index draws the forks compare are not empty)
and `1 ≤ idxSq q q` for `q = 1`; failure control: `idxSq 0 0 = 0` (the positivity premise is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshOpenJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlockB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshIncJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable mTab pGroups ofMO)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (discX_err discX_post discX_proveLoopOC discX_jcStSlotsLoopOC allRet_run)
open ZK60.Lib.SegmentRun.JHonest.FreshOpenJ
open ZK60.Lib.SegmentRun.JHonest.FreshTreeJ (logBelow_tableTreeOC)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (NativeConfig NativeSample)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened readSlots)
open private liftLocal from ZK60Formal.Lib.SegmentRun.JHonest.OwnedEndpoints
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor slotStart)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcFoldPathOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (idxSq)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (ebind)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC readRoot)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpen (tableTreeOC rhosBd)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (mColsOC maskVerifyOC maskFieldOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC pcsAtOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLOpenAH (pcsStoredOC openMAHOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (proveLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLStSlots (jcStSlotsLoopOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLInC (incStageOC checkTokenEpOC incShape tokShape geoA geoH)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlockB (proveLoopOC_len)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Arithmetic -/

theorem one_le_idxSq : ∀ q : ℕ, 0 < q → 1 ≤ idxSq q q
  | 0, h => absurd h (lt_irrefl 0)
  | f + 1, _ => by
    rw [idxSq]
    split
    · omega
    · split
      · omega
      · omega

/-- The prover's group list is the verifier's when the table has the verifier's rows and the shape its message log. -/
theorem stored_eq (g : CommitShape) (T : Table) (cs : List ZK60.Exec.ZClaim) (rows logN q : ℕ) (hT : T.rows.length = rows)
    (hg : g.logN = logN) (hc : g.checks = q) :
    rhosBd T.rows.length (pGroups ⟨g.logN, 2 ^ (g.depth - g.logN), g.checks, g.checks⟩ T cs) + idxSq g.checks g.checks
      = rhosBd rows (groupZclaims cs rows logN) + idxSq q q := by
  unfold pGroups
  dsimp only
  rw [hT, hg, hc]

/-! ## 2. The mask -/

section MaskV

variable {lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule} {L : ℕ}
  (lo : LeafOC lr L) (G : QB L → Dig) (k : Option Dig)

/-- **The mask column checks are free** under the tag's keys. -/
theorem logBelow_mColsOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (ws : List (List Fp2)) (q prox rs : List Fp2) (m : ℕ) :
    ∀ (cs : List OCol) (wjs : List ℕ), LogBelow k m G (mColsOC lo tag ω512 ω4096 root S ws q prox rs cs wjs)
  | [], wjs => by
    rw [mColsOC]
    exact logBelow_ret _
  | (j, col, salt, path) :: cs, [] => by
    rw [mColsOC]
    exact logBelow_ret _
  | (j, col, salt, path) :: cs, wj :: wjs => by
    rw [mColsOC]
    split
    · exact logBelow_ret _
    split
    · exact logBelow_ret _
    split
    · exact logBelow_ret _
    refine logBelow_bind (hlo _ _ m) (logBelow_bind (logBelow_jcFoldPathOC G k tag hn m _ _ _) ?_)
    split
    · exact logBelow_ret _
    split
    · exact logBelow_ret _
    split
    · exact logBelow_ret _
    exact logBelow_mColsOC tag hlo hn ω512 ω4096 root S ws q prox rs m cs wjs

variable (h47 : 47 ≤ L)
include h47

/-- **An accepted mask check advances exactly `1 + (2·S + 2) + idxSq mQ mQ`.** -/
theorem discX_maskVerifyOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (ω512 ω4096 : Fp) (root : Dig) (S : ℕ) (fs : List ZK60.Exec.MaskFunctional) (op : ZK60.Exec.MaskOpening)
    (t : Tr) :
    DiscX k G t.counter.toNat (1 + (2 * S + 2 + idxSq mQ mQ)) (eC fun t' : Tr => t'.counter.toNat)
      (maskVerifyOC lo tag ω512 ω4096 root S fs op t) := by
  unfold maskVerifyOC
  refine discX_bindT (discX_jcSqOC G k h47 t) ?_
  split
  · exact discX_err _ rfl
  split
  · exact discX_err _ rfl
  refine discX_d_eq (Nat.zero_add _) (discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_)
  refine discX_bindT (discX_jcChVecOC G k h47 _ _) ?_
  split
  · exact discX_err _ rfl
  refine discX_d_eq (Nat.zero_add _) (discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_)
  refine discX_d_eq (Nat.add_zero _) (discX_bind (discX_jcChIdxOC G k h47 _ mQ mDom) fun m' hm' => ?_)
  revert hm'
  generalize (jcChIdxOC (L := L) _ mQ mDom).run G = ci
  rcases ci with _ | ⟨idx, t5⟩
  · intro hm'
    cases hm'
  · intro _
    refine ⟨t5.counter.toNat, rfl, ?_⟩
    dsimp only
    split
    · exact discX_err _ rfl
    refine discX_bind_free (fun m => logBelow_mColsOC lo G k tag hlo hn _ _ _ _ _ _ _ _ m _ _) ?_
    refine discX_ret _ fun m hm => ?_
    revert hm
    split
    · intro hm; cases hm
    · intro hm; exact (Option.some.inj hm).symm

theorem discX_maskFieldOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (S : ℕ) (root : Dig) (fs : List Block.MaskFunctional) (mo : Block.MaskOpening) (t : Tr) :
    DiscX k G t.counter.toNat (1 + (2 * S + 2 + idxSq mQ mQ)) (eC fun t' : Tr => t'.counter.toNat)
      (maskFieldOC lo tag S root fs mo t) := by
  unfold maskFieldOC
  refine discX_post _ (discX_maskVerifyOC lo G k h47 tag hlo hn _ _ root S _ _ t) fun m hm => ?_
  revert hm
  generalize (maskVerifyOC lo tag _ _ root S _ _ t).run G = e
  cases e with
  | error x => intro hm; cases hm
  | ok a => intro hm; exact hm

end MaskV

section MaskP

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
include h47

/-- **The mask prover's log is below `1 + (2·S + 2) + idxSq mQ mQ`.** -/
theorem discU_maskProveOC (ω512 ω4096 : Fp) (lv : List (Array Dig)) (M : MTable) (S : ℕ)
    (fs : List ZK60.Exec.MaskFunctional) (t : Tr) : DiscU k G t.counter.toNat (1 + (2 * S + 2 + idxSq mQ mQ))
      (fun _ => True) (maskProveOC U hbij ω512 ω4096 lv M S fs t) := by
  unfold maskProveOC
  refine discU_mono (d := 1 + (0 + ((2 * S + 2) + (0 + idxSq mQ mQ)))) (by omega) ?_
  refine discU_bindT (discX_jcSqOC G k h47 t) ?_
  refine discU_bindT (discX_jcAbOC G k h47 _ _ _) ?_
  refine discU_bindT (discX_jcChVecOC G k h47 _ _) ?_
  refine discU_bindT (discX_jcAbOC G k h47 _ _ _) ?_
  exact discU_bind_ret _ (discU_jcChIdxOC G k h47 _ _ _)

end MaskP

/-! ## 3. The opening phase -/

section Phase

variable {lr : ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.LeafRule} {L : ℕ} (lo : LeafOC lr L) (G : QB L → Dig)
  (k : Option Dig) (h47 : 47 ≤ L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
include h47

/-- **The opening phase is disciplined** from the slot cursor's transcript. -/
theorem disc_openMAHOC (tag : MTag) (hlo : ∀ s b m, LogBelow k m G (lo.oc tag s b)) (hn : tag.node ≠ k)
    (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape) (TA TH : Table)
    (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ) (aroot hroot mroot : Dig) (nF : ℕ)
    (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor) (hns : ns ≤ Sv) (hTA : TA.rows.length = rowsA)
    (hTH : TH.rows.length = rowsH) (hgA : gA.logN = logN) (hgH : gH.logN = logN) (hcA : gA.checks = q)
    (hcH : gH.checks = q) (hoA : oA.rows = rowsA) (hoH : oH.rows = rowsH) :
    Disc k G st.tr.counter.toNat 0 (eC fun o : Opened => o.afterH.counter.toNat)
      (openMAHOC lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH aroot hroot mroot nF
        outStage logup st) := by
  unfold openMAHOC
  split
  · exact disc_err _ rfl
  refine disc_mono_e (Nat.zero_le _) (disc_forkU (discU_maskProveOC G k h47 U hbij _ _ lvM Tm ns _ st.tr) ?_
    (show 1 + (2 * ns + 2 + idxSq mQ mQ) ≤ 1 + (2 * Sv + 2 + idxSq mQ mQ) + 0 by omega))
  refine disc_ebind (e2 := 0) (discX_maskFieldOC lo G k h47 tag hlo hn Sv mroot _ _ st.tr).disc fun afterM _ => ?_
  split
  · exact disc_err _ rfl
  have hXA := fun a => discX_pcsAtOC lo G k h47 tag hlo hn logN lr' q aroot rowsA st.acc.claims.a a afterM
  refine disc_mono_e (Nat.zero_le _) (disc_ebind_forkU
    (e := rhosBd rowsA (groupZclaims (st.acc.claims.a.map toZClaim) rowsA logN) + idxSq q q)
    (discU_checkOpeningOC G k h47 oA logN _ afterM rowsA) (fun _ _ => ?_) (by rw [hoA]; unfold rhosBd; omega))
  refine disc_ebind_forkU (e := rhosBd rowsA (groupZclaims (st.acc.claims.a.map toZClaim) rowsA logN) + idxSq q q)
    (discU_pcsStoredOC G k h47 lvA gA TA aroot _ afterM) (fun a _ => ?_)
    (le_of_eq (stored_eq gA TA _ rowsA logN q hTA hgA hcA))
  refine disc_mono_e (Nat.le_add_right _ _) (disc_ebind (e2 := 0) (hXA a).disc fun afterA _ => ?_)
  have hXH := fun h => discX_pcsAtOC lo G k h47 tag hlo hn logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) h
    afterA
  refine disc_mono_e (Nat.zero_le _) (disc_ebind_forkU
    (e := rhosBd rowsH (groupZclaims ((st.acc.claims.h ++ [logup]).map toZClaim) rowsH logN) + idxSq q q)
    (discU_checkOpeningOC G k h47 oH logN _ afterA rowsH) (fun _ _ => ?_) (by rw [hoH]; unfold rhosBd; omega))
  refine disc_ebind_forkU
    (e := rhosBd rowsH (groupZclaims ((st.acc.claims.h ++ [logup]).map toZClaim) rowsH logN) + idxSq q q)
    (discU_pcsStoredOC G k h47 lvH gH TH hroot _ afterA) (fun h _ => ?_)
    (le_of_eq (stored_eq gH TH _ rowsH logN q hTH hgH hcH))
  refine disc_mono_e (Nat.le_add_right _ _) (disc_ebind (e2 := 0) (hXH h).disc fun afterH _ => ?_)
  exact disc_ret _ fun _ hm => (Option.some.inj hm).symm

end Phase

theorem liftLocalJ_ok {α : Type} (w : String) (x : Except Unit α) (a : α) (h : liftLocal w x = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b =>
    injection h with h'
    rw [h']

/-! ## 4. The IN-C stage -/

section Stage

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
include h47

/-- **The IN-C stage model is disciplined** from its start transcript to its ending transcript, when the stage tag's
keys are not `k`, the mask has at most `4` slots, the `A`, `H` and token tables have the verifier's row counts, the
shapes' query counts are the verifier's, and the token endpoint's data and mask rows fit its rows. -/
theorem disc_incStageOC (C : NativeConfig) (s : NativeSample) (lvTok : List (Array Dig)) (lr' q elr eq : ℕ)
    (hl : C.stageTag.leaf ≠ k) (hn : C.stageTag.node ≠ k) (hns : C.input.lay.ns ≤ 4)
    (hTA : s.input.a.rows.length = C.input.lay.aRows) (hTH : ∀ ch, (s.input.h ch).rows.length = C.input.lay.hRows)
    (hTT : s.token.rows.length = C.input.geo.epRows) (hcA : C.input.blk.checks = q) (hcT : C.input.ed.checks = eq)
    (heq : 0 < eq) (hep : C.input.geo.epDataRows + epMaskRows ≤ C.input.geo.epRows)
    (before : WireRun.RunState Committed) :
    Disc k G before.transcript.counter.toNat 0
      (eC fun r : StageSeg × LivePairs × Census × Tr => r.2.2.2.counter.toNat)
      (incStageOC (lrV2OC (L := L)) U hbij C s lvTok lr' q elr eq before) := by
  have hlo : ∀ s b m, LogBelow k m G ((lrV2OC (L := L)).oc C.stageTag s b) := fun s b m =>
    logBelow_liftHashOC_key G k m _ hl
  unfold incStageOC
  dsimp only
  refine disc_bind_free (fun m => logBelow_tableTreeOC G C.stageTag hl hn _ _) ?_
  refine disc_bind_free (fun m => logBelow_tableTreeOC G C.stageTag hl hn _ _) ?_
  refine disc_mono_e (Nat.zero_le _) (disc_bindT (e2 := 0) (discX_jOpsOC G k h47 _ _).disc ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_bindT (e2 := 0) (discX_jcChVecOC G k h47 _ _).disc ?_)
  split
  · exact disc_err _ rfl
  refine disc_bind_free (fun m => logBelow_tableTreeOC G C.stageTag hl hn _ _) ?_
  refine disc_mono_e (Nat.zero_le _) (disc_bindT (e2 := 0) (discX_jOpsOC G k h47 _ _).disc ?_)
  refine disc_mono_e (Nat.zero_le _) (disc_ebind_fork (cA := fun r : List SlotProof × SlotCursor => r.2.tr.counter.toNat)
    (discX_post (cA := eC fun r : List SlotProof × SlotCursor => r.2.tr.counter.toNat) _
      (discX_proveLoopOC G k h47 _ _ _ _ _ _ _ _ _ C.input.lay.ns 0 _) fun m hm => ?_) (fun sr hsr => ?_) (le_refl _))
  · revert hm
    generalize (proveLoopOC (L := L) _ _ _ _ _ _ _ _ _ C.input.lay.ns 0 _).run G = x
    cases x with
    | error e => intro hm; cases hm
    | ok a => intro hm; exact hm
  · have hlen : sr.1.length = C.input.lay.ns := by
      rw [OC.run_bind] at hsr
      exact allRet_run G (proveLoopOC_len _ _ _ _ _ _ _ _ _ C.input.lay.ns 0 _) sr
        (liftLocalJ_ok _ _ _ hsr)
    refine disc_mono_e (by rw [hlen]; omega) (disc_ebind (e2 := 0)
      (discX_jcStSlotsLoopOC G k h47 _ _ _ _ _ _ [] 0 sr.1 {} [] _).disc fun native _ => ?_)
    refine disc_ebind (e1 := 0) (e2 := 0) (cA := fun r : SlotCursor => r.tr.counter.toNat)
      (disc_ret _ fun m hm => ?_) fun r _ => ?_
    · revert hm
      unfold readSlots
      split
      · intro hm; exact (Option.some.inj hm).symm
      · intro hm; cases hm
    refine disc_ebind (e1 := 0) (e2 := 0) (disc_openMAHOC (lrV2OC (L := L)) G k h47 U hbij C.stageTag hlo hn 4
      C.input.lay.ns _ _ _ _ _ _ _ _ _ _ C.input.lay.logN lr' q C.input.lay.aRows C.input.lay.hRows _ _ _ _ false _ r
      hns hTA (hTH _) rfl rfl hcA hcA rfl rfl) fun opened _ => ?_
    refine disc_mono_e (Nat.zero_le _) (disc_ebind_forkU (discU_checkTokenEpOC G k h47 _ _ _ _) (fun _ _ => ?_)
      (show 1 + (C.input.geo.epDataRows + epMaskRows) ≤ rhosBd C.input.geo.epRows
        (groupZclaims (r.acc.claims.inp.map toZClaim) C.input.geo.epRows C.input.pub.epLogN) + idxSq eq eq by
          have := one_le_idxSq eq heq
          unfold rhosBd
          omega))
    refine disc_ebind_forkU (e := rhosBd C.input.geo.epRows
        (groupZclaims (r.acc.claims.inp.map toZClaim) C.input.geo.epRows C.input.pub.epLogN) + idxSq eq eq)
      (discU_pcsStoredOC G k h47 _ _ _ _ _ _) (fun close _ => ?_)
      (le_of_eq (stored_eq _ _ _ _ _ _ hTT rfl hcT))
    refine disc_mono_e (Nat.le_add_right _ _) (disc_ebind (e2 := 0) (discX_pcsAtOC (lrV2OC (L := L)) G k h47 C.stageTag hlo hn
      _ elr eq _ _ _ close _).disc fun afterToken _ => ?_)
    refine disc_ret _ fun m hm => ?_
    revert hm
    split
    · intro hm; cases hm
    · intro hm; exact (Option.some.inj hm).symm

end Stage

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a query count; premise: `256`; conclusion: its index draw squeezes `64` times and at least
once; failure control: at `0` queries it squeezes nothing (the positivity premise of `one_le_idxSq` is needed). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises q := q = 256
  honestAccepts q := idxSq q q = 64 ∧ 1 ≤ idxSq q q ∧ ¬ (1 ≤ idxSq 0 0)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(256 : ℕ), rfl, by decide, one_le_idxSq 256 (by omega), by decide⟩

end ZK60.Lib.SegmentRun.JHonest.FreshIncJ
