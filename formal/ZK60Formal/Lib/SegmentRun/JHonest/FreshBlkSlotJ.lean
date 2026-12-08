/-
J8 completeness, the squeeze-freshness premise, part 12 (item 2 (e), piece 3 of the session-43 plan): **the block
verifier's slot loop advances exactly as the block prover's**.

The block stage re-runs its slots with the BLOCK verifier loop (`SrcRep.jcSlotsLoopOC`, read at the block parameters
`P`), while the prover's loop (`QLSlot.proveLoopOC`) runs at `atLog P P.endpointLogN`, which IS `P` (structure eta).

* **`discX_jcSlotStepOC`** (through `SrcSkip.jcJSlotStepX_okD`) (one block slot: exactly `slotSq P s`), **`discX_jcSlotsLoopOC`**
  (`loopSq P (fun _ => P.endpointLogN)` over the slot list's length), **`discX_blockSlotsOC`** (the stage's wrapper);
  `atLog_self` (`atLog P P.endpointLogN = P`), `slotSq_atLog_self`;
* for the tower (piece 5): **`logBelow_of_repPK`** (a key-filtered replay `TailKs.RepPK Ks` from a transcript whose key
  is not `k`, with `k ∈ Ks`, asks no squeeze under `k`, whatever it returns).

So the block prover's slot loop (a fork from `tH`) and the block verifier's loop from the SAME `tH` end at the same
counter whenever the prover produced as many slots as the verifier reads (`QLBlockB.proveLoopOC_len`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the empty block slot loop advances nothing from the toy start; failure
control: it does NOT advance at least `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshSlotJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLBlock

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshBlkSlotJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jSlotClaims)
open ZK60.HonestClassify (slotN)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.FreshLogJ
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ
open ZK60.Lib.SegmentRun.JHonest.FreshSlotJ (slotSq loopSq svC discX_jcScVerifyOC discX_post)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC jcChVecOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcRep (jcScVerifyOC jcSlotStepX jcClaimed jcJSlotStepX jcSlotStepOC
  jcSlotsLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcJSlotStepX_okD)
open ZK60.Lib.SegmentRun.JPrivacy.QLBlock (blockSlotsOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailKs (RepPK fKs jOpsOC_allQ_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (allQ_log)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. The parameters -/

theorem atLog_self (P : BlockParams) : atLog P P.endpointLogN = P := rfl

theorem slotSq_atLog_self (P : BlockParams) (s : ℕ) : slotSq (atLog P P.endpointLogN) s = slotSq P s := by
  rw [atLog_self]

/-! ## 2. The block verifier's slot -/

section Verifier

variable {L : ℕ} (G : QB L → Dig) (k : Option Dig) (h47 : 47 ≤ L)

include h47

/-- **One block verifier slot advances exactly `slotSq`.** -/
theorem discX_jcSlotStepOC (P : BlockParams) (kb s : ℕ) (hist : Hist) (sp : SlotProof) (acc : Acc) (t : Tr) :
    DiscX k G t.counter.toNat (slotSq P s)
      (eC fun r : SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
      (jcSlotStepOC P kb s hist sp acc t) := by
  unfold jcSlotStepOC slotSq
  refine discX_d_eq (show P.draws s + (0 + (1 + (0 + (slotN P s + (0 + 0))))) = P.draws s + 1 + slotN P s by omega)
    (discX_bindT (discX_jcChVecOC G k h47 t _) ?_)
  refine discX_bindT (discX_jcAbOC G k h47 _ _ _) (discX_bindT (discX_jcSqOC G k h47 _) ?_)
  refine discX_bindT (discX_jcAbOC G k h47 _ _ _) ?_
  refine discX_bind (discX_jcScVerifyOC G k h47 _ _ _ _ _) fun m' hm' => ?_
  revert hm'
  generalize hsv : (jcScVerifyOC (L := L) _ _ _ sp.rounds _).run G = sv
  intro hm'
  rw [OC.run_bind] at hm'
  generalize hx : jcJSlotStepX P kb s hist sp acc _ _ sv _ = x at hm'
  cases x with
  | error e => cases hm'
  | ok v =>
    obtain ⟨r, a, new, t'⟩ := v
    obtain ⟨ht', w, hw⟩ := jcJSlotStepX_okD P kb s hist sp acc _ _ sv _ r a new t' hx
    refine ⟨sv.2.counter.toNat, by unfold svC; rw [hw], ?_⟩
    refine discX_bindT (discX_jcAbOC G k h47 _ _ _) (discX_ret _ fun m hm => ?_)
    revert hm
    generalize hx' : jcJSlotStepX P kb s hist sp acc _ _ sv _ = x'
    cases x' with
    | error e => intro hm; cases hm
    | ok v' =>
      obtain ⟨r', a', new', t''⟩ := v'
      obtain ⟨ht'', -⟩ := jcJSlotStepX_okD P kb s hist sp acc _ _ sv _ r' a' new' t'' hx'
      intro hm
      rw [← ht'']
      exact (Option.some.inj hm).symm

/-- **The block verifier's slot loop advances exactly the prover's `loopSq`** over its slot list's length. -/
theorem discX_jcSlotsLoopOC (P : BlockParams) (kb : ℕ) (b g a : Fp2) :
    ∀ (recs : List SlotRec) (s : ℕ) (sps : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr),
      DiscX k G t.counter.toNat (loopSq P (fun _ => P.endpointLogN) sps.length s)
        (eC fun r : List SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
        (jcSlotsLoopOC P kb b g a recs s sps acc ios t)
  | recs, s, [], acc, ios, t => discX_ret _ fun _ hm => (Option.some.inj hm).symm
  | recs, s, sp :: sps, acc, ios, t => by
    rw [jcSlotsLoopOC]
    refine discX_d_eq (show slotSq P s + loopSq P (fun _ => P.endpointLogN) sps.length (s + 1)
      = loopSq P (fun _ => P.endpointLogN) (sp :: sps).length s by
        simp only [List.length_cons, loopSq, slotSq_atLog_self])
      (discX_bind (discX_jcSlotStepOC G k h47 _ _ _ _ sp acc t) fun m' hm' => ?_)
    revert hm'
    generalize (jcSlotStepOC (L := L) P kb s (histOf b g a recs) sp acc t).run G = x
    cases x with
    | error e => intro hm'; cases hm'
    | ok v =>
      obtain ⟨r, acc', new, t'⟩ := v
      intro _
      exact ⟨t'.counter.toNat, rfl, discX_jcSlotsLoopOC P kb b g a (recs ++ [r]) (s + 1) sps acc' (ios ++ new) t'⟩

/-- **The block stage's verifier slot wrapper** (`QLBlock.blockSlotsOC`). -/
theorem discX_blockSlotsOC (P : BlockParams) (kb : ℕ) (bga : Fp2 × Fp2 × Fp2) (slots : List SlotProof) (tH : Tr) :
    DiscX k G tH.counter.toNat (loopSq P (fun _ => P.endpointLogN) slots.length 0)
      (eC fun r : (Fp2 × Fp2 × Fp2) × List SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.2.counter.toNat)
      (blockSlotsOC P kb bga slots tH) := by
  unfold blockSlotsOC
  refine discX_post _ (discX_jcSlotsLoopOC G k h47 P kb _ _ _ [] 0 slots {} [] tH) fun m hm => ?_
  revert hm
  generalize (jcSlotsLoopOC (L := L) P kb bga.1 bga.2.1 bga.2.2 [] 0 slots {} [] tH).run G = x
  cases x with
  | error e => intro hm; cases hm
  | ok v => intro hm; exact hm

end Verifier

/-! ## 3. Key-filtered replays from another key (for the tower, piece 5) -/

section Key

variable {L : ℕ} {α : Type} (G : QB L → Dig) {k : Option Dig}

/-- **A key-filtered replay from a transcript whose key is not `k` asks NO squeeze under `k`**, whatever it returns:
the log's entries under the keys of `Ks ∋ k` are a replay prefix from `t`, all under `t.key`. -/
theorem logBelow_of_repPK (Ks : Option Dig → Prop) [DecidablePred Ks] (hk : Ks k) {x : OC (QB L) Dig α} {t : Tr}
    {ops : List Op} {ok : α → Prop} {out : α → Tr} (h : RepPK Ks G x t ops ok out) (ht : t.key ≠ k) (m : ℕ) :
    LogBelow k m G x := by
  intro q hq hqk _
  exfalso
  unfold OC.queries at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  obtain ⟨n, hn⟩ := h.pfx
  have he' : e ∈ fKs Ks (x.runLog G).2 := by
    refine List.mem_filter.mpr ⟨he, ?_⟩
    simp only [decide_eq_true_eq]
    rw [hqk]
    exact hk
  rw [hn] at he'
  have hkey := allQ_log G (jOpsOC_allQ_key t (ops.take n)) e he'
  exact ht (by rw [← hkey]; exact hqk)

end Key

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a start transcript; premise: it is the toy start; conclusion: the empty block slot loop
advances exactly `0` from it at every block parameters; failure control: NOT at least `1`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := t = toyT
  honestAccepts t := ∀ (P : BlockParams),
    DiscX (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 0
      (eC fun r : List SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
      (jcSlotsLoopOC P 0 Fp2.zero Fp2.zero Fp2.zero [] 0 [] {} [] t) ∧
    ¬ Disc (L := 64) t.key (fun _ => zeroDig) t.counter.toNat 1
      (eC fun r : List SlotRec × Acc × List (Lane × TermClaim) × Tr => r.2.2.2.counter.toNat)
      (jcSlotsLoopOC P 0 Fp2.zero Fp2.zero Fp2.zero [] 0 [] {} [] t)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨toyT, rfl, fun P => ⟨discX_jcSlotsLoopOC (L := 64) (fun _ => zeroDig) toyT.key (by omega) P 0 _ _ _ [] 0 []
    {} [] toyT, fun h => ?_⟩⟩
  have h0 : toyT.counter.toNat = 0 := rfl
  obtain ⟨h1, h2, -⟩ := h (toyT.counter.toNat) rfl (by
    show toyT.counter.toNat + 0 < 2 ^ 64
    omega)
  omega

end ZK60.Lib.SegmentRun.JHonest.FreshBlkSlotJ
