/-
The accumulator's challenge and scalar lists along J's slot loop (item 2 of the J8 lane record, session 13): every
successful slot appends exactly its challenge `c` to `acc.cs` and its slot data's scalar to `acc.scalars`. This is
what the hosted slots' claimed sums read (OUT-C slots `2`, `4` host the private sums of slots `1`, `3`).

* `slotProve_acc`: the honest prover's slot appends `c` and `D.scalar .. c` (the `slotAcc` bookkeeping).
* `jStSlotProve_accCs`: J's routed slot keeps those two lists (only the claims are rewritten).
* `advance_acc`: one step of J's loop, either branch (the selected slot's `ownSlotData` keeps the scalar).
* `InvLoopMaskArith`: `LoopMaskArith` from the edges at every reachable cursor that agrees with the source and
  satisfies an invariant the step keeps.

Non-vacuity: `slotAcc` on the empty accumulator meets `CsGrows`; failure control: the empty accumulator does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SlotAccJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run
open ZK60.Exec.StageV (atLog)
open ZK60.Circuit (GF)
open ZK60.HonestClassify
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule

/-! ## 1. One slot -/

/-- An accumulator step appends `c` to the challenge list. -/
def CsGrows (acc acc' : Acc) (c : Fp2) : Prop := acc'.cs = acc.cs ++ [c]

/-- **The honest slot appends its challenge and its scalar.** -/
theorem slotProve_acc (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (sp : SlotProof) (r : SlotRec) (acc' : Acc) (t' : Tr) (h : slotProve H P D s hist acc t = .ok (sp, r, acc', t')) :
    ∃ df, P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df ∧
      acc'.cs = acc.cs ++ [slotC H P s t] ∧
      acc'.scalars = acc.scalars ++ [D.scalar s hist acc df (slotC H P s t)] := by
  unfold slotProve at h
  split at h
  · cases h
  · rename_i df hdf
    refine ⟨df, hdf, ?_⟩
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              exact ⟨rfl, rfl⟩

/-- **J's routed slot keeps the challenge and scalar lists** of the honest slot. -/
theorem jStSlotProve_accCs (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok out) :
    ∃ sp r acc' t', slotProve H P D s hist acc t = .ok (sp, r, acc', t') ∧ out.2.2.1.cs = acc'.cs ∧
      out.2.2.1.scalars = acc'.scalars := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨sp₁, r₁, a₁, t₁, hslot, rfl, rfl⟩

/-! ## 2. One step of the loop -/

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **One step of the loop appends the slot's challenge and scalar** (at the pair the slot used: `Fp2.zero` off the
schedule's selected slots). -/
theorem advance_acc (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ pair df, (sel s = none → pair = Fp2.zero) ∧
      (atLog P (elog s)).define s (histOf beta gamma alpha before.recs)
        (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 = .ok df ∧
      next.acc.cs = before.acc.cs ++ [slotC H (atLog P (elog s)) s before.tr] ∧
      next.acc.scalars = before.acc.scalars ++
        [(D s pair).scalar s (histOf beta gamma alpha before.recs) before.acc df
          (slotC H (atLog P (elog s)) s before.tr)] := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨sp', r', acc', t', hslot, hc, hsc⟩ := jStSlotProve_accCs H _ _ none s _ _ _ r hr
    obtain ⟨df, hdf, hc', hsc'⟩ := slotProve_acc H _ _ s _ _ _ sp' r' acc' t' hslot
    refine ⟨Fp2.zero, df, fun _ => rfl, hdf, ?_, ?_⟩
    · rw [hn]; exact hc.trans hc'
    · rw [hn]; exact hsc.trans hsc'
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨sp', r', acc', t', hslot, hc, hsc⟩ := jStSlotProve_accCs H _ _ (some lane) s _ _ _ _ hj
    obtain ⟨df, hdf, hc', hsc'⟩ := slotProve_acc H _ _ s _ _ _ sp' r' acc' t' hslot
    refine ⟨pair, df, fun h => absurd h (Option.some_ne_none lane), hdf, ?_, ?_⟩
    · rw [hn]; exact hc.trans hc'
    · rw [hn]; exact hsc.trans hsc'

variable (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **`LoopMaskArith` from the edges at every reachable cursor** that agrees with the source and satisfies an
invariant `Inv` that each successful step keeps. -/
theorem invLoopMaskArith (Inv : ℕ → SlotCursor → Prop)
    (hstep : ∀ s before next sp, before.pairs.agrees prepared → Inv s before →
      advance H P elog sel (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta
        gamma alpha s before = .ok (sp, next) → Inv (s + 1) next) :
    ∀ n s before, before.pairs.agrees prepared → before.pairs.next = before.census.length → Inv s before →
    (∀ i, s ≤ i → i < s + n → ∀ cur : SlotCursor, cur.pairs.agrees prepared → cur.pairs.next = cur.census.length →
      Inv i cur → EdgeMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts i cur) →
    LoopMaskArith H P elog sel assign prepared stage beta gamma alpha S a bRe bIm uRe uIm salts n s before
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, s, before, hp, hc, hi, h => by
    refine ⟨h s le_rfl (by omega) before hp hc hi, fun sp next hadv => ?_⟩
    obtain ⟨hp', hc', -⟩ := advance_pairCounts H P elog sel
      (loopD P elog sel assign prepared stage S a bRe bIm uRe uIm salts) prepared stage beta gamma alpha
      s before next sp hp hc hadv
    exact invLoopMaskArith Inv hstep n (s + 1) next hp' hc' (hstep s before next sp hp hi hadv)
      (fun i h1 h2 cur => h i (by omega) (by omega) cur)

end Loop

/-! ## Non-vacuity -/

/-- Witness: `slotAcc` on the empty accumulator grows the challenge list by `c` (`CsGrows`); failure control: the empty
accumulator is not a growth of itself. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises c := c = Fp2.one
  honestAccepts c := CsGrows {} (slotAcc StageSlot.fixtureParams 0 {} ⟨[], fun _ => Fp2.zero, []⟩ c Fp2.zero Fp2.zero
      [] []) c ∧ ¬ CsGrows {} {} c

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨Fp2.one, rfl, rfl, fun h => List.cons_ne_nil _ _ h.symm⟩

end ZK60.Lib.SegmentRun.JHonest.SlotAccJ
