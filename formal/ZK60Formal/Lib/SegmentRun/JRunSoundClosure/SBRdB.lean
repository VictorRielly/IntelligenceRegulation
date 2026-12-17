/-
Profile J v2 (D109), lane J7b, the block side of the later windows at the SUV seal, ruling (b) on FINDING J7b-hR1 at
the block (cut at the block anchor's own label): **the labelled two-cut block claim reader** (the position lane's
checked draft, re-checked and gated here).

The block's later chain reads its first rung's claim terms from the window log, as the census does (`SBLb.tsLCL`),
but through the block's nest of transcripts: the tower header's first absorb names the plan context's state under the
header's own keyed label `b6b-native-rung-parent`; the plan absorbs the anchor's state; the anchor absorbs the outer
run's state (after the bind's draws) under `b6b-outer-state`, keyed by the block key.

* **`anchorLabel kO`**, **`anchorAt kO hdr`** (the anchor's state position read only under the block anchor's own
  keyed label), `anchorAt_abs`, `anchorAt_some`;
* **`parentRead`** (trace the plan and the anchor, then cut the log a second time under the anchor label and trace
  the run), **`tsRead`** (the outer cut under the header's own label, `SBLb.oRdL`), **`tsRead_run`** (on an extended
  run log the terms read the base computation's log);
* **`chain_in_labelcut`**, **`parentRead_of_chains`**: both labelled cuts recover the run-chain reader from logged
  plan / anchor / run chains (`FirstCtOrd.chains_in_cut`, `FirstCtRun.trRd_some`), outside the existing fresh-hit
  event and collisions; no new prediction event;
* **`tsRead_frozen`**, **`blockTs`** (the block terms: `J.childX` on the run chain, then `LaterHrd.tsOfJ`),
  **`blockTs_frozen`** (`SBXj.TsFrozenG` at the draws-free nine-absorb tower header `SBXn.childXH 9`, from
  `SBLb.tsFrozenG_oRdL`).

No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a header whose position `1` absorbs under the anchor label the reader
returns that digest; failure control: under another label it returns nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLb
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtOrd
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRun
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHrd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRdB

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block (BlockParams)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JTower (JFirst SxJ)
open ZK60.B6b.TowerExec (keyBytes WTerm)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (absAny absAny_of_absK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR trRd)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRun (trRd_some)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLb (absAtL oRdL)

/-- The keyed state absorb in the block bind's own anchor chain. -/
def anchorLabel (kO : Dig) : List UInt8 := keyBytes (some kO) ++ ascii "b6b-outer-state"

/-- Read only the block-state position under the block anchor's own keyed label. -/
def anchorAt (kO : Dig) (hdr : List (TItem × Dig)) : Option Dig := do
  match absAtL hdr 1 with
  | some (lbl, m) => if lbl = anchorLabel kO then digOf? m else none
  | none => none

theorem anchorAt_abs (kO : Dig) (hdr : List (TItem × Dig)) (m : List UInt8) (d : Dig)
    (h : hdr[1]? = some (TItem.absorb (anchorLabel kO) m, d)) :
    anchorAt kO hdr = digOf? m := by
  unfold anchorAt absAtL
  rw [h]
  simp only [↓reduceIte]

theorem anchorAt_some (kO : Dig) (hdr : List (TItem × Dig)) (r : Dig)
    (h : anchorAt kO hdr = some r) : absAtR hdr 1 = some r := by
  unfold anchorAt absAtL at h
  cases he : hdr[1]? with
  | none => rw [he] at h; cases h
  | some e =>
    obtain ⟨it, d⟩ := e
    rw [he] at h
    cases it with
    | squeeze c => cases h
    | absorb lbl m =>
      change (if lbl = anchorLabel kO then digOf? m else none) = some r at h
      split_ifs at h with hl
      unfold absAtR
      rw [he]
      exact h

section Read

variable {L : ℕ} {ι It β : Type} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem)

/-- Trace the plan and anchor, then read the run behind a second, labelled block-state cut. -/
def parentRead (kO : Dig) (f : ℕ) (xr : List (TItem × Dig) → Option β)
    (P : List (QB L × Dig)) (r : Dig) : Option β := do
  (trRd C toT P f r).bind fun Lp =>
    (absAtR Lp 0).bind fun a =>
      (trRd C toT P f a).bind fun La =>
        (anchorAt kO La).bind fun b =>
          (trRd C toT (cutAt (absK (anchorLabel kO)) b P) f b).bind xr

/-- The outer cut uses the tower parent's own header label; the inner reader uses the block anchor label. -/
noncomputable def tsRead {K Qc γ : Type} (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ)
    (xr : List (TItem × Dig) → Option β) (g : β → List WTerm)
    (P : List (QB L × Dig)) (xθ : List (TItem × Dig) × (Qc → K)) : List WTerm :=
  ((oRdL A (parentRead C toT kO f xr) none P (absAtL xθ.1 0)).map g).getD []

/-- On an extended run log, the terms use the base computation's log and the header's own labelled cut. -/
theorem tsRead_run {K Qc γ : Type} (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ)
    (xr : List (TItem × Dig) → Option β) (g : β → List WTerm) (G : QB L → Dig)
    (R : List (QB L × Dig)) (hdr : List (TItem × Dig)) (θ : Qc → K) (lbl : List UInt8) (r d : Dig)
    (h : hdr[0]? = some (TItem.absorb lbl r.toList, d)) :
    tsRead C toT A kO f xr g ((A.runLog G).2 ++ R) (hdr, θ)
      = ((parentRead C toT kO f xr (cutAt (absK lbl) r (A.runLog G).2) r).map g).getD [] := by
  unfold tsRead oRdL absAtL
  rw [h]
  change ((SBLb.cutRdL A (parentRead C toT kO f xr) none ((A.runLog G).2 ++ R)
    (lbl, r.toList)).map g).getD [] = _
  unfold SBLb.cutRdL
  dsimp only
  rw [digOf?_toList, proverLog_runLog]


end Read

section Order

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) {ι : Type} (st : ι → QB L) (hinj : Function.Injective st)
  (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- A logged chain remains in a labelled cut of a held prefix, under the existing freshness guard. -/
theorem chain_in_labelcut (G : QB L → Dig) (Lg Pc : List (QB L × Dig))
    (hP : ∀ e ∈ Lg, e.2 = G e.1) (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) Lg)
    (hpre : Pc <+: Lg) (lbl : List UInt8) (c : ι)
    {τ : List (ItF R Ks L × Dig)} {qs : List (QB L)}
    (hc : ((forestJ R Ks L st hinj hst).toEnc c).Chain G τ qs)
    (hq : ∀ y ∈ qs, y ∈ Pc.map Prod.fst) :
    ∀ y ∈ qs, y ∈ (cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc c).lastD G τ) Pc).map Prod.fst := by
  by_cases hex : ∃ e ∈ Pc, absK lbl e.1 = some (((forestJ R Ks L st hinj hst).toEnc c).lastD G τ)
  · obtain ⟨t, e, ht, hab, hcut⟩ := cutAt_some (absK lbl) _ Pc hex
    rw [hcut]
    obtain ⟨rest, rfl⟩ := hpre
    have htl : t < Pc.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at ht
      cases ht
    have ht' : (Pc ++ rest)[t]? = some e := by
      rw [List.getElem?_append_left htl]
      exact ht
    have hq' : ∀ y ∈ qs, y ∈ (Pc ++ rest).map Prod.fst := by
      intro y hy
      rw [List.map_append]
      exact List.mem_append_left _ (hq y hy)
    have h := chain_before_abs (forestJ R Ks L st hinj hst) absAny G hP hng c hc hq' ht'
      (absAny_of_absK lbl e.1 _ hab)
    rw [List.take_append_of_le_length htl.le] at h
    exact h
  · rw [cutAt_none (absK lbl) _ Pc hex]
    exact hq

/-- Both labelled cuts recover the run-chain reader, with no extra prediction event. -/
theorem parentRead_of_chains {β : Type} (kO : Dig) (f : ℕ) (xr : List (TItem × Dig) → Option β)
    (G : QB L → Dig) (P : List (QB L × Dig))
    (hP : ∀ e ∈ P, e.2 = G e.1) (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) P) (hnc : NoCollL P)
    (lbl : List UInt8) (cp ca cr : ι)
    {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain G τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ P.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ P.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ P.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) 0
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD G τa))
    (hiA : anchorAt kO (τa.map (toTE (toTFK R Ks L off)))
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD G τr))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f) :
    parentRead (forestJ R Ks L st hinj hst) (toTFK R Ks L off) kO f xr
      (cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp) P)
      (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp)
      = xr (τr.map (toTE (toTFK R Ks L off))) := by
  have hiA' := anchorAt_some kO _ _ hiA
  obtain ⟨hqp0, hqa0, hqr0⟩ := chains_in_cut R Ks off st hinj hst G hP hng lbl 0 1 cp ca cr
    hp ha hr hqp hqa hqr hiP hiA'
  let Pc := cutAt (absK lbl) (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp) P
  have hpc : Pc <+: P := List.take_prefix _ _
  have hP0 : ∀ e ∈ Pc, e.2 = G e.1 := fun e he => hP e (hpc.subset he)
  have hnc0 : NoCollL Pc := noColl_sub (fun e he => hpc.subset he) hnc
  have htp := trRd_some (forestJ R Ks L st hinj hst) (toTFK R Ks L off) G hP0 hnc0 cp hp hqp0 f hfp
  have hta := trRd_some (forestJ R Ks L st hinj hst) (toTFK R Ks L off) G hP0 hnc0 ca ha hqa0 f hfa
  have hqri := chain_in_labelcut R Ks st hinj hst G P Pc hP hng hpc (anchorLabel kO) cr hr hqr0
  let Pi := cutAt (absK (anchorLabel kO)) (((forestJ R Ks L st hinj hst).toEnc cr).lastD G τr) Pc
  have hpi : Pi <+: Pc := List.take_prefix _ _
  have hPi : ∀ e ∈ Pi, e.2 = G e.1 := fun e he => hP0 e (hpi.subset he)
  have hnci : NoCollL Pi := noColl_sub (fun e he => hpi.subset he) hnc0
  have htr := trRd_some (forestJ R Ks L st hinj hst) (toTFK R Ks L off) G hPi hnci cr hr hqri f hfr
  unfold parentRead
  rw [htp, Option.bind_some, hiP, Option.bind_some, hta, Option.bind_some, hiA, Option.bind_some, htr,
    Option.bind_some]

end Order

section Frozen

variable {L : ℕ} {K Qc β γ : Type} [Field K] [Fintype K] [DecidableEq K]
  {ι It : Type} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem)
  (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ) (xr : List (TItem × Dig) → Option β) (g : β → List WTerm)
  (Wc : UInt64 → ℕ) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- The composed block reader is frozen at the native tower's nine-absorb header. -/
theorem tsRead_frozen :
    SBXj.TsFrozenG (K := K) (Qc := Qc) (xF := SBXn.childXH 9 Wc)
      (tsRead C toT A kO f xr g) Wf R Ks off st hinj hst hW hW64 9 :=
  SBLb.tsFrozenG_oRdL A (parentRead C toT kO f xr) none (fun o => (o.map g).getD [])
    0 9 (by decide) Wc R Ks st hinj hst off Wf hW hW64

end Frozen

section Block

variable {L wT : ℕ} {K μ ν M₁ M₂ γ : Type}
  [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] [Fintype μ]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (J : JFirst K μ ν (Fin wT) M₁ M₂ SxJ (QB L))
  {ι It : Type} (C : ChainEncF ι It (QB L) Dig) (toT : It → TItem)
  (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ) (P : BlockParams) (kr width : ℕ) (az : Bool)

/-- The block claim terms: recover the bind's statement and draws, map its claims, and batch at those draws. -/
noncomputable def blockTs (Pl : List (QB L × Dig))
    (xθ : List (TItem × Dig) × (Fin wT → K)) : List WTerm :=
  tsRead C toT A kO f J.childX (JTowerSound.LaterHrd.tsOfJ U hbij P kr width az) Pl xθ

variable (Wc : UInt64 → ℕ) (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- The block's weighted-claim reader is frozen at the actual first tower header length. -/
theorem blockTs_frozen :
    SBXj.TsFrozenG (K := K) (Qc := Fin wT) (xF := SBXn.childXH 9 Wc)
      (blockTs U hbij J C toT A kO f P kr width az) Wf R Ks off st hinj hst hW hW64 9 :=
  tsRead_frozen C toT A kO f J.childX (JTowerSound.LaterHrd.tsOfJ U hbij P kr width az)
    Wc R Ks st hinj hst off Wf hW hW64

end Block

/-- A header with a placeholder before the anchor-state position. -/
def readerHdr (lbl : List UInt8) : List (TItem × Dig) :=
  [(.absorb [] [], zeroDig), (.absorb lbl zeroDig.toList, zeroDig)]

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises kO := anchorLabel kO ≠ []
  honestAccepts kO := anchorAt kO (readerHdr (anchorLabel kO)) = some zeroDig
    ∧ anchorAt kO (readerHdr []) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨zeroDig, ?_, ?_, ?_⟩
  · change anchorLabel zeroDig ≠ []
    decide +kernel
  · rw [anchorAt_abs zeroDig _ _ zeroDig rfl, digOf?_toList]
  · decide +kernel

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRdB
