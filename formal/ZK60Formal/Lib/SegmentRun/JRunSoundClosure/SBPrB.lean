/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), the reader fact at the block, part 1
(generic): **the labelled two-cut block reader on the block prover's log returns the run chain's reading**, outside the
window guards of ANY extension of that log.

The block claim reader `SBKr.tsLB` is `SBRdB.blockTs`, i.e. `SBRdB.tsRead` at the block prover `A`, applied to the
window log `(A.runLog G).2 ++ Rl`. The provider holds the guards (no fresh guess `guessTgtJ`, no collision) on the
window log only; here they move to the prover's log, which is a prefix of it, and the reader is evaluated there:

* **`freshHitQ_pfx`**: a fresh hit on a prefix is a fresh hit on the whole log (so no fresh hit on the window log
  means none on the prover's log);
* **`anchorAt_std`**, **`anchorAt_chain`**: the block anchor chain (items `TermPos.anchorOps key t` under the block
  key) carries, at its position `1` and under the anchor's own keyed label `SBRdB.anchorLabel`, the outer state
  `t.state` (the labelled twin of `RungChJ.jcBindBlockOC_chains`' unlabelled `absAtR` conjunct);
* **`tsRead_chains`**: at a header whose position `0` absorbs, under a label `lbl`, the plan chain's last digest, the
  reader on the window log is the extractor `xr` on the run chain's reading, when the plan, anchor and run chains
  have their queries in the prover's log, the plan's position `0` absorbs the anchor's last digest, the anchor's
  labelled position `1` the run chain's last digest, and the fuel covers the three chains
  (`SBRdB.tsRead_run`, `SBRdB.parentRead_of_chains` on the prover's log);
* **`blockTs_chains`**: the same at the block terms `SBRdB.blockTs`: when the rung's `childX` reads `(x, θ)` on the
  run chain and `LaterHrd.tsOfJ` returns `ts` there, the reader returns `ts`.

Premises: the window guards (the provider's antecedents), the three chains and their links (facts of the verifier's
deterministic run, discharged at S on every trace in the next part), the header's first absorb, `hcx`, `hts`. None
carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-entry log whose second entry is a fresh hit (its answer named
before it was asked) has a fresh hit at its extension by one more entry (`freshHitQ_pfx` instantiated); failure
control: the one-entry prefix has none.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRdB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungChJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPrB

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block (BlockParams)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JTower (JFirst SxJ toTK)
open ZK60.B6b.TowerExec (keyBytes WTerm NIt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ noColl_sub)

/-! ## 1. Fresh hits on a prefix -/

section Pfx

variable {Q D : Type}

/-- **A fresh hit on a prefix is a fresh hit on the whole log.** -/
theorem freshHitQ_pfx (F : List (Q × D) → Q → Finset D) {Lg Lg' : List (Q × D)} (h : FreshHitQ F Lg)
    (hp : Lg <+: Lg') : FreshHitQ F Lg' := by
  obtain ⟨t, e, h1, h2, h3⟩ := h
  obtain ⟨R, rfl⟩ := hp
  have ht : t < Lg.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h1
    cases h1
  refine ⟨t, e, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left ht]
    exact h1
  · rw [List.take_append_of_le_length ht.le]
    exact h2
  · rw [List.take_append_of_le_length ht.le]
    exact h3

end Pfx

/-! ## 2. The anchor's labelled position -/

section Anc

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)

/-- **The anchor reader at a keyed outer-state absorb** reads its data as a digest. -/
theorem anchorAt_std (τ : List (ItF R Ks L × Dig)) (it : ItF R Ks L) (d : Dig) (h : τ[1]? = some (it, d))
    (kO : Dig) (x : List UInt8) (hit : it.1.1 = NIt.std (some kO) (.absorb (ascii "b6b-outer-state") x)) :
    SBRdB.anchorAt kO (τ.map (toTE (toTFK R Ks L off))) = digOf? x := by
  apply SBRdB.anchorAt_abs kO _ x d
  rw [List.getElem?_map, h]
  simp only [Option.map_some, toTE, toTFK, toTK, hit]
  rfl

variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **The block anchor chain's labelled position `1` is the outer state.** -/
theorem anchorAt_chain (H : QB L → Dig) (cA : ι) (hdsA : List (ItF R Ks L)) (kO key : Dig) (t : Tr)
    (hhA : hdsA.map (fun x => x.1.1)
      = (ZK60.Exec.opItems 0 (TermPos.anchorOps key t)).map (NIt.std (some kO))) :
    SBRdB.anchorAt kO ((((forestJ R Ks L st hinj hst).toEnc cA).chainFrom H [] hdsA).map
      (toTE (toTFK R Ks L off))) = some t.state := by
  obtain ⟨b, hb, hfb⟩ := RungChJ.getElem?_of_map_eq hhA 1 _ rfl
  obtain ⟨d, hd⟩ := RungChJ.chainFrom_getElem? ((forestJ R Ks L st hinj hst).toEnc cA) H hdsA 1 b hb
  rw [anchorAt_std R Ks off _ b d hd kO _ hfb, digOf?_toList]

end Anc

/-! ## 3. The reader on the prover's log -/

section Main

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)

/-- **THE READER ON THE PROVER'S LOG RETURNS THE RUN CHAIN'S READING** (module header). -/
theorem tsRead_chains {K Qc β γ : Type} (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ)
    (xr : List (TItem × Dig) → Option β) (g : β → List WTerm) (G : QB L → Dig) (Rl : List (QB L × Dig))
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) ((A.runLog G).2 ++ Rl))
    (hnc : NoCollL ((A.runLog G).2 ++ Rl))
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain G τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog G).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog G).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog G).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) 0
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD G τa))
    (hiA : SBRdB.anchorAt kO (τa.map (toTE (toTFK R Ks L off)))
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD G τr))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f)
    (hdr : List (TItem × Dig)) (θ : Qc → K) (lbl : List UInt8) (d : Dig)
    (h0 : hdr[0]? = some (TItem.absorb lbl (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp).toList, d)) :
    SBRdB.tsRead (forestJ R Ks L st hinj hst) (toTFK R Ks L off) A kO f xr g ((A.runLog G).2 ++ Rl) (hdr, θ)
      = ((xr (τr.map (toTE (toTFK R Ks L off)))).map g).getD [] := by
  rw [SBRdB.tsRead_run (forestJ R Ks L st hinj hst) (toTFK R Ks L off) A kO f xr g G Rl hdr θ lbl _ d h0,
    SBRdB.parentRead_of_chains R Ks off st hinj hst kO f xr G (A.runLog G).2 (OC.runLog_answer G A)
      (fun h => hng (freshHitQ_pfx _ h (List.prefix_append _ _)))
      (noColl_sub (fun e he => List.mem_append_left _ he) hnc) lbl cp ca cr hp ha hr hqp hqa hqr hiP hiA hfp hfa hfr]

variable {wT : ℕ} {K μ ν M₁ M₂ γ : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] [Fintype μ]
  (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **THE BLOCK TERMS ON THE WINDOW LOG ARE THE RUN CHAIN'S** (module header): `tsRead_chains` at `SBRdB.blockTs`,
with the rung's statement on the run chain (`hcx`) and its claim terms there (`hts`). -/
theorem blockTs_chains (J : JFirst K μ ν (Fin wT) M₁ M₂ SxJ (QB L)) (A : OC (QB L) Dig γ) (kO : Dig) (f : ℕ)
    (P : BlockParams) (kr width : ℕ) (az : Bool) (G : QB L → Dig) (Rl : List (QB L × Dig))
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) ((A.runLog G).2 ++ Rl))
    (hnc : NoCollL ((A.runLog G).2 ++ Rl))
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain G τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog G).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog G).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog G).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) 0
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD G τa))
    (hiA : SBRdB.anchorAt kO (τa.map (toTE (toTFK R Ks L off)))
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD G τr))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f)
    (hdr : List (TItem × Dig)) (θ : Fin wT → K) (lbl : List UInt8) (d : Dig)
    (h0 : hdr[0]? = some (TItem.absorb lbl (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp).toList, d))
    (xθ : SxJ × (Fin wT → K)) (hcx : J.childX (τr.map (toTE (toTFK R Ks L off))) = some xθ)
    (ts : List WTerm) (hts : JTowerSound.LaterHrd.tsOfJ U hbij P kr width az xθ = ts) :
    SBRdB.blockTs U hbij J (forestJ R Ks L st hinj hst) (toTFK R Ks L off) A kO f P kr width az
      ((A.runLog G).2 ++ Rl) (hdr, θ) = ts := by
  unfold SBRdB.blockTs
  rw [tsRead_chains R Ks off st hinj hst A kO f J.childX _ G Rl hng hnc cp ca cr hp ha hr hqp hqa hqr hiP hiA hfp
    hfa hfr hdr θ lbl d h0, hcx, Option.map_some, Option.getD_some, hts]

end Main

/-! ## Non-vacuity -/

/-- The fixture log: query `0` answered `1`, then query `1` (answer `0`) whose answer `0` was named by the first entry
before query `1` was asked. -/
def fxLogPr : List (Fin 2 × Fin 2) := [(0, 1), (1, 0)]

/-- The fixture's named set: after a nonempty log, the digest `0`. -/
def fxFPr (P : List (Fin 2 × Fin 2)) (_ : Fin 2) : Finset (Fin 2) := if P = [] then ∅ else {0}

/-- A fresh hit on the fixture log moves to its extension by one entry; failure control: the one-entry prefix has
none. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (Fin 2 × Fin 2)
  premises Lg := Lg = fxLogPr
  honestAccepts Lg := FreshHitQ fxFPr (Lg ++ [(0, 0)]) ∧ ¬ FreshHitQ fxFPr (Lg.take 1)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨fxLogPr, rfl, ?_, ?_⟩
  · apply freshHitQ_pfx fxFPr (Lg := fxLogPr) _ (List.prefix_append _ _)
    refine ⟨1, (1, 0), rfl, by decide, by decide⟩
  · rintro ⟨t, e, h1, -, h3⟩
    rcases t with _ | t
    · have he : e = (0, 1) := by
        have h : (fxLogPr.take 1)[0]? = some ((0 : Fin 2), (1 : Fin 2)) := rfl
        rw [h] at h1
        exact (Option.some.inj h1).symm
      subst he
      revert h3
      decide
    · have h : (fxLogPr.take 1)[t + 1]? = none := by
        rw [List.getElem?_eq_none]
        simp [fxLogPr]
      rw [h] at h1
      cases h1

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPrB
