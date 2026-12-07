/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), item `hcovL`: **the bundle's `hcovL` from the windows'
coverage and, on the two rung kinds, the trace-back facts of the verifier's own run**.

`TwinJTB.J7FixedStmtVerifyDataTB.hcovL` asks, for every window `w`, that a chain of `w`'s root hashing a prefix of `w`'s
heads (past `w`'s start, its queries in a prefix `P` of the run's log, off `guessTgtJ` hits and collisions) lies in
`(wdCT Wd ctP).inW w P`: `Wd.inW w` of its items on every kind, and on `.first` / `.later` also the ranged block
predicate `ctP k P τ` (`CtInWR.ctInWR`). Here:

* `wdCT_inW_of` (generic): the `wdCT` membership from `Wd.inW` and, on the rung kinds only, `ctP`;
* **`hcovL_of`** (generic in the forest, the steps, the composite `A` and the hit predicate): the bundle's `hcovL` from
  `WinOK.cov`'s form (`hcov`) and a rung premise `hR` (`ctP` at the rung windows under `hcovL`'s own hypotheses);
* **`rung_of_tr`** (J's forest): `hR` at `ctP k := ctInWR … k.1` from `RungTr`, the trace-back facts of the verifier's
  own run at one oracle: the rung chain's position `0` absorbs, under `lbl`, the digest of a plan chain whose position
  `iP` absorbs the digest of an anchor chain whose position `iA` absorbs the digest of a run chain of length in block
  `k`'s span, all three chains' queries in the log of `A` (hence of `runF … A chs`), within the fuel `f`
  (`CtInWR.ctInWR_cov` with `OC.runLog_answer` and `OC.runLog_bind`);
* **`hcovL_J`**: the two combined, the bundle's field at any family with `WinOK.cov` and `RungTr`.

`RungTr` is a fact about the verifier's deterministic computation at one oracle (which chains it hashed and what it
absorbed), not about the adversary or a probability; no premise carries a conclusion. Whether the rung windows' heads
can be defined so that `RungTr` holds at `vOCJsF`'s output is the open question recorded in the lane record (the
plan digest is an oracle answer inside the terminal part and is not in the output).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): on a one-predicate family (`fxWd`, every `inW` true) with
`fxCtP k P _ := k = 0 ∧ P = []`, block `0`'s first-rung window holds at `([], [])` through `wdCT_inW_of` (`fxIn_ok`);
failure fixture `fxIn_fail`: block `1`'s does not, though `fxWd.inW` holds there, so the rung clause is load-bearing.
No probability bound here.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSegL
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBWd
import ZK60Formal.Lib.SegmentRun.JTowerSound.CtInWR
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSegL (wdCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.CtInWR (ctInWR ctInWR_cov)
open scoped ENNReal

/-! ## 1. Generic -/

section Gen

variable {ι It Q D α : Type}

/-- **`wdCT` membership** from `Wd.inW` and, on the two rung kinds only, the block predicate. -/
theorem wdCT_inW_of (Wd : Wins JWin5 ι It Q D α)
    (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop) (w : JWin5) (P : List (Q × D))
    (τ : List (It × D)) (h : Wd.inW w (τ.map Prod.fst))
    (hc : ∀ k j, w = .inr (k, j) → (j = .first ∨ j = .later) → ctP k P τ) :
    (wdCT Wd ctP).inW w P τ := by
  rcases w with s | ⟨k, j⟩
  · exact h
  · cases j
    all_goals first
      | exact ⟨h, hc k _ rfl (Or.inl rfl)⟩
      | exact ⟨h, hc k _ rfl (Or.inr rfl)⟩
      | exact h

/-- **THE BUNDLE'S `hcovL`** from `WinOK.cov`'s form on every window and the block predicate on the rung windows. -/
theorem hcovL_of (C : ChainEncF ι It Q D) (S : Steps It) (Wd : Wins JWin5 ι It Q D α)
    (ctP : Fin ZK60.J.blocks → List (Q × D) → List (It × D) → Prop) (A : OC Q D α) (chs : α → List (ι × List It))
    (Ng : List (Q × D) → Prop)
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap S.items))
    (hR : ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ (H : Q → D) (P : List (Q × D))
      (τ : List (It × D)) (qs : List Q) (pre : List It) (it : It) (post : List It),
      Ng (OC.runLog H (runF C S A chs)).2 → NoCollL (OC.runLog H (runF C S A chs)).2 →
      (C.toEnc (Wd.root (.inr (k, j)))).Chain H τ qs →
      Wd.heads (.inr (k, j)) (OC.run H A) = pre ++ it :: post → Wd.s (.inr (k, j)) ≤ pre.length →
      τ = (C.toEnc (Wd.root (.inr (k, j)))).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C S A chs)).2 → ctP k P τ) :
    ∀ w (H : Q → D) (P : List (Q × D)) (τ : List (It × D)) (qs : List Q) (pre : List It) (it : It) (post : List It),
      Ng (OC.runLog H (runF C S A chs)).2 → NoCollL (OC.runLog H (runF C S A chs)).2 →
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H A) = pre ++ it :: post → Wd.s w ≤ pre.length →
      τ = (C.toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF C S A chs)).2 →
      (wdCT Wd ctP).inW w P τ := by
  intro w H P τ qs pre it post hg hc hch hh hs hτ hq hP
  refine wdCT_inW_of Wd ctP w P τ ?_ ?_
  · rw [hτ, ChainEnc.chainFrom_nil_map_fst]
    exact hcov w _ pre it post hh hs
  · intro k j hw hj
    subst hw
    exact hR k j hj H P τ qs pre it post hg hc hch hh hs hτ hq hP

end Gen

/-! ## 2. The rung windows on J's forest -/

section Rung

variable {L : ℕ} {ι α : Type} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (st : ι → QB L) (hinj : Function.Injective st)
  (hst : ∀ c, decodeLink (st c).2.1 = none)
  (S : Steps (ItF R Ks L)) (Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α) (A : OC (QB L) Dig α)
  (iP iA f : ℕ) (lbl : List UInt8) (cR cT cA cP : ι) (lo hi : ℕ → ℕ)

/-- **The trace-back facts of the verifier's run at one oracle** for block `k`'s rung window `w` (root `cT`): when its
heads at `A`'s output reach past its start, the chain of their prefix absorbs at position `0`, under `lbl`, a plan
chain's digest; the plan chain absorbs at `iP` an anchor chain's digest, the anchor chain at `iA` a run chain's digest;
the three chains' queries are in `A`'s log, within the fuel `f`, and the run chain's length is in block `k`'s span. -/
def RungTr (k : Fin ZK60.J.blocks) (w : JWin5) (H : QB L → Dig) : Prop :=
  ∀ (pre : List (ItF R Ks L)) (it : ItF R Ks L) (post : List (ItF R Ks L)),
    Wd.heads w (OC.run H A) = pre ++ it :: post → Wd.s w ≤ pre.length →
    ∃ (m : List UInt8) (τp τa τr : List (ItF R Ks L × Dig)) (qsp qsa qsr : List (QB L)),
      ctMsg lbl ((((forestJ R Ks L st hinj hst).toEnc cT).chainFrom H [] (pre.flatMap S.items)).map
        (toTE (toTFK R Ks L off))) = some m
      ∧ ((forestJ R Ks L st hinj hst).toEnc cP).Chain H τp qsp
      ∧ ((forestJ R Ks L st hinj hst).toEnc cA).Chain H τa qsa
      ∧ ((forestJ R Ks L st hinj hst).toEnc cR).Chain H τr qsr
      ∧ (∀ y ∈ qsp, y ∈ (OC.runLog H A).2.map Prod.fst) ∧ (∀ y ∈ qsa, y ∈ (OC.runLog H A).2.map Prod.fst)
      ∧ (∀ y ∈ qsr, y ∈ (OC.runLog H A).2.map Prod.fst)
      ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some (((forestJ R Ks L st hinj hst).toEnc cA).lastD H τa)
      ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA = some (((forestJ R Ks L st hinj hst).toEnc cR).lastD H τr)
      ∧ digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cP).lastD H τp)
      ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f ∧ τr.length + 1 ≤ f
      ∧ lo k.1 ≤ τr.length ∧ τr.length < hi k.1

/-- `A`'s log is a prefix of `runF … A chs`'s. -/
theorem log_sub_runF (chs : α → List (ι × List (ItF R Ks L))) (H : QB L → Dig) (y : QB L)
    (hy : y ∈ (OC.runLog H A).2.map Prod.fst) :
    y ∈ (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2.map Prod.fst := by
  unfold runF
  rw [OC.runLog_bind, List.map_append]
  exact List.mem_append_left _ hy

/-- **The rung premise of `hcovL_of` at `ctP k := ctInWR … k.1`**, from the rung windows' root `cT` and `RungTr`. -/
theorem rung_of_tr (chs : α → List (ι × List (ItF R Ks L)))
    (hroot : ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → Wd.root (.inr (k, j)) = cT)
    (hTr : ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ H,
      RungTr R Ks off st hinj hst S Wd A iP iA f lbl cR cT cA cP lo hi k (.inr (k, j)) H) :
    ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ (H : QB L → Dig)
      (P : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)) (pre : List (ItF R Ks L))
      (it : ItF R Ks L) (post : List (ItF R Ks L)),
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      NoCollL (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root (.inr (k, j)))).Chain H τ qs →
      Wd.heads (.inr (k, j)) (OC.run H A) = pre ++ it :: post → Wd.s (.inr (k, j)) ≤ pre.length →
      τ = ((forestJ R Ks L st hinj hst).toEnc (Wd.root (.inr (k, j)))).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      ctInWR (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl cR lo hi k.1 P τ := by
  intro k j hj H P τ qs pre it post hg hc hch hh hs hτ hq hP
  obtain ⟨m, τp, τa, τr, qsp, qsa, qsr, hm0, hp, ha, hr, hqp, hqa, hqr, hiP, hiA, hm, hfp, hfa, hfr, hlo, hhi⟩ :=
    hTr k j hj H pre it post hh hs
  rw [hroot k j hj] at hch hτ
  have hm0' : ctMsg lbl (τ.map (toTE (toTFK R Ks L off))) = some m := by
    rw [hτ]
    exact hm0
  exact ctInWR_cov R Ks off st hinj hst iP iA f lbl H (OC.runLog_answer H _) hg hc hP cT hch hq m hm0' cP cA cR
    hp ha hr (fun y hy => log_sub_runF R Ks st hinj hst S A chs H y (hqp y hy))
    (fun y hy => log_sub_runF R Ks st hinj hst S A chs H y (hqa y hy))
    (fun y hy => log_sub_runF R Ks st hinj hst S A chs H y (hqr y hy)) hiP hiA hm hfp hfa hfr lo hi k.1 ⟨hlo, hhi⟩

/-- **THE BUNDLE'S `hcovL` AT J's FOREST**: from `WinOK` on every window (its `cov`), the rung windows' root `cT`
and `RungTr` on the rung windows, at `ctP k := ctInWR … k.1`. -/
theorem hcovL_J (chs : α → List (ι × List (ItF R Ks L))) (εw : JWin5 → ℝ≥0∞) (nw : JWin5 → ℕ)
    (hok : ∀ w, WinOK (forestJ R Ks L st hinj hst) S Wd (εw w) (nw w) w)
    (hroot : ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → Wd.root (.inr (k, j)) = cT)
    (hTr : ∀ (k : Fin ZK60.J.blocks) (j : JBW8), (j = .first ∨ j = .later) → ∀ H,
      RungTr R Ks off st hinj hst S Wd A iP iA f lbl cR cT cA cP lo hi k (.inr (k, j)) H) :
    ∀ w (H : QB L → Dig) (P : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L))
      (pre : List (ItF R Ks L)) (it : ItF R Ks L) (post : List (ItF R Ks L)),
      ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      NoCollL (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).Chain H τ qs → Wd.heads w (OC.run H A) = pre ++ it :: post →
      Wd.s w ≤ pre.length →
      τ = ((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom H [] (pre.flatMap S.items) →
      (∀ z ∈ qs, z ∈ P.map Prod.fst) → P <+: (OC.runLog H (runF (forestJ R Ks L st hinj hst) S A chs)).2 →
      (wdCT Wd (fun k => ctInWR (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f lbl cR lo hi k.1)).inW
        w P τ :=
  hcovL_of (forestJ R Ks L st hinj hst) S Wd _ A chs (fun Lg => ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) Lg)
    (fun w => (hok w).cov) (rung_of_tr R Ks off st hinj hst S Wd A iP iA f lbl cR cT cA cP lo hi chs hroot hTr)

end Rung

/-! ## Non-vacuity -/

section NonVac

/-- A one-predicate family: every `inW` true. -/
def fxWd : Wins JWin5 Unit Unit Unit Unit Unit where
  root _ := ()
  inW _ _ := True
  St _ _ _ := True
  s _ := 0
  heads _ _ := []
  e _ _ _ := 0

/-- Block `0` only, at the empty log. -/
def fxCtP (k : Fin ZK60.J.blocks) (P : List (Unit × Unit)) (_ : List (Unit × Unit)) : Prop :=
  k.1 = 0 ∧ P = []

/-- **Witness**: block `0`'s first-rung window holds at `([], [])`. -/
theorem fxIn_ok : (wdCT fxWd fxCtP).inW (.inr (⟨0, by decide⟩, .first)) [] [] :=
  wdCT_inW_of fxWd fxCtP _ [] [] trivial (fun k j hw _ => by
    cases hw
    exact ⟨rfl, rfl⟩)

/-- **Failure fixture**: block `1`'s first-rung window fails at `([], [])`, though `fxWd.inW` holds there. -/
theorem fxIn_fail : fxWd.inW (.inr (⟨1, by decide⟩, .first)) [] ∧
    ¬ (wdCT fxWd fxCtP).inW (.inr (⟨1, by decide⟩, .first)) [] [] :=
  ⟨trivial, fun h => absurd h.2.1 (by decide)⟩

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (wdCT fxWd fxCtP).inW (.inr (⟨0, by decide⟩, .first)) [] []
  honestAccepts _ := fxWd.inW (.inr (⟨1, by decide⟩, .first)) [] ∧
    ¬ (wdCT fxWd fxCtP).inW (.inr (⟨1, by decide⟩, .first)) [] []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxIn_ok, fxIn_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HcovJ
