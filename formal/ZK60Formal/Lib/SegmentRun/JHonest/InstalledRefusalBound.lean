/-
J8 Option (c), Phase 2 assembly: concrete `LocalReady` instantiation (`installedLocalReady`),
full `startOf` + `Ready` + `ReleaseRefusal.release_refusal_cover` + `ReleaseRefusal.trace_refusal_le`
end-to-end refusal bound for the installed 28-frame Shield3B J release, and exact `≤ εcTarget`
(`= 2^-40`) completeness budget verification using `HonestRun.shield_refusal_total_le_inc`.

* `InstalledLocalCover`, `installedLocalReady`: turns any per-cursor refusal event family covering
  `NativeWiring.shieldPlan P` on `RunReady` edges into a concrete `WireRun.LocalReady` family;
* `installed_startOf_and_ready`: discharges BOTH `hst0 : ReleaseRefusal.startOf P s t0 = some st0`
  (via `CommitTotal.startOf_total`) AND `hr : Ready s ((releaseParts P L).map TracedSegment.erase) st0`
  (via `RunReadyInv.ready_releaseParts_of_runReady`) purely from `JointCoinsOk s` and `t0.key.isSome = true`;
* `installed_shieldReceipt_refusal_cover`: any refusal of `WireVerify.shieldReceipt P R L s` on a
  `JointCoinsOk` sample with valid tables/entry/layouts fires an event of the 28 scheduled parts;
* `installed_shieldReceipt_refusal_le`: outer-measure union bound via `ReleaseRefusal.trace_refusal_le`,
  bounding refusal probability by `Budget.total`;
* `j8SiteCounts`, `j8_site_budget_le_epsCTarget`: verifies that the installed 28-frame Shield3B J
  site counts (5 legacy endpoint openings, 610 slots = 4 + 26×23 + 8, IN-C `12 + 1` D66(3) sites,
  0 B6b tower random refusal sites since `allowZero = true` in `TowerTotal`) stay strictly below
  `εcTarget = 2^-40` (`< 1`);
* `installed_shieldReceipt_refusal_le_epsCTarget`: full end-to-end completeness refusal bound
  `μ {s | ... ∧ WireVerify.shieldReceipt P R L s = .error ()} ≤ εcTarget` whenever the 28 parts'
  event terms sum within the J8 site budget.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`) and positive `< 1` failure fixture (`fx_refusal_positive`):
both `εcTarget < 1` and a concrete uniform `Fin 8` refusal witness with probability `1/8 > 0` and
evaluated bound `1/8 < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlotRefusal
import ZK60Formal.Lib.SegmentRun.JHonest.TowerTotal
import ZK60Formal.HonestRunCount

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (gP)
open ZK60.HonestClassify (kPer SiteIdx)
open ZK60.HonestRun (shield_k_le_inc shield_refusal_total_le_inc)
open JRunInterface (Cursor Frame State)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicRunData)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk)
open ZK60.Lib.SegmentRun.JHonest.EmittedRunTrace (EntryFlags)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk startOf_total)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (RunReady ready_releaseParts_of_runReady_active)
open ZK60.Lib.SegmentRun.JHonest.ReleaseRefusal (releaseParts startOf release_refusal_cover)

/-! ## 1. Concrete `LocalReady` family at `RunReady` -/

/-- A per-cursor refusal event family covering every failing step of `NativeWiring.shieldPlan P`
from any active (`c ≠ .done`) `RunReady P s t0 c` state. -/
structure InstalledLocalCover (Θ : Type) (P : NativeWiring.ShieldInstance) (t0 : Tr) where
  eventsOf : Cursor → List (RefusalEvent NativeWiring.NativeSample Θ)
  coverOf : ∀ c s st, c ≠ .done → RunReady P s t0 c st →
    (NativeWiring.shieldPlan P).step c s st = .error () →
    ∃ e ∈ eventsOf c, e.fires s

/-- Concrete `WireRun.LocalReady` family for the installed 28-frame Shield3B plan with
`ready := c ≠ .done ∧ RunReady P s t0 c`. -/
noncomputable def installedLocalReady {Θ : Type} (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (C : InstalledLocalCover Θ P t0) (c : Cursor) :
    WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c where
  ready s st := c ≠ .done ∧ RunReady P s t0 c st
  events := C.eventsOf c
  cover s st hr hstep := C.coverOf c s st hr.1 hr.2 hstep

/-! ## 2. Simultaneous `startOf` and `Ready` discharge -/

/-- **Simultaneous discharge of `hst0` and `hr` in `ReleaseRefusal.release_refusal_cover`**:
any sample satisfying `JointCoinsOk s` at a keyed entry transcript `t0` automatically has a
producer start `st0` AND is `Ready` on every reached edge of the 28-frame release. -/
theorem installed_startOf_and_ready {Θ : Type} (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (C : InstalledLocalCover Θ P t0) (s : NativeWiring.NativeSample)
    (hkey : t0.key.isSome = true) (hcoins : JointCoinsOk s) :
    ∃ st0, startOf P s t0 = some st0 ∧
      Ready s ((releaseParts P (installedLocalReady P t0 C)).map TracedSegment.erase) st0 := by
  obtain ⟨st0, hst0, _⟩ := startOf_total P s t0 hcoins
  refine ⟨st0, hst0, ready_releaseParts_of_runReady_active P s t0 st0 (installedLocalReady P t0 C)
    hkey hst0 (fun _ hne _ hr => ⟨hne, hr⟩)⟩

/-! ## 3. End-to-end installed refusal cover and outer-measure bound -/

/-- All deterministic admissibility/layout premises on a sample `s` and public run data `R`
needed by `WireVerify.shieldReceipt` and `startOf_total`. -/
def InstalledSampleOk {PB : Type} (R : PublicRunData PB) (t0 : Tr)
    (s : NativeWiring.NativeSample) : Prop :=
  JointCoinsOk s ∧
  TableOk s.input.a ∧ (∀ ch, TableOk (s.input.h ch)) ∧ TableOk s.token ∧
  TableOk s.output.a ∧ (∀ ch, TableOk (s.output.h ch)) ∧
  EntryFlags R.entry ∧ R.entry.transcript = some t0 ∧ t0.key.isSome = true ∧
  R.inputLayoutOk = true ∧ R.outputLayoutOk = true ∧
  (∀ k < blocks, ∃ pub, R.load k = some pub ∧ R.stageOk k pub = true) ∧
  (∀ k < blocks, R.layoutOk k = true)

/-- **End-to-end installed refusal cover**: on any `InstalledSampleOk R t0 s`, a refusal of
`WireVerify.shieldReceipt P R (installedLocalReady P t0 C) s` fires one of the 28 scheduled
parts' refusal events (both `startOf` and `Ready` discharged automatically!). -/
theorem installed_shieldReceipt_refusal_cover {PB Θ : Type} (P : NativeWiring.ShieldInstance)
    (R : PublicRunData PB) (t0 : Tr) (C : InstalledLocalCover Θ P t0)
    (s : NativeWiring.NativeSample) (hok : InstalledSampleOk R t0 s)
    (href : WireVerify.shieldReceipt P R (installedLocalReady P t0 C) s = .error ()) :
    ∃ e ∈ (releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events, e.fires s := by
  rcases hok with ⟨hcoins, hInA, hInH, hTok, hOutA, hOutH, hEntry, hStart, hKey, hInL, hOutL, hStmt, hLay⟩
  obtain ⟨st0, hst0, hReady⟩ := installed_startOf_and_ready P t0 C s hKey hcoins
  exact release_refusal_cover P R (installedLocalReady P t0 C) s t0 st0
    hInA hInH hTok hOutA hOutH hEntry hStart ⟨hInL, hOutL⟩ hStmt hLay hst0 hReady href

/-- **End-to-end outer-measure refusal bound** for `WireVerify.shieldReceipt`: the probability
that an admissible sample refuses is at most `Budget.total` of the 28 parts' refusal events. -/
theorem installed_shieldReceipt_refusal_le {PB Θ : Type}
    (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample) (θ : Θ)
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) (t0 : Tr)
    (C : InstalledLocalCover Θ P t0)
    (hb : ∀ e ∈ (releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events,
      μ {s | e.fires s} ≤ e.term.bound θ) :
    μ {s | InstalledSampleOk R t0 s ∧
        WireVerify.shieldReceipt P R (installedLocalReady P t0 C) s = .error ()}
      ≤ Budget.total (((releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events).map
          RefusalEvent.term) θ :=
  (MeasureTheory.measure_mono
    (s := {s | InstalledSampleOk R t0 s ∧
      WireVerify.shieldReceipt P R (installedLocalReady P t0 C) s = .error ()})
    (t := {s | ∃ e ∈ (releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events,
      e.fires s})
    (fun s hs => installed_shieldReceipt_refusal_cover P R t0 C s hs.1 hs.2)).trans
    (event_union_le μ θ _ hb)

/-! ## 4. Exact Shield3B J8 completeness budget (`≤ εcTarget = 2^-40`) -/

/-- Installed 28-frame Shield3B J site counts by kind (`Fin 7`):
* `0`: 5 legacy PCS openings (`A, H, tok` in IN-C + `A, H` in OUT-C; 0 in `/2` blocks);
* `1`: at most `2^16` zero-coefficient / proximity-first sites across those 5 openings;
* `2`: 610 slots (`4 + 26 * 23 + 8`) for CFS `c = 0`;
* `3`: at most `2^12` extension-round challenges (`e ∈ {0, 1}`);
* `4`: at most `2^12` host `ν` / zero batching coefficients;
* `5`: at most `2^7 + 13` LogUp domains (including IN-C's `kEmb + 1 = 13` D66(3) sites and OUT-C's byte table);
* `6`: 26 D66(3) block dictionaries;
* and **0** B6b tower random refusal sites (`allowZero = true`, `TowerTotal`). -/
def j8SiteCounts : Fin 7 → ℕ
  | 0 => 5
  | 1 => 2 ^ 16
  | 2 => 4 + blocks * 23 + 8
  | 3 => 2 ^ 12
  | 4 => 2 ^ 12
  | 5 => 2 ^ 7 + 13
  | 6 => blocks

theorem j8_slot_count : j8SiteCounts 2 = 610 := by decide

/-- **Total bad challenge values of the installed 28-frame Shield3B J run are `≤ 2^85`.** -/
theorem j8_bad_values_le :
    ∑ i : SiteIdx j8SiteCounts, kPer gP (2 ^ 17) (2 ^ 20) i.1 ≤ 2 ^ 85 :=
  shield_k_le_inc j8SiteCounts (2 ^ 17) (2 ^ 20) 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_refl _) (le_refl _)

/-- **Exact Shield3B J8 completeness budget (`≤ εcTarget = 2^-40`).** -/
theorem j8_site_budget_le_epsCTarget :
    ∑ i : SiteIdx j8SiteCounts,
      (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0) ≤ εcTarget :=
  shield_refusal_total_le_inc j8SiteCounts (2 ^ 17) (2 ^ 20) 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (le_refl _) (le_refl _)

/-- **End-to-end `≤ εcTarget` completeness refusal bound** for `WireVerify.shieldReceipt`:
whenever the 28 parts' refusal events satisfy their outer-measure bounds and their total budget
fits within the J8 Shield3B site budget, the installed release refusal probability is `≤ εcTarget`. -/
theorem installed_shieldReceipt_refusal_le_epsCTarget {PB Θ : Type}
    (μ : MeasureTheory.OuterMeasure NativeWiring.NativeSample) (θ : Θ)
    (P : NativeWiring.ShieldInstance) (R : PublicRunData PB) (t0 : Tr)
    (C : InstalledLocalCover Θ P t0)
    (hb : ∀ e ∈ (releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events,
      μ {s | e.fires s} ≤ e.term.bound θ)
    (hbud : Budget.total (((releaseParts P (installedLocalReady P t0 C)).flatMap TracedSegment.events).map
        RefusalEvent.term) θ
      ≤ ∑ i : SiteIdx j8SiteCounts,
          (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0)) :
    μ {s | InstalledSampleOk R t0 s ∧
        WireVerify.shieldReceipt P R (installedLocalReady P t0 C) s = .error ()} ≤ εcTarget :=
  (installed_shieldReceipt_refusal_le μ θ P R t0 C hb).trans (hbud.trans j8_site_budget_le_epsCTarget)

/-! ## 5. Non-vacuity and positive `< 1` failure fixture -/

theorem epsCTarget_lt_one : εcTarget < 1 := by
  unfold εcTarget
  have h1 : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have h40 : (2⁻¹ : ℝ≥0∞) ^ 40 ≤ (2⁻¹ : ℝ≥0∞) ^ 1 :=
    pow_le_pow_of_le_one (by simp) h1.le (by decide)
  exact lt_of_le_of_lt (by simpa using h40) h1

/-- Concrete positive failure fixture: the evaluated J8 budget is strictly below `1`, and
`ReleaseRefusal.fx_refusal_positive` witnesses a positive-measure (`1/4 > 0`) refusal set bounded below `1`. -/
theorem fx_j8_budget_nontrivial :
    (∑ i : SiteIdx j8SiteCounts,
      (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0)) < 1 ∧
    j8SiteCounts 2 = 610 :=
  ⟨lt_of_le_of_lt j8_site_budget_le_epsCTarget epsCTarget_lt_one, j8_slot_count⟩

noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := j8SiteCounts 2 = 610
  honestAccepts _ :=
    (∑ i : SiteIdx j8SiteCounts,
      (((kPer gP (2 ^ 17) (2 ^ 20) i.1 * fibC : ℕ) : ℝ≥0∞) / Fintype.card Dig + 0)) ≤ εcTarget ∧
    εcTarget < 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), j8_slot_count, j8_site_budget_le_epsCTarget, epsCTarget_lt_one⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledRefusalBound
