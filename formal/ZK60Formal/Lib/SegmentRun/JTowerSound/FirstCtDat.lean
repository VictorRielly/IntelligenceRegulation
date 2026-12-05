/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), sixth piece: **the bind's data on
the cut agree with those on the run's log** (`CtFacts`' piece (e), `FirstCtHand`'s open `hdat`), and with the
statement equation (`FirstCtOrd.stM_run`) the cover's per-message conjunct at one parent message.

The end of the `c_T` window reads the bind's data on the log CUT at the parent digest's first absorption
(`FirstCtSub.cutL`). `FirstCtOrd.chains_in_cut` puts the run chain's queries in that cut unless a guess occurs; the cut
is a prefix of the run's log (`cutAt` is a `take`); so the bind's data frozen on the run root's step family
(`JFamEq`, at J's first rung `BindWin.hdat_forest`: the statement reader names its roots among the header's first `s`
entries, so the roots are absorbed before the parent) give the same value on the cut and on the whole log:

* **`cutL_prefix`**: on a run's own log, the cut at a parent message naming a digest is a prefix of the log;
* **`hdat_run`**: no guess, the plan / anchor / run chains logged with the absorbed digests `hiP`, `hiA`, the parent
  message `hm`, and the data frozen on the run root's family (`hfam`, at `s ≤ |τr|`): `J.datB` on the cut equals
  `J.datB` on the log at the run chain's reading (`hdat` of `FirstCtHand.handCt` / `FirstCtCov.ctW_ev`);
* **`hrd_run`**: `stM_run` and `hdat_run` together, the per-message conjunct of `FirstCtCov.CtFacts` /
  `FirstCtDead.CtFactsR` at the run chain's reading.

Named premises (none carrying a conclusion): those of `FirstCtOrd.stM_run` and the family stability `hfam` (a property
of the bind's data reader, proved at J's first rung by `BindWin.hdat_forest`). No probability bound (the guess event is
`FirstCtOrd.guessJ_prob_le`'s, a side event of the cover).

Witness (`nonVacuity`): the cut at a digest absorbed at position `1` of a two-entry log is its first entry, a prefix
(`fxCut_eq`, `fxCut_pre`); failure fixture `fxCut_ne`: that cut is not the whole log, so the data agreement needs the
roots before the parent (`hfam` at the cut), not merely the log's own data.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtDead

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtDat

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst JFam JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (absK cutRd)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ chains_in_cut proverLog_self stM_run)
open scoped ENNReal

section J

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))

/-- **On a run's own log, the cut at a parent message naming a digest is the `cutAt` of that digest**, a prefix. -/
theorem cutL_cutAt {γ : Type} (A : OC (QB L) Dig γ) (lbl : List UInt8) (H : QB L → Dig) (m : List UInt8) (r : Dig)
    (hm : digOf? m = some r) :
    cutL A lbl (A.runLog H).2 m = cutAt (absK lbl) r (A.runLog H).2 := by
  unfold cutL cutRd
  rw [hm]
  dsimp only
  rw [proverLog_self]

theorem cutL_prefix {γ : Type} (A : OC (QB L) Dig γ) (lbl : List UInt8) (H : QB L → Dig) (m : List UInt8) (r : Dig)
    (hm : digOf? m = some r) : cutL A lbl (A.runLog H).2 m <+: (A.runLog H).2 := by
  rw [cutL_cutAt A lbl H m r hm]
  exact List.take_prefix _ _

/-- **THE BIND'S DATA ON THE CUT ARE THOSE ON THE RUN'S LOG** (`hdat`): no guess, the three chains logged, the parent
message naming the plan's last digest, and the data frozen on the run root's step family. -/
theorem hdat_run {γ : Type} (A : OC (QB L) Dig γ) (iP iA : ℕ) (lbl : List UInt8) (H : QB L → Dig)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2) (m : List UInt8)
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog H).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog H).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog H).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (S : Steps (ItF R Ks L)) (s : ℕ)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc cr) (toTFK R Ks L off) S s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))))
    (hl : s ≤ τr.length) :
    J.datB (cutL A lbl (A.runLog H).2 m) (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁))
      = J.datB (A.runLog H).2 (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁)) := by
  have hL := OC.runLog_answer H A
  obtain ⟨-, -, h3⟩ := chains_in_cut R Ks off st hinj hst H hL hng lbl iP iA cp ca cr hp ha hr hqp hqa hqr hiP hiA
  rw [← cutL_cutAt A lbl H m _ hm] at h3
  have hfr : JFam (toTFK R Ks L off) S τr (τr.map (toTE (toTFK R Ks L off))) :=
    Or.inl ⟨τr.length, by rw [← List.length_map (f := toTE (toTFK R Ks L off)), List.take_length]⟩
  exact congrArg Prod.fst (hfam H _ _ τr qsr hr hl h3 (cutL_prefix A lbl H m _ hm) hL _ hfr)

/-- **The cover's per-message conjunct at one parent message** (`FirstCtCov.CtFacts` / `FirstCtDead.CtFactsR`):
the statement on `c_T` is `childX` of the run chain's reading (`FirstCtOrd.stM_run`) and the bind's data on the cut
are those on the log (`hdat_run`). -/
theorem hrd_run {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (H : QB L → Dig)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2) (hnc : NoCollL (A.runLog H).2) (m : List UInt8)
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog H).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog H).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog H).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (hfp : τp.length + 1 ≤ f) (hfa : τa.length + 1 ≤ f) (hfr : τr.length + 1 ≤ f)
    (S : Steps (ItF R Ks L)) (s : ℕ)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc cr) (toTFK R Ks L off) S s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))))
    (hl : s ≤ τr.length) :
    stM J R Ks off st hinj hst A iP iA f lbl (A.runLog H).2 m = J.childX (τr.map (toTE (toTFK R Ks L off)))
      ∧ J.datB (cutL A lbl (A.runLog H).2 m) (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁))
        = J.datB (A.runLog H).2 (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁)) :=
  ⟨stM_run R Ks off st hinj hst J A iP iA f lbl H hng hnc m cp ca cr hp ha hr hqp hqa hqr hiP hiA hm hfp hfa hfr,
    hdat_run R Ks off st hinj hst J A iP iA lbl H hng m cp ca cr hp ha hr hqp hqa hqr hiP hiA hm S s hfam hl⟩

end J

/-! ## Fixtures -/

section NonVac

/-- The fixture's absorb reader: query `1` absorbs digest `0`. -/
def fxAb (q : Fin 2) : Option (Fin 4) := if q = 1 then some 0 else none

/-- A two-entry log whose second query absorbs digest `0`. -/
def fxLog : List (Fin 2 × Fin 4) := [(0, 0), (1, 1)]

/-- **Witness**: the cut at digest `0` is the log's first entry. -/
theorem fxCut_eq : cutAt fxAb (0 : Fin 4) fxLog = [((0 : Fin 2), (0 : Fin 4))] := by decide

/-- **Witness**: the cut is a prefix of the log. -/
theorem fxCut_pre : cutAt fxAb (0 : Fin 4) fxLog <+: fxLog := List.take_prefix _ _

/-- **Failure fixture**: the cut is not the whole log. -/
theorem fxCut_ne : cutAt fxAb (0 : Fin 4) fxLog ≠ fxLog := by decide

/-- The component's non-vacuity (gate convention, module header). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := cutAt fxAb (0 : Fin 4) fxLog ≠ fxLog
  honestAccepts _ := cutAt fxAb (0 : Fin 4) fxLog = [((0 : Fin 2), (0 : Fin 4))]
    ∧ cutAt fxAb (0 : Fin 4) fxLog <+: fxLog

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxCut_ne, ⟨fxCut_eq, fxCut_pre⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtDat
