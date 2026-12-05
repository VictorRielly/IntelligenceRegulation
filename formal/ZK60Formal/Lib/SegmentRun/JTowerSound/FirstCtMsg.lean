/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), seventh piece: **the cover's
per-message conjunct at the run's log** (`FirstCtDead.CtFactsR`' statement and data conjunct, pieces (d) and (e)).

`FirstCtDat.hrd_run` gives the conjunct for one parent message on the log of any computation `A` whose log holds the
three chains. Here `A` is the run itself (`RunFS.runF` of the prover and the verifier's forest replay), the run chain
is the bind window's chain (root `Wd.root wB`, items the window's heads' steps, a `Chain` by `FSChain.chain_chainFrom`),
and the plan and anchor chains behind each parent message are named by a replay premise `hpl` (at assembly: the
closure lane's listing `rep`, through `FirstCtRep.rep_chain`):

* **`hrd_cov`**: no guess, no collision on the run's log, the run chain's queries logged (`hqr`), the bind's data
  frozen on the run root's family (`hfam`, at J's first rung `BindWin.hdat_forest`) at `s ≤ |items|`, the fuel bound,
  and `hpl`: for every parent message `m` the `c_T` window's head reads, `stM` on the run's log is `childX` of the bind
  window's reading, and the bind's data on the cut equal those on the run's log: EXACTLY `CtFactsR`'s conjunct.

Named premises (none carrying a conclusion): `hng`, `hnc` (side events of the cover), `hqr`, `hfam`, `hl`, `hfr`,
`hpl` (chains with logged queries, the absorbed digests, the parent message naming the plan's last digest, fuel).
No probability bound.

Witness (`nonVacuity`): the cut fixtures (`fxMsg_pre`, `FirstCtDat.fxCut_eq`); failure fixture
`FirstCtDat.fxCut_ne`.

Correction to `FirstCtRep`'s module header: its witness is the membership of a listed pair (`repX_mem`) with the
whole-steps fact `FirstCtCarry.tRemC_ok` at a one-absorb prefix; it does not instantiate a listed-chain fact
(`FirstCtRep.rep_chain`'s premises).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtDat

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtMsg

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst JFamEq)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtDat (hrd_run)
open scoped ENNReal

section J

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (W' : UInt64 → ℕ) (hW : ∀ k, 0 < W' k) (hW64 : ∀ k, W' k ≤ 2 ^ 64)

/-- **THE COVER'S PER-MESSAGE CONJUNCT AT THE RUN'S LOG** (`FirstCtDead.CtFactsR`' statement and data conjunct). -/
theorem hrd_cov {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT : ℕ) (lbl : List UInt8)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2)
    (hnc : NoCollL ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2)
    (hqr : ∀ y ∈ ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).start
        :: OC.queries G (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainOCFrom
          (G ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).start) []
          ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)),
      y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map Prod.fst)
    (S : Steps (ItF R Ks L)) (s : ℕ)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)) (toTFK R Ks L off) S s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))))
    (hl : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items).length)
    (hfr : ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items).length + 1 ≤ f)
    (hpl : ∀ m, ctMsg lbl (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
        = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        ((forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp
        ∧ ((forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map
            Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map
            Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA
          = some (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).lastD G
            (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
              ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)))
        ∧ digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f) :
    ∀ m, ctMsg lbl (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
        = some m →
      stM J R Ks off st hinj hst (runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs) iP iA f lbl
        ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2 m
        = J.childX ((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
          ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map (toTE (toTFK R Ks L off)))
      ∧ J.datB (cutL (runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs) lbl
          ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2 m)
          (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map
              (toTE (toTFK R Ks L off))).take J.a₁))
        = J.datB ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2
          (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map
              (toTE (toTFK R Ks L off))).take J.a₁)) := by
  intro m hm0
  obtain ⟨cp, ca, τp, τa, qsp, qsa, hp, ha, hqp, hqa, hiP, hiA, hm, hfp, hfa⟩ := hpl m hm0
  have hr := ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chain_chainFrom G
    ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items) [] _ ChainEnc.Chain.nil
  have hlen := ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom_length G []
    ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)
  rw [List.length_nil, zero_add] at hlen
  exact hrd_run R Ks off st hinj hst J _ iP iA f lbl G hng hnc m cp ca (Wd.root wB) hp ha hr hqp hqa hqr hiP hiA
    hm hfp hfa (by rw [hlen]; exact hfr) S s hfam (by rw [hlen]; exact hl)

end J

/-! ## Fixtures -/

section NonVac

/-- **Witness**: the cut at digest `0` of `FirstCtDat`'s two-entry log is a prefix of it. -/
theorem fxMsg_pre : cutAt FirstCtDat.fxAb (0 : Fin 4) FirstCtDat.fxLog <+: FirstCtDat.fxLog := List.take_prefix _ _

/-- The component's non-vacuity (gate convention, module header): the cut fixtures (`fxMsg_pre`,
`FirstCtDat.fxCut_eq`); failure fixture `FirstCtDat.fxCut_ne`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := cutAt FirstCtDat.fxAb (0 : Fin 4) FirstCtDat.fxLog ≠ FirstCtDat.fxLog
  honestAccepts _ := cutAt FirstCtDat.fxAb (0 : Fin 4) FirstCtDat.fxLog <+: FirstCtDat.fxLog
    ∧ cutAt FirstCtDat.fxAb (0 : Fin 4) FirstCtDat.fxLog = [((0 : Fin 2), (0 : Fin 4))]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), FirstCtDat.fxCut_ne, ⟨fxMsg_pre, FirstCtDat.fxCut_eq⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtMsg
