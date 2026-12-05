/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), fourth piece: **the `c_T`
first-rung window's event from the run's facts** (the core of the cover `hcFirst` at `.inr (k, .first)`).

At a window `w` that IS the `c_T` first-rung window (`LaterKWin2.IsLWinK2` at the schedule `FirstCtSub.csT`, rule
`J.W`), the window's event (`BindEvJ.evWin`'s two halves) follows from facts about the run's chain alone:

* **`ctDead`**: the `c_T` child's start claim is false at `aT` when the bind is dead at the end of the run chain's
  reading `τr` on a log `P'`, the statement behind any parent message is `J.childX τr` (`FirstCtOrd.stM_run`) and the
  bind's data on the cut agree with those on `P'` (no message: `FirstCtHand.handCt_none`; a message:
  `FirstCtHand.handCt_contra`);
* **`ctW_ev`**: the window is not escaped at its head start and escaped at its end (`LaterKWin2.lK2_ev`, with the escape
  `FirstCtCarry.ctEnd_everSt`): premises the start bound `hhd`, the end reading `hτ`, the header guard `hgd`, the
  lengths and whole steps at `aT`, `a₃`, `ctDead`'s premises and the BAT member alive at the end (`hbat`, from
  `FirstCtCarry.batCt_carry` and `FirstVJ.batChain_JV`);
* **`ctW_evWin`**: the same as `BindEvJ.evWin` at the run's log and output (the `Ev`-disjunct of `hcFirst`);
* `CtFacts` (the run's chain facts at one oracle) and **`ctCover`**: `hcFirst`'s shape at one block (`Acc`, `Bad`,
  `Nb` the acceptance, `evFirst`, `¬ bndOf`): wherever the side events `Xw` fail, `CtFacts` gives `evWin` at the
  window. What remains for `hcFirst` at J is `CtFacts` off the side events (the lane's record lists the pieces).

Named premises (none carrying a conclusion): the window identification `hw`, the start bound, the end reading, the
guard, the step facts, `hrun`, `hdat`, `hdeadB`, `hbat`. No probability bound (the window's per-step bound is
`FirstCtSub.ctW_round`).

Witness (`nonVacuity`): `FirstCtCarry`'s shift premise at a one-absorb prefix (`tRemC_ok`) and the start bound at a
width-`2` squeeze head (`LaterKWin2.lk2_wideOk`); failure fixture `LaterKWin2.lk2_wideFail` (the one-start bound
fails at that head).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtCarry
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtCov

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_ev)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL childT batCt csT skT csT_win)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtHand (handCt_none handCt_contra)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry (ctEnd_everSt)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open scoped ENNReal

section J

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)

/-- **The `c_T` child's start claim is false** when the bind is dead at the end of the run chain's reading `τr`. -/
theorem ctDead (P P' : List (QB L × Dig)) (τ τr : List (TItem × Dig))
    (hrun : ∀ m, ctMsg lbl (τ.take aT) = some m → stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX τr)
    (hdat : ∀ m, ctMsg lbl (τ.take aT) = some m →
      J.datB (cutL A lbl P m) (J.xOf₁ (τr.take J.a₁)) = J.datB P' (J.xOf₁ (τr.take J.a₁)))
    (hdeadB : ¬ rdAlive J.W (J.bindSub P') τr) :
    ¬ (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (τ.take aT) [] := by
  rcases hm : ctMsg lbl (τ.take aT) with _ | m
  · exact handCt_none J R Ks off st hinj hst A iP iA f lbl aT P τ hm
  · exact handCt_contra J R Ks off st hinj hst A iP iA f lbl aT P P' τ τr m hm (hrun m hm) (hdat m hm) hdeadB

variable (hW : ∀ k, 0 < J.W k) (hW64 : ∀ k, J.W k ≤ 2 ^ 64)
variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **THE `c_T` FIRST-RUNG WINDOW'S EVENT** from the run's facts (module header). -/
theorem ctW_ev (hs : sEnt < aT) (haT : aT ≤ a₃)
    (hw : IsLWinK2 R Ks st kT domT hLT off J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w)
    (P : List (QB L × Dig)) (G : QB L → Dig) (a : α)
    (hhd : (((hdw a).take sHd).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ sEnt)
    (τ : List (TItem × Dig))
    (hτ : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kT)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off J.W hW hW64).items)).take sEnt))
    (hlen : a₃ < τ.length) (ht : tRem J.W (τ.take aT) = some 0) (ht3 : tRem J.W (τ.take a₃) = some 0)
    (τr : List (TItem × Dig)) (P' : List (QB L × Dig))
    (hrun : ∀ m, ctMsg lbl (τ.take aT) = some m → stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX τr)
    (hdat : ∀ m, ctMsg lbl (τ.take aT) = some m →
      J.datB (cutL A lbl P m) (J.xOf₁ (τr.take J.a₁)) = J.datB P' (J.xOf₁ (τr.take J.a₁)))
    (hdeadB : ¬ rdAlive J.W (J.bindSub P') τr)
    (hbat : rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P) τ) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off J.W hW hW64).items))
      ∧ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off J.W hW hW64).items)) :=
  lK2_ev (hW := hW) (hW64 := hW64)
    (fun P' => csT_win J R Ks off st hinj hst A iP iA f lbl aT a₃ labB sEnt hs haT P') hw P G a hhd τ hτ hgd
    (ctEnd_everSt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P τ haT hlen ht ht3
      (ctDead J R Ks off st hinj hst A iP iA f lbl aT P P' τ τr hrun hdat hdeadB) hbat)

/-- **The `Ev`-disjunct of `hcFirst`**: `ctW_ev` at the run's log and output is `BindEvJ.evWin` at the window. -/
theorem ctW_evWin (hs : sEnt < aT) (haT : aT ≤ a₃)
    (hw : IsLWinK2 R Ks st kT domT hLT off J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hhd : (((hdw (Ar.run G)).take sHd).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ sEnt)
    (τ : List (TItem × Dig))
    (hτ : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kT)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).take sEnt))
    (hlen : a₃ < τ.length) (ht : tRem J.W (τ.take aT) = some 0) (ht3 : tRem J.W (τ.take a₃) = some 0)
    (τr : List (TItem × Dig)) (P' : List (QB L × Dig))
    (hrun : ∀ m, ctMsg lbl (τ.take aT) = some m →
      stM J R Ks off st hinj hst A iP iA f lbl
        ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m = J.childX τr)
    (hdat : ∀ m, ctMsg lbl (τ.take aT) = some m →
      J.datB (cutL A lbl ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m)
        (J.xOf₁ (τr.take J.a₁)) = J.datB P' (J.xOf₁ (τr.take J.a₁)))
    (hdeadB : ¬ rdAlive J.W (J.bindSub P') τr)
    (hbat : rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2) τ) :
    evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs w G :=
  ctW_ev J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 hs haT hw
    ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 G (Ar.run G) hhd τ hτ
    hgd hlen ht ht3 τr P' hrun hdat hdeadB hbat

/-- **The run's chain facts the `c_T` window's event needs at one oracle** (the premises of `ctW_evWin` other than
the window identification): the start bound, the header guard, and a run-chain reading `τr` and a log `P'` with the
lengths and whole steps at `aT`, `a₃`, the statement and data equations, the bind dead at `τr` and the BAT member
alive at the end. -/
def CtFacts (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hdw : α → List (ItF R Ks L)) (w : W) (sHd sEnt : ℕ)
    (kT : Option Dig) (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) : Prop :=
  (((hdw (Ar.run G)).take sHd).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ sEnt
  ∧ (∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kT)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).take sEnt))
  ∧ ∃ (τr : List (TItem × Dig)) (P' : List (QB L × Dig)),
    a₃ < ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).length
    ∧ tRem J.W (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
      = some 0
    ∧ tRem J.W (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).take a₃)
      = some 0
    ∧ (∀ m, ctMsg lbl (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
        = some m →
      stM J R Ks off st hinj hst A iP iA f lbl
        ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m = J.childX τr
      ∧ J.datB (cutL A lbl ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m)
        (J.xOf₁ (τr.take J.a₁)) = J.datB P' (J.xOf₁ (τr.take J.a₁)))
    ∧ ¬ rdAlive J.W (J.bindSub P') τr
    ∧ rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2)
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)))

/-- **THE COVER AT `.first`, REDUCED TO THE RUN'S FACTS** (`FinJH.jrun_JH`'s `hcFirst` at one block, `Acc := RunAcc ..`,
`Bad := evFirst ..`, `Nb := ¬ bndOf (evWin ..) k`, `w := .inr (k, .first)`): wherever the side events `Xw` fail, the
run's facts `CtFacts` give the window's event. -/
theorem ctCover (hs : sEnt < aT) (haT : aT ≤ a₃)
    (hw : IsLWinK2 R Ks st kT domT hLT off J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L)))
    (Acc Bad Nb Xw : (QB L → Dig) → Prop)
    (hf : ∀ G, Acc G → Bad G → Nb G →
      Xw G ∨ CtFacts J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 Wd hdw w sHd sEnt kT Ar chs G) :
    ∀ G, Acc G → Bad G → Nb G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs w G ∨ Xw G := by
  intro G hA hB hN
  rcases hf G hA hB hN with hx | ⟨hhd, hgd, τr, P', hlen, ht, ht3, hrd, hdeadB, hbat⟩
  · exact Or.inr hx
  · exact Or.inl (ctW_evWin J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 hs haT hw Ar chs G hhd _ rfl
      hgd hlen ht ht3 τr P' (fun m hm => (hrd m hm).1) (fun m hm => (hrd m hm).2) hdeadB hbat)

end J

/-! ## Fixtures -/

section NonVac

/-- The component's non-vacuity (gate convention, module header): the shift premise at a one-absorb prefix
(`FirstCtCarry.tRemC_ok`) and the two-start bound at a width-`2` squeeze head (`LaterKWin2.lk2_wideOk`); failure
fixture `LaterKWin2.lk2_wideFail` (the one-start bound fails at that head). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 64
  premises _ := ¬ ((([ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs.sq1 0].take 1).flatMap
    ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.lk2S.items).length ≤ 1)
  honestAccepts d := tRem FirstCtCarry.wC [(TItem.absorb [] [], d)] = some 0
    ∧ (([ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs.sq1 0].take 1).flatMap
      ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.lk2S.items).length ≤ 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 64), ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.lk2_wideFail,
    ⟨FirstCtCarry.tRemC_ok 0, ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2.lk2_wideOk⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtCov
