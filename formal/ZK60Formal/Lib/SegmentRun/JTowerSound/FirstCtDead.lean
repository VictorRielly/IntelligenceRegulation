/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), fifth piece: **the bind dead at
the end of the run chain, from the split predicate** (`CtFacts`' piece (f), `hdeadB`), and the cover at `.first` with
that piece discharged.

Under option (a) block `k`'s bind window `.inr (k, .bind)` and its first-rung window `.inr (k, .first)` read the run
root's chain; the cover at `.first` runs under `¬ bndOf Ev k` (`FinJH.jrun_JH`'s `hcFirst`), and at assembly
`Ev := BindEvJ.evWin ..`, so the bind window's event fails. The bind window's event is not escaped at its head start
(`LaterKWin2.lK2_start`) and escaped at its end (`LaterKWin2.lK2_ev` from `everSt`), so its failure leaves the bind
schedule NOT escaped at the end. With the bind doomed at its start (the bind enters its window `a₁` with a false claim),
the bind is dead at the end:

* **`dead_of_noEver`** (generic): a one-member hand-off schedule not escaped at the end, its member doomed at its
  window start (whole steps there, start claim false), leaves the member not alive at the end;
* **`bindDead_of_nev`**: at J's bind window (`LaterKWin2.IsLWinK2` at `BindWin.bindCs J`, entry start `a₁ - 1`), the
  bind window's event failing at `G` makes the bind dead at the end of the window's reading `τB`, on the run's log
  (`hdeadB` of `FirstCtCov.ctW_ev` with `τr := τB`, `P' :=` the run's log);
* **`BindDoom`** (the bind window's own facts at one oracle: start bound, guard, `a₁ ≤ |τB|`, whole steps at `a₁`,
  the bind's start claim false on the run's log) and **`CtFactsR`** (`FirstCtCov.CtFacts` at `τr := τB` and the run's
  log, with no `hdeadB` conjunct);
* **`ctCoverB`**: `FirstCtCov.ctCover` with `Nb := ¬ evWin .. wB` and `CtFacts` replaced by `BindDoom ∧ CtFactsR`;
* **`ctCoverJ`**: the same at `JWin5`, `w := .inr (k, .first)`, `wB := .inr (k, .bind)`, `Nb := ¬ bndOf (evWin ..) k`
  (`BindEvJ.bndOf_fin`): `hcFirst`'s shape at one block with piece (f) discharged.

Named premises (none carrying a conclusion): the window identifications `hw`, `hwB`; the bind's start facts
(`BindDoom`: the bind's start claim false is the first rung's bad event, a premise read off `evFirst`, not the
conclusion `¬ rdAlive` at the end). No probability bound.

Witness (`nonVacuity`): `dead_of_noEver`'s premises hold jointly at a one-absorb chain and a member with a false start
claim (`fxDead_noEver`, `fxDead`); failure fixture `fxAlive`: with a TRUE start claim the member is alive at the end,
so the doom premise is needed.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtCov

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtDead

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin (handL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_ev)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs bindCs_win allSt_handL_one)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf bndOf_fin)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCov (CtFacts ctCover)
open scoped ENNReal

section Core

variable {D : Type}

/-- **A one-member hand-off schedule not escaped at the end, its member doomed at its window start, leaves the member
dead at the end.** -/
theorem dead_of_noEver (W : UInt64 → ℕ) (c : CSub D) (τ : List (TItem × D))
    (hnE : ¬ everSt W (handL W [c]) τ) (hla : c.a ≤ τ.length) (ht : tRem W (τ.take c.a) = some 0)
    (hst0 : ¬ c.St (τ.take c.a) []) : ¬ rdAlive W c τ := by
  intro hal
  refine hnE ⟨(allSt_handL_one W c τ).mpr (Or.inr hal), c.a, hla, ht, fun h => ?_⟩
  rcases (allSt_handL_one W c (τ.take c.a)).mp h with h1 | h1
  · rw [List.length_take] at h1
    omega
  · have h2 := (rdAlive_at_start W c (τ.take c.a) (by rw [List.length_take]; omega)).mp h1
    rw [List.take_take, Nat.min_self] at h2
    exact hst0 h2.2

end Core

section J

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
variable (hW : ∀ k, 0 < J.W k) (hW64 : ∀ k, J.W k ≤ 2 ^ 64)
variable {W α : Type}

/-- **THE BIND DEAD AT THE END OF ITS WINDOW'S READING** (`hdeadB`): at J's bind window, the window's event failing at
`G` and the bind doomed at its start make the bind dead at the end of the reading `τB`, on the run's log. -/
theorem bindDead_of_nev {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdB : α → List (ItF R Ks L)} {wB : W}
    {εmax : ℝ≥0∞} {sHdB : ℕ} {kB : Option Dig} {domB : List UInt8} {hLB : (startMsg domB).length ≤ L}
    (ha : 0 < J.a₁)
    (hwB : IsLWinK2 R Ks st kB domB hLB off J.W (bindCs J) [⟨J.a₁, J.R₁, J.errB⟩] εmax sHdB (J.a₁ - 1) Wd hdB wB)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hnev : ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs wB G)
    (hhdB : (((hdB (Ar.run G)).take sHdB).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ J.a₁ - 1)
    (hgdB : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
        ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).take (J.a₁ - 1)))
    (τB : List (TItem × Dig))
    (hτB : (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
      ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)) = τB)
    (hla : J.a₁ ≤ τB.length) (ht1 : tRem J.W (τB.take J.a₁) = some 0)
    (hst0 : ¬ (J.bindSub ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2).St
      (τB.take J.a₁) []) :
    ¬ rdAlive J.W
      (J.bindSub ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2) τB :=
  dead_of_noEver J.W _ τB
    (fun hE => hnev (lK2_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64)
      (bindCs_win J (J.a₁ - 1) (by omega)) hwB _ G (Ar.run G) hhdB τB hτB hgdB hE))
    hla ht1 hst0

/-- **The bind window's own facts at one oracle**: its start bound, its guard at entry start `a₁ - 1`, its reading
reaching `a₁` in whole steps, and the bind's start claim false on the run's log (the bind enters its window with a
false claim). -/
def BindDoom (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hdB : α → List (ItF R Ks L)) (wB : W) (sHdB : ℕ)
    (kB : Option Dig) (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) : Prop :=
  (((hdB (Ar.run G)).take sHdB).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ J.a₁ - 1
  ∧ (∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
        ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).take (J.a₁ - 1)))
  ∧ J.a₁ ≤ ((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
      ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).length
  ∧ tRem J.W (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
      ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).take J.a₁)
      = some 0
  ∧ ¬ (J.bindSub ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2).St
      (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
        ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off))).take
        J.a₁) []

/-- **`FirstCtCov.CtFacts` with the run chain's reading fixed to the bind window's** (`τr := τB`, `P' :=` the run's
log) **and no `hdeadB` conjunct** (it follows from the split predicate, `bindDead_of_nev`). -/
def CtFactsR (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (hdw : α → List (ItF R Ks L)) (w wB : W) (sHd sEnt : ℕ)
    (kT : Option Dig) (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) : Prop :=
  (((hdw (Ar.run G)).take sHd).flatMap (stepsF R Ks L off J.W hW hW64).items).length ≤ sEnt
  ∧ (∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kT)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).take sEnt))
  ∧ a₃ < ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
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
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m
      = J.childX ((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
        ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)))
    ∧ J.datB (cutL A lbl ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2 m)
        (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
          ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map
            (toTE (toTFK R Ks L off))).take J.a₁))
      = J.datB ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2
        (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
          ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map
            (toTE (toTFK R Ks L off))).take J.a₁)))
  ∧ rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Ar chs).runLog G).2)
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off J.W hW hW64).items)).map (toTE (toTFK R Ks L off)))

variable {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF R Ks L)} {w wB : W}
  {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT kB : Option Dig} {domT domB : List UInt8}
  {hLT : (startMsg domT).length ≤ L} {hLB : (startMsg domB).length ≤ L}

/-- **`BindDoom ∧ CtFactsR` give `FirstCtCov.CtFacts`** wherever the bind window's event fails. -/
theorem ctFacts_of (ha : 0 < J.a₁)
    (hwB : IsLWinK2 R Ks st kB domB hLB off J.W (bindCs J) [⟨J.a₁, J.R₁, J.errB⟩] εB sHdB (J.a₁ - 1) Wd hdB wB)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig)
    (hnev : ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs wB G)
    (hD : BindDoom J R Ks off st hinj hst hW hW64 Wd hdB wB sHdB kB Ar chs G)
    (hR : CtFactsR J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 Wd hdw w wB sHd sEnt kT Ar chs G) :
    CtFacts J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 Wd hdw w sHd sEnt kT Ar chs G := by
  obtain ⟨hhdB, hgdB, hla, ht1, hst0⟩ := hD
  obtain ⟨hhd, hgd, hlen, ht, ht3, hrd, hbat⟩ := hR
  exact ⟨hhd, hgd, _, _, hlen, ht, ht3, hrd,
    bindDead_of_nev J R Ks off st hinj hst hW hW64 ha hwB Ar chs G hnev hhdB hgdB _ rfl hla ht1 hst0, hbat⟩

/-- **THE COVER AT `.first` WITH THE BIND DEAD DISCHARGED** (`FirstCtCov.ctCover` with `Nb :=` the bind window's event
failing): wherever the side events `Xw` fail, the bind window's facts and the run's remaining facts give the `c_T`
window's event. -/
theorem ctCoverB (hs : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < J.a₁)
    (hw : IsLWinK2 R Ks st kT domT hLT off J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w)
    (hwB : IsLWinK2 R Ks st kB domB hLB off J.W (bindCs J) [⟨J.a₁, J.R₁, J.errB⟩] εB sHdB (J.a₁ - 1) Wd hdB wB)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (Acc Bad Xw : (QB L → Dig) → Prop)
    (hf : ∀ G, Acc G → Bad G → ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs wB G →
      Xw G ∨ (BindDoom J R Ks off st hinj hst hW hW64 Wd hdB wB sHdB kB Ar chs G
        ∧ CtFactsR J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 Wd hdw w wB sHd sEnt kT Ar chs G)) :
    ∀ G, Acc G → Bad G → ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs wB G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs w G ∨ Xw G :=
  ctCover J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 hs haT hw Ar chs Acc Bad
    (fun G => ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs wB G) Xw
    (fun G hA hB hN => (hf G hA hB hN).imp_right
      (fun h => ctFacts_of J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 ha hwB Ar chs G hN h.1 h.2))

end J

section JW

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT a₃ : ℕ) (labB : List UInt8)
variable (hW : ∀ k, 0 < J.W k) (hW64 : ∀ k, J.W k ≤ 2 ^ 64)
variable {α : Type} {Wd : Wins JWin5 ι (ItF R Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF R Ks L)}
  {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT kB : Option Dig} {domT domB : List UInt8}
  {hLT : (startMsg domT).length ≤ L} {hLB : (startMsg domB).length ≤ L}

/-- **`hcFirst`'s shape at block `k`, piece (f) discharged**: at `JWin5` with `w := .inr (k, .first)` the `c_T`
window, `wB := .inr (k, .bind)` the bind window and the split predicate `¬ bndOf (evWin ..) k` (`BindEvJ.bndOf_fin`),
wherever the side events `Xw` fail, `BindDoom ∧ CtFactsR` give the first-rung window's event. -/
theorem ctCoverJ (k : Fin ZK60.J.blocks) (hs : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < J.a₁)
    (hw : IsLWinK2 R Ks st kT domT hLT off J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 R Ks st kB domB hLB off J.W (bindCs J) [⟨J.a₁, J.R₁, J.errB⟩] εB sHdB (J.a₁ - 1) Wd hdB
      (.inr (k, .bind)))
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF R Ks L))) (Acc Bad Xw : (QB L → Dig) → Prop)
    (hf : ∀ G, Acc G → Bad G →
      ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs) k.1 G →
      Xw G ∨ (BindDoom J R Ks off st hinj hst hW hW64 Wd hdB (.inr (k, .bind)) sHdB kB Ar chs G
        ∧ CtFactsR J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 Wd hdw (.inr (k, .first)) (.inr (k, .bind))
          sHd sEnt kT Ar chs G)) :
    ∀ G, Acc G → Bad G →
      ¬ bndOf (evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs) k.1 G →
      evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs (.inr (k, .first)) G ∨ Xw G := by
  intro G hA hB hN
  have hN' : ¬ evWin (forestJ R Ks L st hinj hst) (stepsF R Ks L off J.W hW hW64) Wd Ar chs (.inr (k, .bind)) G :=
    fun h => hN ((bndOf_fin _ k G).mpr h)
  exact ctCoverB J R Ks off st hinj hst A iP iA f lbl aT a₃ labB hW hW64 hs haT ha hw hwB Ar chs Acc Bad Xw
    (fun G' hA' hB' hN'' => hf G' hA' hB' (fun h => hN'' ((bndOf_fin _ k G').mp h))) G hA hB hN'

end JW

/-! ## Fixtures -/

section NonVac

/-- A one-round member at window `1` whose start claim is `b`, never released. -/
def fxCd (b : Prop) : CSub (Fin 64) :=
  ⟨1, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => b, fun _ => False⟩

/-- A one-absorb chain. -/
def fxTd (d : Fin 64) : List (TItem × Fin 64) := [(TItem.absorb [] [], d)]

/-- **Witness**: at a false start claim the one-member schedule is not escaped at the end (`dead_of_noEver`'s `hnE`). -/
theorem fxDead_noEver (d : Fin 64) : ¬ everSt FirstCtCarry.wC (handL FirstCtCarry.wC [fxCd False]) (fxTd d) := by
  intro h
  rcases (allSt_handL_one FirstCtCarry.wC (fxCd False) (fxTd d)).mp h.1 with h1 | h1
  · exact absurd h1 (by simp [fxTd, fxCd])
  · exact ((rdAlive_at_start FirstCtCarry.wC (fxCd False) (fxTd d) rfl).mp h1).2

/-- **Witness**: `dead_of_noEver`'s premises hold jointly at the false-claim member, and give its conclusion. -/
theorem fxDead (d : Fin 64) : ¬ rdAlive FirstCtCarry.wC (fxCd False) (fxTd d) :=
  dead_of_noEver FirstCtCarry.wC (fxCd False) (fxTd d) (fxDead_noEver d) (le_refl 1) rfl (fun h => h)

/-- **Failure fixture**: at a TRUE start claim the member is alive at the end, so the doom premise is needed. -/
theorem fxAlive (d : Fin 64) : rdAlive FirstCtCarry.wC (fxCd True) (fxTd d) :=
  (rdAlive_at_start FirstCtCarry.wC (fxCd True) (fxTd d) rfl).mpr ⟨rfl, trivial⟩

/-- The component's non-vacuity (gate convention, module header): `fxDead_noEver` / `fxDead` (the doom premises
jointly at a false start claim); failure fixture `fxAlive` (a true start claim keeps the member alive). No probability
bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 64
  premises d := rdAlive FirstCtCarry.wC (fxCd True) (fxTd d)
  honestAccepts d := ¬ everSt FirstCtCarry.wC (handL FirstCtCarry.wC [fxCd False]) (fxTd d)
    ∧ ¬ rdAlive FirstCtCarry.wC (fxCd False) (fxTd d)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 64), fxAlive 0, ⟨fxDead_noEver 0, fxDead 0⟩⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtDead
