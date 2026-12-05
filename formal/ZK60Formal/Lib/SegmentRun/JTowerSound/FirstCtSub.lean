/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (2), second piece: **the first rung's
schedule on the tower root `c_T`** (its rounds read on `c_T`, its statement read along the parent digest) and its
round bound as a keyed two-start window.

The first rung's rounds on `c_T` are `JFirst`'s child rounds (`ε`, the `kr` fold rounds, the positions; then the BAT
round), with the statement no longer read off the chain before the window (the bind's draws are not on `c_T`) but
from the parent message at position `0` and the log (`FirstCtRd`):

* `stM J .. P m` (the statement behind the parent message `m`, `FirstCtRd.ctSt`'s factor: `ctStJ_eq`);
* `cutL A lbl P m` (the prover's log cut at the parent's first absorption); **`childT`**: `B6bFirstFS.rungCSub` at
  J's code, the W2 reader `J.gYP P`, the rung and data `J.childG`, `J.childDat` READ ON THE CUT `cutL P m` at the
  statement `stM P m` (so the child is a function of the cut and the W2 message), window `aT`, statement reader
  `ctMsg lbl` (the parent message);
  `childT_sk` (its skeleton is `JFirst.child_sk`'s at `aT`); the rung facts `cg_ok`, `cg_k`, `cg_deg`, `cg_e` (every
  statement, so also `none`); **`childT_rbr`** (round-by-round sound, `rungCSub_rbr`);
* the split as in `First3`: `headCt` (rounds `0 … kr + 1`), `batCt` (the BAT round at `a₃`), `headCt_sk`, `batCt_sk`,
  **`headCt_rbr`**, **`batCt_rbr`**;
* the window's schedule **`csT`** `:= [headCt P, batCt P]`, `skT`, `csT_sk`, `csT_and`, `csT_rbr`, `csT_eps`, `csT_win`;
  `cutL_fam` (the cut frozen on a forest root's step family from entry `1` on, `LaterCut.cutRd_hdr`);
* **`ctW_round`** (PROBABILITY BOUND: RunFS's `hround` at a `c_T` first-rung window, the per-step escape at most its
  charge `csE`, through `LaterKWin2.lK2_round`), `ctW_e` (cap `εmax`).

Named premises (none carrying a conclusion): J's code facts as in `First3.first_fs3` (`hh`, `henc`, `hd`, `h2`,
`hmca`), the windows' order `aT ≤ a₃`, the entry start below `aT`, the cap `J.errR ≤ εmax`.

Witness (`nonVacuity`): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round fixture bounds an escape set
with a member (`LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`), the engine `ctW_round` runs
through; failure fixture `ctAnd_fail`: two members out of window order are not `ANd` (the order premise is needed).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst JFamEq headSub tailSub headSub_rbr tailSub_rbr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_round lK2_e)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (cutRd cutRd_hdr)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd
open scoped ENNReal

/-! ## 1. The child on `c_T` -/

section Child

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8)

/-- **The statement behind a parent message** (`FirstCtRd.ctSt`'s factor at J). -/
noncomputable def stM (P : List (QB L × Dig)) (m : List UInt8) : Option (Sx × (Qc → F)) :=
  cutRd A lbl (fun Pc r => (parRd (forestJ R Ks L st hinj hst) (toTFK R Ks L off) iP iA f Pc r).bind J.childX) none
    P m

theorem ctStJ_eq (P : List (QB L × Dig)) (Lr : List (TItem × Dig)) :
    ctStJ J R Ks off st hinj hst A iP iA f lbl P Lr
      = (ctMsg lbl Lr).bind (stM J R Ks off st hinj hst A iP iA f lbl P) := rfl

/-- **The prover's log cut at the parent's first absorption** (`[]` when the message names no digest): the child's
data are read there, so the whole child is a function of this cut and of the W2 message. -/
noncomputable def cutL (P : List (QB L × Dig)) (m : List UInt8) : List (QB L × Dig) :=
  cutRd A lbl (fun Pc _ => Pc) [] P m

variable (aT : ℕ)

/-- **The first rung's rounds on `c_T`** at the log `P`: J's rung rounds at window `aT`, the statement read from the
parent message and the log. -/
noncomputable def childT (P : List (QB L × Dig)) : CSub Dig :=
  ZK60.B6b.rungCSub J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P)
    (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
    (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P))) J.B 2
    J.e aT J.hasMsg₂ J.lab₂
    (ctMsg lbl) J.dec₂ J.rel₂

theorem childT_sk (P : List (QB L × Dig)) :
    (childT J R Ks off st hinj hst A iP iA f lbl aT P).sk = ⟨aT, J.R₂, J.errR⟩ := rfl

variable {d : ℕ} (henc : Function.Injective J.enc) (hd : Code.MinDist (LinearMap.range J.enc) d) (h2 : 2 * J.e < d)
  (hmca : Code.MCA (LinearMap.range J.enc) J.e J.B)

include henc hd h2 hmca in
theorem cg_ok (P : List (QB L × Dig)) (x : Option (Sx × (Qc → F))) : (J.childG P x).Ok d J.B := by
  rcases x with _ | ⟨x, θ⟩
  · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca
  · exact ZK60.B6b.firstRung_ok J.enc J.e _ _ J.uw J.src J.upart henc hd h2 hmca

theorem cg_k (P : List (QB L × Dig)) (x : Option (Sx × (Qc → F))) : (J.childG P x).k = J.kr := by
  rcases x with _ | ⟨x, θ⟩ <;> rfl

theorem cg_deg (P : List (QB L × Dig)) (x : Option (Sx × (Qc → F))) : (J.childG P x).deg ≤ 2 := by
  rcases x with _ | ⟨x, θ⟩ <;> exact le_rfl

theorem cg_e (P : List (QB L × Dig)) (x : Option (Sx × (Qc → F))) : (J.childG P x).e = J.e := by
  rcases x with _ | ⟨x, θ⟩ <;> rfl

include henc hd h2 hmca in
/-- **The first rung's rounds on `c_T` are round-by-round sound** (`rungCSub_rbr`). -/
theorem childT_rbr [NeZero J.p] (hh : J.h ≤ 64) (P : List (QB L × Dig)) :
    RbrWide (childT J R Ks off st hinj hst A iP iA f lbl aT P).R.n (childT J R Ks off st hinj hst A iP iA f lbl aT P).R.w
      (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (childT J R Ks off st hinj hst A iP iA f lbl aT P).ε :=
  ZK60.B6b.rungCSub_rbr J.p J.eF hh J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P) _ _
    (fun _ => cg_ok J henc hd h2 hmca _ _) (fun _ => cg_k J _ _) (fun _ => cg_deg J _ _) (fun _ => cg_e J _ _)
    aT J.hasMsg₂ J.lab₂ (ctMsg lbl) J.dec₂ J.rel₂

/-! ## 2. The split: the head rounds and the BAT round -/

variable (a₃ : ℕ) (labB : List UInt8)

/-- **The first rung's rounds `0 … kr + 1` on `c_T`.** -/
noncomputable def headCt (P : List (QB L × Dig)) : CSub Dig :=
  headSub (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2)

/-- **The first rung's BAT round on `c_T`**, its window at `a₃` (the BAT label absorb). -/
noncomputable def batCt (P : List (QB L × Dig)) : CSub Dig :=
  tailSub J.W (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2) a₃ (fun _ => true) (fun _ => labB)

theorem headCt_sk (P : List (QB L × Dig)) :
    (headCt J R Ks off st hinj hst A iP iA f lbl aT P).sk = ⟨aT, J.R₂h, J.errR⟩ := rfl

theorem batCt_sk (P : List (QB L × Dig)) :
    (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).sk = ⟨a₃, J.R₃ labB, J.errR⟩ := rfl

include henc hd h2 hmca in
theorem headCt_rbr [NeZero J.p] (hh : J.h ≤ 64) (P : List (QB L × Dig)) :
    RbrWide (headCt J R Ks off st hinj hst A iP iA f lbl aT P).R.n (headCt J R Ks off st hinj hst A iP iA f lbl aT P).R.w
      (headCt J R Ks off st hinj hst A iP iA f lbl aT P).St (headCt J R Ks off st hinj hst A iP iA f lbl aT P).ε :=
  headSub_rbr _ (childT_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hd h2 hmca hh P) (J.kr + 2)
    (by show J.kr + 2 ≤ J.kr + 3; omega)

include henc hd h2 hmca in
theorem batCt_rbr [NeZero J.p] (hh : J.h ≤ 64) (P : List (QB L × Dig)) :
    RbrWide (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).R.n
      (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).R.w
      (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).St
      (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).ε :=
  tailSub_rbr J.W _ (childT_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hd h2 hmca hh P) (J.kr + 2) a₃
    (fun _ => true) (fun _ => labB)

/-! ## 3. The window's schedule -/

/-- **The first-rung window's schedule on `c_T`**: the head rounds, then the BAT round. -/
noncomputable def csT (P : List (QB L × Dig)) : List (CSub Dig) :=
  [headCt J R Ks off st hinj hst A iP iA f lbl aT P, batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P]

/-- Its skeleton. -/
noncomputable def skT : List CSk := [⟨aT, J.R₂h, J.errR⟩, ⟨a₃, J.R₃ labB, J.errR⟩]

theorem csT_sk (P : List (QB L × Dig)) :
    (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P).map CSub.sk = skT J aT a₃ labB := rfl

theorem csT_and (ha : aT ≤ a₃) (P : List (QB L × Dig)) : ANd (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P) :=
  ⟨ha, trivial⟩

include henc hd h2 hmca in
theorem csT_rbr [NeZero J.p] (hh : J.h ≤ 64) (P : List (QB L × Dig)) :
    ∀ c ∈ csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P, RbrWide c.R.n c.R.w c.St c.ε := by
  intro c hc
  simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact headCt_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hd h2 hmca hh P
  · exact batCt_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hd h2 hmca a₃ labB hh P

theorem csT_eps (εmax : ℝ≥0∞) (hε : J.errR ≤ εmax) (P : List (QB L × Dig)) :
    ∀ c ∈ csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P, c.ε ≤ εmax := by
  intro c hc
  simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact hε

theorem csT_win (sEnt : ℕ) (hs : sEnt < aT) (ha : aT ≤ a₃) (P : List (QB L × Dig)) :
    ∀ c ∈ csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P, sEnt < c.a := by
  intro c hc
  simp only [csT, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hs
  · exact lt_of_lt_of_le hs ha

/-! ## 4. The round bound at a `c_T` first-rung window -/

variable (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hdw : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd sEnt : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

include henc hd h2 hmca in
/-- **RunFS's `hround` at a `c_T` first-rung window** (PROBABILITY BOUND): the per-step escape of the window's state is
at most its charge `csE` (`LaterKWin2.lK2_round` at the schedule `csT`). -/
theorem ctW_round [NeZero J.p] (hh : J.h ≤ 64) (ha : aT ≤ a₃) (hε : J.errR ≤ εmax)
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    ∀ P τ it, Wd.inW w (τ.map Prod.fst) →
      (∃ hs : List (ItF R Ks L), τ.map Prod.fst = hs.flatMap (stepsF R Ks L off Wf hW hW64).items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin ((stepsF R Ks L off Wf hW hW64).wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ (stepsF R Ks L off Wf hW hW64).ents it (List.ofFn b))} ≤ Wd.e w τ it :=
  lK2_round (hW := hW) (hW64 := hW64) (fun P => csT_sk J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)
    (fun P => csT_and J R Ks off st hinj hst A iP iA f lbl aT a₃ labB ha P)
    (fun P => csT_rbr J R Ks off st hinj hst A iP iA f lbl aT henc hd h2 hmca a₃ labB hh P)
    (fun P => csT_eps J R Ks off st hinj hst A iP iA f lbl aT a₃ labB εmax hε P) hw

/-- **The cut is frozen on a forest root's step family** from entry `1` on (the parent absorb at position `0` is
logged; `LaterCut.cutRd_hdr`). -/
theorem cutL_fam (c : ι) (s : ℕ) (hs : 1 ≤ s) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => (ctMsg lbl Lr).map (cutL A lbl P)) := by
  intro H P P' τ qs hc hl hq hpre _ Lr hLr
  dsimp only
  rcases hm : ctMsg lbl Lr with _ | m
  · rfl
  · obtain ⟨d, hd⟩ := ctMsg_some hm
    show some (cutL A lbl P m) = some (cutL A lbl P' m)
    rw [cutL, cutL, cutRd_hdr A R Ks off st hinj hst Wf hW hW64 lbl _ [] H c hc P P' hq hpre Lr hLr 0 (by omega) m d hd]

/-- **The cap at a `c_T` first-rung window.** -/
theorem ctW_e
    (hw : IsLWinK2 R Ks st kT domT hLT off Wf (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB)
      (skT J aT a₃ labB) εmax sHd sEnt Wd hdw w) :
    ∀ τ it, Wd.e w τ it ≤ εmax :=
  lK2_e hw

end Child

/-! ## Fixtures -/

section NonVac

/-- **Failure fixture**: two members out of window order (`2` then `1`) are not `ANd`. -/
theorem ctAnd_fail :
    ¬ ANd [(⟨2, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => True, fun _ => False⟩ : CSub (Fin 64)),
      ⟨1, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => True, fun _ => False⟩] := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- The component's non-vacuity (gate convention): the round bound's core `LaterPlug.lp_round` at `WinCs`'s one-round
fixture bounds an escape set with a member (`LaterWin.lw_mem`) by a charge below `1` (`WinCs.c1_bound_lt_one`);
failure fixture `ctAnd_fail` (members out of window order are not `ANd`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin (s1.wd (sq1 1)) → Fin 64
  premises _ := ¬ csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) [] tau0
    ∧ ¬ ANd [(⟨2, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => True, fun _ => False⟩ : CSub (Fin 64)),
      ⟨1, ⟨0, fun _ => 1, fun _ => false, fun _ => []⟩, 0, fun _ _ => True, fun _ => False⟩]
  honestAccepts b := b ∈ {b | csSt w1 (fun _ : List (Unit × Fin 64) => handL w1 [c1]) (fun it : ItB 64 => it.1) []
      (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
    ∧ (PMF.uniformOfFintype (Fin (s1.wd (sq1 1)) → Fin 64)).toOuterMeasure
        {b | csSt w1 (fun P : List (Unit × Fin 64) => handL w1 ((fun _ => [c1]) P)) (fun it : ItB 64 => it.1) []
          (tau0 ++ s1.ents (sq1 1) (List.ofFn b))}
      ≤ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1)
    ∧ csE w1 ([c1].map CSub.sk) wcE1 (fun it : ItB 64 => it.1) tau0 (sq1 1) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => 0, ⟨c1_tau0_not, ctAnd_fail⟩, lw_mem, LaterPlug.lp_round, c1_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub
