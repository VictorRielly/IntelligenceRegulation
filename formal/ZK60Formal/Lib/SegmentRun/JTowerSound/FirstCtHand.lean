/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), second piece: **the hand-off
from the bind window (run root) to the first-rung window on `c_T`**, the `c_T` twin of `JFirst.hand`.

On `c_T` the child's statement is read through the parent digest (`FirstCtSub.stM`) and its rung and data on the log
cut (`FirstCtSub.cutL`). The bind window sits on the run root and reads its data on the run's log.

* **`handCt`**: if the `c_T` child's start claim holds at the `c_T` reading `Lc` (window `aT`), the parent message
  read there is `m`, the statement behind `m` is `JFirst.childX` of a reading `τ` (on the run with no guess and no
  collision: `FirstCtOrd.stM_run`, `τ` the run chain's reading), and the bind's data on the cut agree with the bind's
  data on a log `P'` at the bind's statement, then the bind is ALIVE at the end of `τ` (on `P'`);
* **`handCt_contra`**: the contrapositive used by the cover at `.first`: the bind dead at the end of `τ` makes the
  `c_T` child's start claim false;
* `handCt_none`: without a parent message the start claim is false (`JFirst.child_none_false`);
* `bindSub_St`: the bind's state at one log, unfolded (a single-log `rfl`; the data change goes through
  `JFirst.bindSt_dat_congr`, never through a comparison of two logs' members).

Named premises (none carrying a conclusion): the parent message (`hm`), the statement equation (`hrun`, discharged by
`FirstCtOrd.stM_run`), the data agreement at the bind's statement (`hdat`). No probability bound.

Witness (`nonVacuity`): `FirstCtRd.ctMsg` reads the parent message at a one-entry reading under its label
(`hcMsg_ok`, the premise `hm` is satisfiable); failure fixture `hcMsg_fail`: at the empty reading there is no
message, the case `handCt_none` covers.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtOrd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtHand

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst jfReadOne_eq_some)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL childT)

section J

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT : ℕ)

/-- **No parent message, no start**: the `c_T` child's start claim is false when the reading at its window carries no
parent message under `lbl`. -/
theorem handCt_none (P : List (QB L × Dig)) (Lc : List (TItem × Dig)) (hm : ctMsg lbl (Lc.take aT) = none) :
    ¬ (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (Lc.take aT) [] := by
  intro hS
  have hS' : ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl (Lc.take aT)) [] := hS
  rw [ZK60.B6b.rungSt_nil, hm] at hS'
  exact J.child_none_false [] hS'

/-- The bind's state at one log, unfolded (a single-log `rfl`; never compare two logs' members by `rfl`). -/
theorem bindSub_St (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (ptr : List (List UInt8 × List Dig)) :
    (J.bindSub P).St hdr ptr = ZK60.B6b.bindSt J.enc J.e J.uw J.src J.upart (J.datB P) J.wT (chalRows J.p J.eF J.eQ)
      dg0 (J.xOf₁ hdr) (ptr.map (fun p => (J.dec₁ p.1, p.2.map halves))) := rfl

/-- **The hand-off on `c_T`**: the child's start claim at the `c_T` reading, with the statement behind its parent
message equal to `childX τ` and the bind's data on the cut equal to those on `P'` at the bind's statement, makes the
bind alive at the end of `τ` on `P'`. -/
theorem handCt (P P' : List (QB L × Dig)) (Lc τ : List (TItem × Dig)) (m : List UInt8)
    (hm : ctMsg lbl (Lc.take aT) = some m)
    (hrun : stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX τ)
    (hdat : J.datB (cutL A lbl P m) (J.xOf₁ (τ.take J.a₁)) = J.datB P' (J.xOf₁ (τ.take J.a₁)))
    (hS : (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (Lc.take aT) []) :
    rdAlive J.W (J.bindSub P') τ := by
  have hS' : ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl (Lc.take aT)) [] := hS
  rw [ZK60.B6b.rungSt_nil, hm] at hS'
  dsimp only [Option.elim, Option.bind_some] at hS'
  rw [hrun] at hS'
  rcases hx : J.childX τ with _ | ⟨x, θ⟩
  · rw [hx] at hS'
    exact absurd hS' (J.child_none_false _)
  · rw [hx] at hS'
    obtain ⟨rfl, hd⟩ := J.childX_some hx
    unfold JFirst.bindDraws at hd
    split_ifs at hd with htr
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨m', rs, pm, ds', hc⟩ := (jfReadOne_eq_some _ _).mp hds
    show tRem J.W (τ.take J.a₁) = some 0 ∧ liftC ((J.bindSub P').St (τ.take J.a₁)) (cRd J.R₁ J.W (τ.drop J.a₁))
    rw [hc]
    refine ⟨htr, ?_⟩
    have h1 : (J.bindSub (cutL A lbl P m)).St (τ.take J.a₁) ((m', ds) :: rs) := hS'
    show (J.bindSub P').St (τ.take J.a₁) ((m', ds) :: rs)
    rw [bindSub_St] at h1 ⊢
    rw [← J.bindSt_dat_congr (J.datB (cutL A lbl P m)) (J.datB P') _ hdat]
    exact h1

/-- **The contrapositive used by the cover at `.first`**: the bind DEAD at the end of `τ` on `P'` makes the `c_T`
child's start claim false (under the statement equation and the data agreement). -/
theorem handCt_contra (P P' : List (QB L × Dig)) (Lc τ : List (TItem × Dig)) (m : List UInt8)
    (hm : ctMsg lbl (Lc.take aT) = some m)
    (hrun : stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX τ)
    (hdat : J.datB (cutL A lbl P m) (J.xOf₁ (τ.take J.a₁)) = J.datB P' (J.xOf₁ (τ.take J.a₁)))
    (hdead : ¬ rdAlive J.W (J.bindSub P') τ) :
    ¬ (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (Lc.take aT) [] := fun hS =>
  hdead (handCt J R Ks off st hinj hst A iP iA f lbl aT P P' Lc τ m hm hrun hdat hS)

end J

/-! ## Fixtures -/

section NonVac

/-- **The parent message premise is satisfiable**: read at a one-entry reading under its label. -/
theorem hcMsg_ok (d : Dig) : ctMsg [1] (([(TItem.absorb [1] [7], d)] : List (TItem × Dig)).take 1) = some [7] := by
  simp [ctMsg]

/-- **Failure fixture**: at the empty reading there is no parent message (the case `handCt_none`). -/
theorem hcMsg_fail : ctMsg [1] (([] : List (TItem × Dig)).take 1) = none := by
  simp [ctMsg]

/-- The component's non-vacuity (gate convention): `hcMsg_ok` (the premise `hm` holds at a one-entry reading);
failure fixture `hcMsg_fail` (no message at the empty reading). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := ctMsg [1] (([] : List (TItem × Dig)).take 1) = none
  honestAccepts d := ctMsg [1] (([(TItem.absorb [1] [7], d)] : List (TItem × Dig)).take 1) = some [7]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨d⟩ := (inferInstance : Nonempty Dig)
  exact ⟨d, hcMsg_fail, hcMsg_ok d⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtHand
