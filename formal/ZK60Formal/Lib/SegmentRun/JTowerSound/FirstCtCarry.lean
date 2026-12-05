/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), third piece: **the carry of the
BAT member from the single-chain (nest) reading to the `c_T` reading**, and the `c_T` window's escape at its end.

`FirstVJ.batChain_JV` gives the BAT member `J.batJ` alive on the nest chain (the run's items, the rekey, then the
first rung's items, one chain). On the forest the first rung is read on `c_T`, whose reading is the nest reading from
the rekey on (`WinNest.cChain_rel` at the rekey's digest). This file moves the member across that shift:

* `rungSt_at`: a rung's state reads the rung and the data only at the statement, across two statement types;
* **`childT_St_of`**: the `c_T` child's state at the `c_T` header equals the nest child's state at the nest header,
  given the parent message (`hm`), the statement equation (`hrun`, `FirstCtOrd.stM_run`), the rung and data at the
  statement (`hG`, `hD`) and the W2 message the round `kr + 1` names (`hy`);
* `take_shift`, `drop_shift`, `tRem_shift`: the list facts of a shift by `d` entries at a whole step;
* **`batCt_carry`**: the BAT member alive on the nest reading `τN` makes the `c_T` BAT member alive on `τT = τN.drop d`
  (windows `J.a₂ = d + aT`, `a₃N = d + a₃`), under the data agreement at the bind's statement (`hd`, `hu`, the form of
  `First3.bat_st_eq`) and the W2 message on the `c_T` head reading (`hy`);
* **`ctEnd_everSt`**: the `c_T` window's escape at the end of a reading `τ` (`LaterWin.handL_end` at `csT`): the
  child's start claim false at `aT` (`FirstCtHand.handCt_contra`), the BAT member alive at `τ`, `aT ≤ a₃ < |τ|`, whole
  steps at `aT` and `a₃`; the hand-off from the BAT's start claim to the head is `First3.tail_hand`.

Named premises (none carrying a conclusion): the shift (`hdrop`, `hdl`, `hd0`: the nest reading before the rekey is
whole steps), the window equations, `hm`, `hrun`, `hd`, `hu`, `hy`. No probability bound.

Witness (`nonVacuity`): the shift premise `hd0` holds at a one-absorb prefix (`tRemC_ok`); failure fixture
`tRemC_fail`: a prefix ending inside a width-`2` squeeze step is not whole steps (`tRem = some 1`), so `hd0` is not
automatic.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtHand

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JTower (JFirst tailSt headSub tailSub tail_hand)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL childT headCt batCt csT)

/-! ## 1. The rung's state at its statement -/

section Gen

variable {E ι μ ν R Msg M D Sx Sy : Type} [Field E] [Fintype ι] [Fintype R]

/-- **A rung's state reads the rung and the data only at the statement**, across two statement types. -/
theorem rungSt_at (Rd : ZK60.B6b.RungRd E ι ν Msg M D) (G : Sx → ZK60.B6b.LaterRung E ι μ ν R Msg)
    (dat : Sx → ZK60.B6b.RungData E ι R) (x : Sx) (G' : Sy → ZK60.B6b.LaterRung E ι μ ν R Msg)
    (dat' : Sy → ZK60.B6b.RungData E ι R) (y : Sy) (hG : G x = G' y) (hd : dat x = dat' y)
    (τ : List (M × List D)) : ZK60.B6b.rungSt Rd G dat x τ = ZK60.B6b.rungSt Rd G' dat' y τ := by
  unfold ZK60.B6b.rungSt
  rw [hG, hd]

end Gen

/-! ## 2. The shift by `d` entries -/

section Shift

variable {D : Type}

theorem take_shift (τN τT : List (TItem × D)) (d n : ℕ) (hdrop : τN.drop d = τT) :
    τN.take (d + n) = τN.take d ++ τT.take n := by
  rw [List.take_add, hdrop]

theorem drop_shift (τN τT : List (TItem × D)) (d n : ℕ) (hdrop : τN.drop d = τT) :
    τN.drop (d + n) = τT.drop n := by
  rw [← hdrop, List.drop_drop]

/-- After a whole-steps prefix the step parse restarts. -/
theorem tRem_shift (W : UInt64 → ℕ) (X Y : List (TItem × D)) (h0 : tRem W X = some 0) :
    tRem W (X ++ Y) = tRem W Y := by
  rw [tRem_append, h0]
  rfl

end Shift

/-! ## 3. The carry -/

section J

variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc] {L : ℕ}
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (aT : ℕ)

/-- **The `c_T` child's state is the nest child's state** at the statement the parent message names. -/
theorem childT_St_of (P P' : List (QB L × Dig)) (hT hN : List (TItem × Dig)) (m : List UInt8)
    (ρ : List (List UInt8 × List Dig)) (hm : ctMsg lbl hT = some m)
    (hrun : stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX hN)
    (hG : J.childG (cutL A lbl P m) (J.childX hN) = J.childG P' (J.childX hN))
    (hD : J.childDat (cutL A lbl P m) (J.childX hN) = J.childDat P' (J.childX hN))
    (hy : (ρ[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))
      = (ρ[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1))) :
    (childT J R Ks off st hinj hst A iP iA f lbl aT P).St hT ρ = (J.childSub P').St hN ρ := by
  show ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P))
      (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl hT) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
    = ZK60.B6b.rungSt (ZK60.B6b.rungRdCode J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (J.gYP P'))
      (J.childG P') (J.childDat P') (J.childX hN) (ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))
  have hG' : (fun mo => J.childG (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl hT) = J.childG P' (J.childX hN) := by
    rw [hm]
    show J.childG (cutL A lbl P m) (stM J R Ks off st hinj hst A iP iA f lbl P m) = _
    rw [hrun]
    exact hG
  have hD' : (fun mo => J.childDat (mo.elim [] (cutL A lbl P)) (mo.bind (stM J R Ks off st hinj hst A iP iA f lbl P)))
      (ctMsg lbl hT) = J.childDat P' (J.childX hN) := by
    rw [hm]
    show J.childDat (cutL A lbl P m) (stM J R Ks off st hinj hst A iP iA f lbl P m) = _
    rw [hrun]
    exact hD
  rw [rungSt_at _ _ _ (ctMsg lbl hT) (J.childG P') (J.childDat P') (J.childX hN) hG' hD']
  refine propext (ZK60.B6b.rungSt_withY_congr
    (ZK60.B6b.rungRdCode (ν := ν) J.p J.eF J.h J.kr J.t J.m2 J.hnQ J.gM J.gR (fun _ _ => 0)) (J.gYP P) (J.gYP P')
    _ _ _ _ ?_)
  show (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P e.1)).getD 0
    = (((ρ.map (fun p => (J.dec₂ p.1, p.2.map halves)))[J.kr + 1]?).map (fun e => J.gYP P' e.1)).getD 0
  simp only [List.getElem?_map, Option.map_map, Function.comp_def]
  rw [hy]

variable (a₃ : ℕ) (labB : List UInt8)

/-- **THE CARRY**: the nest BAT member alive on `τN` makes the `c_T` BAT member alive on `τT = τN.drop d`. -/
theorem batCt_carry (ha : J.a₁ ≤ J.a₂) (P P' : List (QB L × Dig)) (τN τT : List (TItem × Dig)) (d a₃N : ℕ)
    (hdrop : τN.drop d = τT) (hdl : d ≤ τN.length) (hd0 : tRem J.W (τN.take d) = some 0)
    (ha₂ : J.a₂ = d + aT) (ha₃ : a₃N = d + a₃) (haT : aT ≤ a₃)
    (m : List UInt8) (hm : ctMsg lbl (τT.take aT) = some m)
    (hrun : stM J R Ks off st hinj hst A iP iA f lbl P m = J.childX (τN.take J.a₂))
    (hd : J.datB (cutL A lbl P m) (J.xOf₁ (τN.take J.a₁)) = J.datB P' (J.xOf₁ (τN.take J.a₁)))
    (hu : J.uB (cutL A lbl P m) (J.xOf₁ (τN.take J.a₁)) = J.uB P' (J.xOf₁ (τN.take J.a₁)))
    (hy : (cRd J.R₂h J.W ((τT.take a₃).drop aT)).map
        (fun s => (s.1[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1)))
      = (cRd J.R₂h J.W ((τT.take a₃).drop aT)).map
        (fun s => (s.1[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1))))
    (hN : rdAlive J.W (J.batJ a₃N labB P') τN) :
    rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P) τT := by
  subst ha₃
  have hN' : tRem J.W (τN.take (d + a₃)) = some 0
      ∧ liftC (tailSt J.W (J.childSub P') (J.kr + 2) (τN.take (d + a₃)))
        (cRd (J.R₃ labB) J.W (τN.drop (d + a₃))) := hN
  obtain ⟨ht3, hl⟩ := hN'
  rw [drop_shift τN τT d a₃ hdrop] at hl
  have hlen : (τN.take d).length = d := by rw [List.length_take]; omega
  have htk2 : (τN.take (d + a₃)).take J.a₂ = τN.take J.a₂ := by
    rw [List.take_take, ha₂, Nat.min_eq_left (by omega)]
  have hdr2 : (τN.take (d + a₃)).drop J.a₂ = (τT.take a₃).drop aT := by
    rw [take_shift τN τT d a₃ hdrop, ha₂, ← List.drop_drop, List.drop_left' hlen]
  have hta : τN.take J.a₂ = τN.take d ++ τT.take aT := by rw [ha₂, take_shift τN τT d aT hdrop]
  refine ⟨?_, ?_⟩
  · show tRem J.W (τT.take a₃) = some 0
    rw [take_shift τN τT d a₃ hdrop, tRem_shift J.W _ _ hd0] at ht3
    exact ht3
  · show liftC (tailSt J.W (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2) (τT.take a₃))
      (cRd (J.R₃ labB) J.W (τT.drop a₃))
    rcases hc : cRd (J.R₃ labB) J.W (τT.drop a₃) with _ | ⟨ρ, pm, ds⟩
    · rw [hc] at hl
      exact hl.elim
    · rw [hc] at hl
      obtain ⟨ht2, ptr, pm2, ds2, hcr, hpl, hS⟩ := hl
      have hcr' : cRd J.R₂h J.W ((τT.take a₃).drop aT) = some (ptr, pm2, ds2) := by
        rw [← hdr2]
        exact hcr
      have hS' : (J.childSub P').St (τN.take J.a₂) (ptr ++ ρ) := by
        have h := hS
        rw [show (J.childSub P').a = J.a₂ from rfl, htk2] at h
        exact h
      have htT : (τT.take a₃).take aT = τT.take aT := by rw [List.take_take, Nat.min_eq_left haT]
      refine ⟨?_, ptr, pm2, ds2, hcr', hpl, ?_⟩
      · show tRem J.W ((τT.take a₃).take aT) = some 0
        rw [htT]
        have h := ht2
        rw [show (J.childSub P').a = J.a₂ from rfl, htk2, hta, tRem_shift J.W _ _ hd0] at h
        exact h
      · show (childT J R Ks off st hinj hst A iP iA f lbl aT P).St ((τT.take a₃).take aT) (ptr ++ ρ)
        rw [htT]
        obtain ⟨hG, hD⟩ := J.child_dat_eq ha (cutL A lbl P m) P' τN hd hu
        have hy' : ((ptr ++ ρ)[J.kr + 1]?).map (fun r => J.gYP P (J.dec₂ r.1))
            = ((ptr ++ ρ)[J.kr + 1]?).map (fun r => J.gYP P' (J.dec₂ r.1)) := by
          rw [hcr'] at hy
          simp only [Option.map_some, Option.some.injEq] at hy
          rw [List.getElem?_append_left (by omega)]
          exact hy
        rw [childT_St_of J R Ks off st hinj hst A iP iA f lbl aT P P' (τT.take aT) (τN.take J.a₂) m (ptr ++ ρ) hm
          hrun hG hD hy']
        exact hS'

/-- **The `c_T` window escapes at the end of `τ`**: the child's start claim false at `aT`, the BAT member alive at
`τ`, whole steps at `aT` and `a₃`, `aT ≤ a₃ < |τ|` (`LaterWin.handL_end` at `csT`, the hand-off `First3.tail_hand`). -/
theorem ctEnd_everSt (P : List (QB L × Dig)) (τ : List (TItem × Dig)) (haT : aT ≤ a₃) (hlen : a₃ < τ.length)
    (ht : tRem J.W (τ.take aT) = some 0) (ht3 : tRem J.W (τ.take a₃) = some 0)
    (hdead : ¬ (childT J R Ks off st hinj hst A iP iA f lbl aT P).St (τ.take aT) [])
    (hbat : rdAlive J.W (batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P) τ) :
    everSt J.W (handL J.W (csT J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P)) τ := by
  have hok : HandOK J.W τ [headCt J R Ks off st hinj hst A iP iA f lbl aT P,
      batCt J R Ks off st hinj hst A iP iA f lbl aT a₃ labB P] :=
    ⟨fun hS => tail_hand J.W (childT J R Ks off st hinj hst A iP iA f lbl aT P) (J.kr + 2) a₃ (fun _ => true)
      (fun _ => labB) haT τ (le_of_lt hlen) hS, hlen, ht3, hbat⟩
  exact handL_end J.W _ _ τ hok (by show aT ≤ τ.length; omega) ht hdead
    (fun c' hc' => by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
      subst hc'
      exact haT)

end J

/-! ## Fixtures -/

section NonVac

/-- Width-`2` squeezes. -/
def wC : UInt64 → ℕ := fun _ => 2

/-- **The shift premise holds** at a one-absorb prefix. -/
theorem tRemC_ok (d : Fin 64) : tRem wC [(TItem.absorb [] [], d)] = some 0 := rfl

/-- **Failure fixture**: a prefix ending inside a width-`2` squeeze step is not whole steps. -/
theorem tRemC_fail (d : Fin 64) : tRem wC [(TItem.squeeze 0, d)] = some 1 := rfl

/-- The component's non-vacuity (gate convention): `tRemC_ok` (the shift premise `hd0` at a one-absorb prefix);
failure fixture `tRemC_fail` (a prefix inside a squeeze step: `tRem = some 1 ≠ some 0`). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 64
  premises d := tRem wC [(TItem.squeeze 0, d)] = some 1
  honestAccepts d := tRem wC [(TItem.absorb [] [], d)] = some 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 64), tRemC_fail 0, tRemC_ok 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry
