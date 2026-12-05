/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W15: **`M`'s per-window cover under option (a)**
(per-window side events `Xw`, the closure lane's `RelInstR.run_sound_coverR`: `hacc : Acc → ¬ GoodW w → Ev w ∨ Xw w`).

* `noRekey`: no item of a list of operations is rekey-shaped (`TowerExec.rekeyShaped R`: an absorb whose label `R`
  accepts and whose data has 32 bytes) when no absorb label of the list is accepted by `R` (a fact about the protocol's
  constant labels, discharged at the instance by the forest's key separation);
* **`mCover`**: J6's `M` event at a block prover `A` (J's block verifier accepts, with `M` false of the extracted
  table) gives `WinBF.EvMJF` (the forest window's bad event, plugged by `WinBF.mFPlug_ev`) OR `JBlockM.EvXJ` (the
  extraction failure at `M`'s columns, `Xw` of `M`'s window, bounded by `JBlockM.extract_fail_jm`). Proof:
  `JBlockM.jm_cover`, the slots' squeeze count from the core's shape (`Link.slots_shape`), and `noRekey`.

Named premises: `jm_cover`'s (`hPm`, `hgt`, `hgeomL`, `hrowsM`, `hms`, `hdec`, `hsq`), and `hlab` (no absorb label of
J's run through `M` is a rekey label of `R`); none carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `noRekey` at a two-operation list under the empty rekey predicate, and the
failure fixture: under the predicate accepting every label a 32-byte absorb IS rekey-shaped (`cv_fail`), so the label
premise is needed. No new probability bound: `EvMJF ⊆ EvMJ` is `M`'s window event (`WinBF.mFPlug_ev`, the window's round
bound `WinCs.csW_round`, fixture `WinCs.nonVacuity`), `EvXJ` is bounded by `extract_fail_jm`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (rekeyShaped)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF (EvMJF)
open scoped ENNReal

/-- **No item is rekey-shaped** when no absorb label of the operations is a rekey label. -/
theorem noRekey (R : List UInt8 → Bool) : ∀ (c : UInt64) (ops : List Op),
    (∀ l x, Op.absorb l x ∈ ops → R l = false) → ∀ t ∈ opItems c ops, ¬ rekeyShaped R t
  | _, [], _, t, ht, _ => by simp [Exec.opItems] at ht
  | c, .absorb l x :: ops, h, t, ht, hr => by
    simp only [Exec.opItems, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have h1 : R l = true := hr.1
      rw [h l x List.mem_cons_self] at h1
      exact Bool.false_ne_true h1
    · exact noRekey R c ops (fun l' x' h' => h l' x' (List.mem_cons_of_mem _ h')) t ht hr
  | c, .squeeze :: ops, h, t, ht, hr => by
    simp only [Exec.opItems, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hr
    · exact noRekey R (c + 1) ops (fun l' x' h' => h l' x' (List.mem_cons_of_mem _ h')) t ht hr

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`M`'S COVER (option (a))**: J6's `M` event at the block prover `A` gives the forest window's bad event `EvMJF`
or the extraction failure `EvXJ` (`Xw` of `M`'s window). -/
theorem mCover (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (A : OC (QB L) Dig JOut)
    (hdec : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G : QB L → Dig, JBlockAcc key domain J k pr.hdrLen G (A.run G) → Link.sqN (A.run G).1.1 = pr.hdrSq)
    (R : List UInt8 → Bool) (G : QB L → Dig)
    (hlab : ∀ l x, Op.absorb l x ∈ Link.stpsOps (vSJ pr (A.run G)) → R l = false)
    (hev : ∃ bga rs acc, JAccW key domain J k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs)) :
    EvMJF U hbij pr L (by omega) key domain hs hL R A G
      ∨ EvXJ pr.tag L (by omega) key domain hs hL 256 12 A G := by
  obtain ⟨bga, rs, acc, hw, hnm⟩ := hev
  rcases jm_cover U hU hbij pr L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM msX hms A hdec hsq G
    ⟨bga, rs, acc, hw, hnm⟩ with h | h
  · exact Or.inl ⟨h, (Link.slots_shape J.P ((A.run G).1.1, (A.run G).2) (hdec G hw.1).2 hgt).2,
      noRekey R 0 _ hlab⟩
  · exact Or.inr h

/-! ## Non-vacuity -/

section NonVac

/-- **Failure fixture**: under the predicate accepting every label, a 32-byte absorb IS rekey-shaped. -/
theorem cv_fail : rekeyShaped (fun _ => true) (.absorb [1] (List.replicate 32 0)) := ⟨rfl, by simp⟩

/-- The component's non-vacuity (gate convention): no item of `[absorb, squeeze]` is rekey-shaped under the empty
rekey predicate, and a 32-byte absorb is rekey-shaped under the full one. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ∀ l x, Op.absorb l x ∈ ops → (fun _ : List UInt8 => false) l = false
  honestAccepts ops := (∀ t ∈ opItems 0 ops, ¬ rekeyShaped (fun _ => false) t)
    ∧ rekeyShaped (fun _ => true) (.absorb [1] (List.replicate 32 0))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[.absorb [1] [], .squeeze], fun _ _ _ => rfl, noRekey (fun _ => false) 0 _ (fun _ _ _ => rfl), cv_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv
