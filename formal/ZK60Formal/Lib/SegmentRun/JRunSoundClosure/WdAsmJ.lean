/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 4 (skeleton): **`wdJT`, J's 213
windows from the stage windows and the per-block kinds, with `hroot`, `he`, `hround`, `hstab` from per-window
`WinOK`**, and the per-kind caps at `ConstJ.εJ`.

* **`gJ gS gB`** (`JWin5 → one-window family`: stage `s` to `gS s`, block `(k, j)` to `gB k j`), **`wdJT`** `:= wdOf
  (gJ gS gB)`; `wdJT_root` (`hroot := rtJ cR cT` from the components' roots), **`wdJT_ok`** (every window `WinOK`
  from the components'), **`wdJT_he`** (`he` at `εJ` from the components' caps), **`wdJT_round`**, **`wdJT_stab`** (the
  bundle's `hround`, `hstab` in `TwinJTR.J7FixedStmtVerifyDataTR`'s form);
* the per-kind caps at `εJ` (`ConstJ.capN`): `εJ_m` (`maskEps 34 23`), `εJ_sc` (`scEps 5`), `εJ_rel`
  (`5·scEps 80`), `εJ_io` (`1·scEps 1`), `εJ_lk` (`scEps 35422208`), `εJ_later` (the block later rungs' `ljCapL`), and
  the stage windows' `εJ_cen`, `εJ_inLk`, `εJ_inSd`, `εJ_outLk`, `εJ_outSd` (`WdRunJ`, `WdStgJ`, `WdTwJ`'s caps).

Open in this part (the instance data the components are built from, per adversary and statement): the per-block
profiles, header counts and kind schedules; the tower kinds' schedules and their `WinOK` premises; `εJ_first` and
`εJ_bind` (the block first rung's and bind's caps at J's block geometry).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `wdJT` at census components on every window is `WinOK` at cap `0`
(`fxAsm_ok`) and its roots are `rtJ` at a one-point root type (`fxAsm_root`); failure fixture `fxAsm_fail`: with one
component's cap `1`, `he` at `εJ` fails at the census window (`capN .census = 0`). No new probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdRunJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdStgJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdTwJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.J (blocks)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc (scEps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (rtJ onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK wd_round wd_stab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJ (uJ capB capS capN εJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (wdOf wdOf_ok capM_J capSc_J capRel_J capIO_J capLk_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdStgJ (capInLk_J capInSd_J capOutLk_J capOutSd_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdTwJ (w2V w3V bV ljCapL_blk_le)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ConstJT (ljRad)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPlug (ljCapL)
open scoped ENNReal

/-! ## 1. The family -/

section Fam

variable {ι It Q D α : Type}

/-- **J's windows from their components**: stage `s` to `gS s`, block `k`'s kind `j` to `gB k j`. -/
def gJ (gS : JStW4 → Wins Unit ι It Q D α) (gB : Fin blocks → JBW8 → Wins Unit ι It Q D α) :
    JWin5 → Wins Unit ι It Q D α
  | .inl s => gS s
  | .inr p => gB p.1 p.2

/-- **J's window family.** -/
def wdJT (gS : JStW4 → Wins Unit ι It Q D α) (gB : Fin blocks → JBW8 → Wins Unit ι It Q D α) :
    Wins JWin5 ι It Q D α :=
  wdOf (gJ gS gB)

variable (gS : JStW4 → Wins Unit ι It Q D α) (gB : Fin blocks → JBW8 → Wins Unit ι It Q D α)

/-- **`hroot`**: stage windows and run kinds on `cR`, the rungs on `cT`. -/
theorem wdJT_root (cR cT : ι) (hS : ∀ s, (gS s).root () = cR)
    (hB : ∀ k j, (gB k j).root () = if onT j then cT else cR) :
    ∀ w, (wdJT gS gB).root w = rtJ cR cT w
  | .inl s => hS s
  | .inr p => hB p.1 p.2

variable [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It)
  (εS : JStW4 → ℝ≥0∞) (εB : Fin blocks → JBW8 → ℝ≥0∞) (nS : JStW4 → ℕ) (nB : Fin blocks → JBW8 → ℕ)

/-- The per-window caps and heads bounds. -/
def εOfJ : JWin5 → ℝ≥0∞
  | .inl s => εS s
  | .inr p => εB p.1 p.2

def nOfJ : JWin5 → ℕ
  | .inl s => nS s
  | .inr p => nB p.1 p.2

/-- **Every window `WinOK`** from the components'. -/
theorem wdJT_ok (hS : ∀ s, WinOK C Stp (gS s) (εS s) (nS s) ())
    (hB : ∀ k j, WinOK C Stp (gB k j) (εB k j) (nB k j) ()) :
    ∀ w, WinOK C Stp (wdJT gS gB) (εOfJ εS εB w) (nOfJ nS nB w) w :=
  wdOf_ok C Stp (gJ gS gB) _ _ (fun w => match w with
    | .inl s => hS s
    | .inr p => hB p.1 p.2)

/-- **`he` at `εJ`** from the components' caps. -/
theorem wdJT_he (hS : ∀ s, WinOK C Stp (gS s) (εS s) (nS s) ())
    (hB : ∀ k j, WinOK C Stp (gB k j) (εB k j) (nB k j) ())
    (hcS : ∀ s, εS s ≤ εJ (.inl s)) (hcB : ∀ k j, εB k j ≤ εJ (.inr (k, j))) :
    ∀ w τ it, (wdJT gS gB).e w τ it ≤ εJ w := by
  intro w τ it
  refine ((wdJT_ok gS gB C Stp εS εB nS nB hS hB w).e τ it).trans ?_
  rcases w with s | ⟨k, j⟩
  · exact hcS s
  · exact hcB k j

/-- **`hround`** in the bundle's form. -/
theorem wdJT_round (hS : ∀ s, WinOK C Stp (gS s) (εS s) (nS s) ())
    (hB : ∀ k j, WinOK C Stp (gB k j) (εB k j) (nB k j) ()) :
    ∀ w P τ it, (wdJT gS gB).inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ (wdJT gS gB).St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → D)).toOuterMeasure
        {b | (wdJT gS gB).St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ (wdJT gS gB).e w τ it :=
  wd_round C Stp (wdJT gS gB) _ _ (wdJT_ok gS gB C Stp εS εB nS nB hS hB)

/-- **`hstab`** in the bundle's form. -/
theorem wdJT_stab (hS : ∀ s, WinOK C Stp (gS s) (εS s) (nS s) ())
    (hB : ∀ k j, WinOK C Stp (gB k j) (εB k j) (nB k j) ()) :
    ∀ w (H : Q → D) (P P' : List (Q × D)) (τ : List (It × D)) (qs : List Q),
      (C.toEnc ((wdJT gS gB).root w)).Chain H τ qs → (wdJT gS gB).inW w (τ.map Prod.fst) →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
      ((wdJT gS gB).St w P τ ↔ (wdJT gS gB).St w P' τ) ∧ ∀ (it : It) (ds : List D),
        ((wdJT gS gB).St w P (τ ++ Stp.ents it ds) ↔ (wdJT gS gB).St w P' (τ ++ Stp.ents it ds)) :=
  wd_stab C Stp (wdJT gS gB) _ _ (wdJT_ok gS gB C Stp εS εB nS nB hS hB)

end Fam

/-! ## 2. The per-kind caps at `εJ` -/

section Caps

theorem εJ_m {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) (k : Fin blocks) :
    maskEps (K := K) 34 23 ≤ εJ (.inr (k, .m)) :=
  capM_J hK

theorem εJ_sc (k : Fin blocks) : scEps 5 ≤ εJ (.inr (k, .sc)) := capSc_J

theorem εJ_rel (k : Fin blocks) : ((5 : ℕ) : ℝ≥0∞) * scEps 80 ≤ εJ (.inr (k, .rel)) := capRel_J

theorem εJ_io (k : Fin blocks) : ((1 : ℕ) : ℝ≥0∞) * scEps 1 ≤ εJ (.inr (k, .io)) := capIO_J

theorem εJ_lk (k : Fin blocks) : scEps 35422208 ≤ εJ (.inr (k, .lk)) := capLk_J

theorem εJ_later {K : Type} [Fintype K] (hK : Fintype.card K = gP ^ 2) (k : Fin blocks) :
    ljCapL K w2V w3V bV (2 ^ w2V.codeLog) (2 ^ w3V.codeLog) (ljRad w2V) (ljRad w3V) (2 ^ bV.codeLog) (ljRad bV)
      ≤ εJ (.inr (k, .later)) :=
  ljCapL_blk_le K hK

theorem εJ_cen : (0 : ℝ≥0∞) ≤ εJ (.inl .census) := zero_le

theorem εJ_inLk : scEps (2 ^ 19) ≤ εJ (.inl .inLk) := capInLk_J

theorem εJ_inSd : ((2 : ℕ) : ℝ≥0∞) * scEps 4 ≤ εJ (.inl .inSd) := capInSd_J

theorem εJ_outLk : scEps (2 ^ 16) ≤ εJ (.inl .outLk) := capOutLk_J

theorem εJ_outSd : 2 * scEps 12 ≤ εJ (.inl .outSd) := capOutSd_J

end Caps

/-! ## Non-vacuity -/

section NonVac

/-- Census components everywhere. -/
def fxSJ : JStW4 → Wins Unit Unit Unit Unit Unit Unit := fun _ => WdStgJ.wCen ()
def fxBJ : Fin blocks → JBW8 → Wins Unit Unit Unit Unit Unit Unit := fun _ _ => WdStgJ.wCen ()

theorem fxAsm_ok (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit) :
    ∀ w, WinOK C S (wdJT fxSJ fxBJ) (εOfJ (fun _ => 0) (fun _ _ => 0) w) (nOfJ (fun _ => 0) (fun _ _ => 0) w) w :=
  wdJT_ok fxSJ fxBJ C S _ _ _ _ (fun _ => WdStgJ.wCen_ok C S ()) (fun _ _ => WdStgJ.wCen_ok C S ())

theorem fxAsm_root : ∀ w, (wdJT fxSJ fxBJ).root w = rtJ () () w :=
  wdJT_root fxSJ fxBJ () () (fun _ => rfl) (fun _ j => by cases onT j <;> rfl)

/-- **Failure fixture**: a component of cap `1` at the census window breaks `he` at `εJ` (`capN .census = 0`). -/
theorem fxAsm_fail : ¬ ((1 : ℝ≥0∞) ≤ εJ (.inl .census)) := by
  show ¬ ((1 : ℝ≥0∞) ≤ ((0 : ℕ) : ℝ≥0∞) * uJ)
  simp

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (∀ (C : ChainEncF Unit Unit Unit Unit) (S : Steps Unit),
    ∀ w, WinOK C S (wdJT fxSJ fxBJ) (εOfJ (fun _ => 0) (fun _ _ => 0) w) (nOfJ (fun _ => 0) (fun _ _ => 0) w) w)
    ∧ ∀ w, (wdJT fxSJ fxBJ).root w = rtJ () () w
  honestAccepts _ := ¬ ((1 : ℝ≥0∞) ≤ εJ (.inl .census))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxAsm_ok, fxAsm_root⟩, fxAsm_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ
