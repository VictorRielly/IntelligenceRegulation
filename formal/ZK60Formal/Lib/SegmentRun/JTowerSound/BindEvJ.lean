/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (1), completed: **the bind window's
index, starts, event and cover at J**.

Under option (a) block `k`'s bind window is `JWin5`'s `.inr (k, .bind)` (`CBBind`), on the run root (one root for the
whole run, the global run rule `Wrun`). This file gives its remaining facts, generic in the forest rule `Wf` (at
assembly `Wrun`):

* the window EVENT, generic: **`evWin C Stp Wd A chs w G`** (`w` not escaped at its first `Wd.s w` heads, escaped at its
  end, on the run's log) and `evWin_hEv` (it IS `CBBind.jrun_rel_inst5`'s `hEv` at `Ev := evWin ..`);
* the split predicate from any event family: **`bndOf Ev k G`** (`k` is a block and `Ev` holds at its bind window),
  `bndOf_fin`; **`bindJ_cover`** (closure B's `hacc` at every bind window when `bnd := bndOf Ev`: a bind window not good
  IS its event, `CBBind.cb5_bind_cover`): the cover is trivial, the event is the bind window's own;
* the STARTS: head start `sHd`, entry start `sEnt := a₁ - 1` (the run's entries before the bind's fourth absorb, so
  the bind's draws at entry `a₁` are past it); the head-shape fact **`HdShape hd S sHd sEnt`** (on every output the
  first `sHd` heads give exactly `sEnt` entries, or there are no heads), `hdShape_hhd`, `hdShape_hhdE` (the two start
  bounds of `LaterKWin2`); **`bindHd_take`** (for heads `liftF kB (stpHeads 0 (pre ++ post))` the first `|pre|` heads
  give `|stpsOps pre|` entries, from the parse of `pre` ALONE: `StpOK (Wf (· + off kB)) 0 pre`, the steps' fit and no
  rekey-shaped head), **`hdShape_lift`** (`HdShape` from that form);
* the window's start facts at J's first rung: **`bindW_start`** (not escaped at its head start, `LaterKWin2.lK2_start`)
  and **`bindW_cov`** (RunFS's `hcov`, `LaterKWin2.lK2_cov`).

The rule premise: the bind window's facts here read `Wf` only through the PARSE of the run's steps before the bind's
fourth absorb (`StpOK` of `pre`, closure B's parse of the run under `Wrun`), never through a block profile's rule; the
bind's own squeeze (counter `cB_k`, width `wT`) is read by the bind's state `rdAlive Wf`, whose premise
`Wf (cB_k + off kB) = wT` is needed only where the window's state is identified with the bind's batched claim (the
first-rung window's cover).

No probability bound is added (the bind window's bound is `BindWin.bindW_round`). Witness (`nonVacuity`): the head
shape holds at one width-`2` squeeze head (`bvHd_ok`: `sHd = 1`, `sEnt = 2`); `bndOf` at the event family "the window
is block `0`'s bind window" holds at block `0` (`bvBnd`). Failure fixture `bvHd_fail`: at the same head the shape with
`sEnt = 1` fails (the entry start counts the wide step's entries).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindWin
import ZK60Formal.Lib.SegmentRun.JTowerSound.CutJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBBind

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BindEvJ

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock rekeyShaped keyBytes Role)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 JWin4 jwGood4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5 jwGood5 cb5_bind_cover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcBrH JcCsIOD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (liftNK_take_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2 lK2_start lK2_cov)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs bindCs_win)
open scoped ENNReal

/-! ## 1. The window event -/

section Ev

variable {W ι It Q D α : Type}

/-- **A window's event on the run**: window `w` is not escaped at its first `Wd.s w` heads and escaped at its end, its
state read with the run's log (`CBBind.jrun_rel_inst5`'s `hEv` shape). -/
def evWin (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (A : OC Q D α)
    (chs : α → List (ι × List It)) (w : W) (G : Q → D) : Prop :=
  ¬ Wd.St w ((runF C Stp A chs).runLog G).2
      ((C.toEnc (Wd.root w)).chainFrom G [] (((Wd.heads w (A.run G)).take (Wd.s w)).flatMap Stp.items))
    ∧ Wd.St w ((runF C Stp A chs).runLog G).2
      ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w (A.run G)).flatMap Stp.items))

/-- **`hEv` at the window event** (the event is the shape `hEv` asks). -/
theorem evWin_hEv (C : ChainEncF ι It Q D) (Stp : Steps It) (Wd : Wins W ι It Q D α) (A : OC Q D α)
    (chs : α → List (ι × List It)) (w : W) (G : Q → D) (h : evWin C Stp Wd A chs w G) :
    ¬ Wd.St w ((runF C Stp A chs).runLog G).2
        ((C.toEnc (Wd.root w)).chainFrom G [] (((Wd.heads w (A.run G)).take (Wd.s w)).flatMap Stp.items))
      ∧ Wd.St w ((runF C Stp A chs).runLog G).2
        ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w (A.run G)).flatMap Stp.items)) :=
  h

end Ev

/-! ## 2. The split predicate and the bind window's cover -/

section Bnd

variable {L : ℕ}

/-- **The split predicate of an event family**: `k` is a block and the event holds at its bind window. At assembly
`Ev := evWin ..`, so `bndOf Ev k` is block `k`'s bind window's event (`EvBindJ`). -/
def bndOf (Ev : JWin5 → (QB L → Dig) → Prop) (k : ℕ) (G : QB L → Dig) : Prop :=
  ∃ h : k < blocks, Ev (.inr (⟨k, h⟩, .bind)) G

theorem bndOf_fin (Ev : JWin5 → (QB L → Dig) → Prop) (k : Fin blocks) (G : QB L → Dig) :
    bndOf Ev k.1 G ↔ Ev (.inr (k, .bind)) G :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨k.2, h⟩⟩

variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
  (fH : (HIn → Dig) → SrcC → FirstBlock FP) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
  (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop)

/-- **THE BIND WINDOW'S COVER** (closure B's `hacc` at `.inr (k, .bind)`, with `bnd := bndOf Ev`): a bind window that
is not good is in its own event. -/
theorem bindJ_cover (Ev Xw : JWin5 → (QB L → Dig) → Prop) (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (bndOf Ev) (.inr (k, .bind)) G) :
    Ev (.inr (k, .bind)) G ∨ Xw (.inr (k, .bind)) G :=
  Or.inl ((bndOf_fin Ev k G).mp (cb5_bind_cover U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat
    π ix hlp lkIn lkOut (bndOf Ev) G k h).2)

end Bnd

/-! ## 3. The starts -/

section Hd

/-- **The head shape**: on every output the first `sHd` heads give exactly `sEnt` entries, or there are no heads. -/
def HdShape {It α : Type} (hd : α → List It) (S : Steps It) (sHd sEnt : ℕ) : Prop :=
  ∀ a, hd a = [] ∨ (((hd a).take sHd).flatMap S.items).length = sEnt

variable {It α : Type} {hd : α → List It} {S : Steps It} {sHd sEnt : ℕ}

/-- `LaterKWin2`'s `hhd` from the head shape. -/
theorem hdShape_hhd (h : HdShape hd S sHd sEnt) (a : α) : (((hd a).take sHd).flatMap S.items).length ≤ sEnt := by
  rcases h a with h0 | h1
  · rw [h0]
    simp
  · exact h1.le

/-- `LaterKWin2`'s `hhdE` from the head shape (a positive head start). -/
theorem hdShape_hhdE (h0 : 0 < sHd) (h : HdShape hd S sHd sEnt) (a : α) (hl : sHd ≤ (hd a).length) :
    sEnt ≤ (((hd a).take sHd).flatMap S.items).length := by
  rcases h a with he | h1
  · rw [he, List.length_nil] at hl
    omega
  · exact h1.ge

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The first `|pre|` heads of a run's lifted step heads give `|stpsOps pre|` entries**, from the parse of `pre`
alone (the rule read at the key's offset), its heads' fit and no rekey-shaped head. -/
theorem bindHd_take (kB : Option Dig) (hk : Ks kB) (pre post : List Link.Stp)
    (hok : Link.StpOK (fun c => Wf (c + off kB)) 0 pre)
    (hfit : ∀ it ∈ Link.stpHeads 0 pre, it.Ok ∧ it.len ≤ L)
    (hnr : ∀ t ∈ Link.stpHeads 0 (pre ++ post), ¬ rekeyShaped R t) :
    (((liftF R Ks L kB hk (Link.stpHeads 0 (pre ++ post))).take pre.length).flatMap
      (stepsF R Ks L off Wf hW hW64).items).length = (Link.stpsOps pre).length := by
  have e := congrArg List.length (flatMap_stepsF_val R Ks L off Wf hW hW64
    ((liftF R Ks L kB hk (Link.stpHeads 0 (pre ++ post))).take pre.length))
  rw [List.length_map] at e
  rw [e, wsMapTake, liftF_val, liftNK_take_len R L kB off (off kB) rfl Wf hW hW64 _ hnr pre.length,
    ZK60.Lib.SegmentRun.JTower.stpHeads_append, liftItems_append L _ _ hfit]
  have hlen : (liftItems L (Link.stpHeads 0 pre)).length = pre.length := by
    have h1 := congrArg List.length (liftItems_val L _ hfit)
    rw [List.length_map, ZK60.Lib.SegmentRun.JTower.stpHeads_length] at h1
    exact h1
  rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]
  have h2 := congrArg List.length (Link.flatMap_stpHeads L (fun c => Wf (c + off kB)) (fun _ => hW _)
    (fun _ => hW64 _) 0 pre hok hfit)
  rw [List.length_map, opItems_length] at h2
  exact h2

/-- **The head shape of a run's lifted step heads**: on every output either no heads, or heads
`liftF kB (stpHeads 0 (pre ++ post))` whose part `pre` has `sHd` steps and `sEnt` operations and parses. -/
theorem hdShape_lift (kB : Option Dig) (hk : Ks kB) (hd : α → List (ItF R Ks L)) (sHd sEnt : ℕ)
    (hform : ∀ a, hd a = [] ∨ ∃ pre post : List Link.Stp,
      hd a = liftF R Ks L kB hk (Link.stpHeads 0 (pre ++ post)) ∧ pre.length = sHd
        ∧ (Link.stpsOps pre).length = sEnt ∧ Link.StpOK (fun c => Wf (c + off kB)) 0 pre
        ∧ (∀ it ∈ Link.stpHeads 0 pre, it.Ok ∧ it.len ≤ L)
        ∧ ∀ t ∈ Link.stpHeads 0 (pre ++ post), ¬ rekeyShaped R t) :
    HdShape hd (stepsF R Ks L off Wf hW hW64) sHd sEnt := by
  intro a
  rcases hform a with h0 | ⟨pre, post, he, hl, hs, hok, hfit, hnr⟩
  · exact Or.inl h0
  · refine Or.inr ?_
    rw [he, ← hl, ← hs]
    exact bindHd_take R Ks off Wf hW hW64 kB hk pre post hok hfit hnr

end Hd

/-! ## 4. The bind window's start facts at J's first rung -/

section Plug

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra ZK60.Circuit.GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := ZK60.Circuit.GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (off : Option Dig → UInt64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (sh : ZK60.B6b.TowerExec.Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ) (nA dA dH : ℕ)
  (pos : Fin (2 ^ sh.codeLog) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (Pb : BlockParams) (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log, at the forest rule `Wf`, the run's reader `absDigC (chainEncB key ..)`. -/
local notation "jB" => ZK60.Lib.SegmentRun.JTowerSound.FirstJ.jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk xOf tags
  h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef Pb xW2

variable {W α : Type} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)} {w : W}
  {εmax : ℝ≥0∞} {sHd : ℕ} {kB : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}

/-- **The bind window is not escaped at its head start** (entry start `a₁ - 1`, the bind's draws at `a₁`). -/
theorem bindW_start (ha : 0 < a₁)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd (a₁ - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a₁ - 1)) (P : List (QB L × Dig)) (G : QB L → Dig) (a : α) :
    ¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items)) :=
  lK2_start (hinj := hinj) (hst := hst) (bindCs_win (jB) (a₁ - 1) (by show a₁ - 1 < a₁; omega)) hw P G a
    (hdShape_hhd hsh a)

/-- **RunFS's `hcov` at the bind window** (a positive head start). -/
theorem bindW_cov (h0 : 0 < sHd)
    (hw : IsLWinK2 R Ks st kB domT hLT off Wf (bindCs (jB)) [⟨a₁, (jB).R₁, (jB).errB⟩] εmax sHd (a₁ - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a₁ - 1)) :
    ∀ a pre it post, Wd.heads w a = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap (stepsF R Ks L off Wf hW hW64).items) :=
  lK2_cov hw (fun a hl => hdShape_hhdE h0 hsh a hl)

end Plug

/-! ## Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (lk2S lk2_len)

/-- **The head shape at one width-`2` squeeze head**: `sHd = 1`, `sEnt = 2`. -/
theorem bvHd_ok : HdShape (fun _ : Unit => [sq1 0]) lk2S 1 2 :=
  fun _ => Or.inr lk2_len

/-- **Failure fixture**: at the same head the shape with `sEnt = 1` fails (the wide step gives two entries). -/
theorem bvHd_fail : ¬ HdShape (fun _ : Unit => [sq1 0]) lk2S 1 1 := by
  intro h
  rcases h () with h0 | h1
  · exact List.cons_ne_nil _ _ h0
  · rw [lk2_len] at h1
    omega

/-- **The split predicate at block `0`'s bind window** holds for the event family naming that window. -/
theorem bvBnd : ∀ G : QB 64 → Dig, bndOf (fun w _ => w = .inr (⟨0, by decide⟩, .bind)) 0 G :=
  fun _ => ⟨by decide, rfl⟩

/-- The component's non-vacuity (gate convention): the head shape at a wide head (`bvHd_ok`), the split predicate at
block `0`'s bind window (`bvBnd`); failure fixture `bvHd_fail` (the shape with the single-entry count fails). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ HdShape (fun _ : Unit => [sq1 0]) lk2S 1 1
  honestAccepts _ := HdShape (fun _ : Unit => [sq1 0]) lk2S 1 2
    ∧ ∀ G : QB 64 → Dig, bndOf (fun w _ => w = .inr (⟨0, by decide⟩, .bind)) 0 G

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), bvHd_fail, bvHd_ok, bvBnd⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.BindEvJ
