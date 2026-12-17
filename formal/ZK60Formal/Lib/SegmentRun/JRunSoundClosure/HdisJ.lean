/-
Profile J (`w16b6j-dev-v1`), lane J7 instance (D108), the window family at J, part 8: **the bind windows bounded to
their blocks' spans and the bundle's `hdis`** (`CBSeg`'s ruling on FINDING 15: the bind window sits on the run root, so
its range `csIn sEnt`, unbounded above, is cut at its block's end).

* **`ubJ hi`**: block `k`'s bind window ends at `hi k`; every other window keeps its range;
* **`wdB gS g hi`** `:= CBSeg.bndW (WdAsmJ.wdJT gS g) (ubJ hi)`: the bounded family (the bundle's `Wd`);
* **`wdB_ok`**: every window of it is `WinOK` (from the unbounded family's, `CBSeg.winOK_bndW`, when each bind window's
  heads carry fewer than `hi k` items); `wdB_root`, `wdB_e` (root, caps unchanged);
* **`hdisJ`**: the bundle's `hdis` on the run root from ranges (`CBFor2.hdis_of_ranges_top` at `CBSeg.sgJB`):
  block `k`'s run-root kinds in `[lo k, hi k)`, OUT-C's two windows from `loT` on, the spans ordered
  (`hrg : k₁ < k₂ → hi k₁ ≤ lo k₂`, the bundle's own field) and below `loT`;
* **`wdB_hdis`**: `hdis` for `wdB` from the components' range facts (the bounded block kinds below `hi k` by their
  own ends, the bind by `ubJ`);
* **`gBJ_rg`**: at J's block windows (`WdJ.gBJ`), the run-root kinds' range facts from `lo k ≤ hdrLen_k` and
  `eI k ≤ hi k` (their starts are `hdrLen + 8`, `hdrLen + posA + 1`, `hdrLen + posH + 1`).

Premises (public position facts, none carrying a conclusion): `lo k ≤ (b4 k).hdrLen`, `eI k ≤ hi k`, the bind window's
entry start at or after `lo k`, OUT-C's starts at or after `loT`, `hi k ≤ loT`, the spans' order, the bind heads'
count below `hi k`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `ubJ` bounds a bind window and leaves `M` free; failure fixture
`fxUb_fail`: a two-block span with `hi 0 > lo 1` is not ordered (the order premise is load-bearing). No new
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WdJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBSeg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.J (blocks)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBForest (onT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBSeg (bndW winOK_bndW sgJB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (hdis_of_ranges_top)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdAsmJ (wdJT)
open scoped ENNReal

/-! ## 1. The bound and the bounded family -/

/-- **The bind windows' ends**: block `k`'s bind window ends at `hi k`. -/
def ubJ (hi : ℕ → ℕ) : JWin5 → Option ℕ
  | .inr (k, .bind) => some (hi k.1)
  | _ => none

section Fam

variable {ι It Q D α : Type}
  (gS : JStW4 → Wins Unit ι It Q D α) (g : Fin blocks → JBW8 → Wins Unit ι It Q D α) (hi : ℕ → ℕ)

/-- **The bounded family** (the bundle's `Wd`). -/
def wdB : Wins JWin5 ι It Q D α := bndW (wdJT gS g) (ubJ hi)

theorem wdB_root (w : JWin5) : (wdB gS g hi).root w = (wdJT gS g).root w := rfl

theorem wdB_e (w : JWin5) : (wdB gS g hi).e w = (wdJT gS g).e w := rfl

/-- **Every window of the bounded family is `WinOK`**, when each bind window's heads carry fewer than `hi k` items. -/
theorem wdB_ok [Fintype D] [Nonempty D] (C : ChainEncF ι It Q D) (Stp : Steps It) (εw : JWin5 → ℝ≥0∞)
    (nw : JWin5 → ℕ) (hok : ∀ w, WinOK C Stp (wdJT gS g) (εw w) (nw w) w)
    (hnb : ∀ k : Fin blocks, nw (.inr (k, .bind)) < hi k.1) :
    ∀ w, WinOK C Stp (wdB gS g hi) (εw w) (nw w) w := by
  intro w
  refine winOK_bndW C Stp (wdJT gS g) (ubJ hi) w (εw w) (nw w) (hok w) (fun e he => ?_)
  rcases w with s | ⟨k, j⟩
  · exact absurd he (by simp [ubJ])
  · by_cases hb : j = .bind
    · subst hb
      obtain rfl : hi k.1 = e := Option.some.inj he
      exact hnb k
    · have hn : ubJ hi (.inr (k, j)) = none := by
        cases j <;> first | rfl | exact absurd rfl hb
      rw [hn] at he
      exact absurd he (by simp)

end Fam

/-! ## 2. `hdis` from ranges -/

/-- The segments' starts: block `k` at `lo k`, OUT-C at `loT`. -/
def loS (lo : ℕ → ℕ) (loT : ℕ) : Fin blocks ⊕ Unit → ℕ
  | .inl k => lo k.1
  | .inr _ => loT

/-- The segments' ends (OUT-C's is unbounded; `0` is never read). -/
def hiS (hi : ℕ → ℕ) : Fin blocks ⊕ Unit → ℕ
  | .inl k => hi k.1
  | .inr _ => 0

theorem sgJB_blk (k : Fin blocks) (j : JBW8) (hj : onT j = false) :
    sgJB (.inr (k, j)) = some (.inl k) := by
  simp [sgJB, hj]

section Dis

variable {ι It Q D α : Type} (Wd : Wins JWin5 ι It Q D α) (c : ι) (lo hi : ℕ → ℕ) (loT : ℕ)

/-- **`hdis` at J from ranges.** -/
theorem hdisJ
    (hrgB : ∀ (k : Fin blocks) (j : JBW8) (its : List It), Wd.root (.inr (k, j)) = c → onT j = false →
      Wd.inW (.inr (k, j)) its → lo k.1 ≤ its.length ∧ its.length < hi k.1)
    (hrgO : ∀ (s : JStW4) (its : List It), (s = .outLk ∨ s = .outSd) → Wd.root (.inl s) = c →
      Wd.inW (.inl s) its → loT ≤ its.length)
    (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) (htop : ∀ k : Fin blocks, hi k.1 ≤ loT) (τ : List (It × D)) :
    ∀ w w' a b, Wd.root w = c → Wd.root w' = c → sgJB w = some a → sgJB w' = some b →
      Wd.inW w (τ.map Prod.fst) → Wd.inW w' (τ.map Prod.fst) → a = b := by
  refine hdis_of_ranges_top Wd sgJB c (.inr ()) (loS lo loT) (hiS hi) ?_ ?_ ?_ _
  · intro w a its hr ha hin
    rcases w with s | ⟨k, j⟩
    · rcases s with _ | _ | _ | _ | _
      · exact absurd ha (by simp [sgJB])
      · exact absurd ha (by simp [sgJB])
      · exact absurd ha (by simp [sgJB])
      · obtain rfl : (Sum.inr () : Fin blocks ⊕ Unit) = a := Option.some.inj ha
        exact ⟨hrgO .outLk its (Or.inl rfl) hr hin, fun h => absurd rfl h⟩
      · obtain rfl : (Sum.inr () : Fin blocks ⊕ Unit) = a := Option.some.inj ha
        exact ⟨hrgO .outSd its (Or.inr rfl) hr hin, fun h => absurd rfl h⟩
    · cases hj : onT j
      · rw [sgJB_blk k j hj] at ha
        obtain rfl := Option.some.inj ha
        have h := hrgB k j its hr hj hin
        exact ⟨h.1, fun _ => h.2⟩
      · exact absurd ha (by simp [sgJB, hj])
  · intro a b ha hb hab
    rcases a with ka | ⟨⟩
    · rcases b with kb | ⟨⟩
      · have hne : ka.1 ≠ kb.1 := fun h => hab (congrArg Sum.inl (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl (hrg _ _ h)
        · exact Or.inr (hrg _ _ h)
      · exact absurd rfl hb
    · exact absurd rfl ha
  · intro a ha
    rcases a with k | ⟨⟩
    · exact htop k
    · exact absurd rfl ha

end Dis

section DisB

variable {ι It Q D α : Type}
  (gS : JStW4 → Wins Unit ι It Q D α) (g : Fin blocks → JBW8 → Wins Unit ι It Q D α)
  (c : ι) (lo hi : ℕ → ℕ) (loT : ℕ)

/-- **`hdis` for the bounded family** from the components' range facts: block `k`'s bounded run-root kinds inside
`[lo k, hi k)`, its bind window from `lo k` on (cut at `hi k` by `ubJ`), OUT-C's windows from `loT` on. -/
theorem wdB_hdis
    (hgr : ∀ (k : Fin blocks) (j : JBW8) (its : List It), onT j = false → j ≠ .bind → (g k j).inW () its →
      lo k.1 ≤ its.length ∧ its.length < hi k.1)
    (hgb : ∀ (k : Fin blocks) (its : List It), (g k .bind).inW () its → lo k.1 ≤ its.length)
    (hgO : ∀ (s : JStW4) (its : List It), (s = .outLk ∨ s = .outSd) → (gS s).inW () its → loT ≤ its.length)
    (hrg : ∀ k₁ k₂, k₁ < k₂ → hi k₁ ≤ lo k₂) (htop : ∀ k : Fin blocks, hi k.1 ≤ loT) (τ : List (It × D)) :
    ∀ w w' a b, (wdB gS g hi).root w = c → (wdB gS g hi).root w' = c → sgJB w = some a → sgJB w' = some b →
      (wdB gS g hi).inW w (τ.map Prod.fst) → (wdB gS g hi).inW w' (τ.map Prod.fst) → a = b := by
  refine hdisJ (wdB gS g hi) c lo hi loT ?_ ?_ hrg htop τ
  · intro k j its _ hj hin
    by_cases hb : j = .bind
    · subst hb
      exact ⟨hgb k its hin.1, hin.2 (hi k.1) rfl⟩
    · exact hgr k j its hj hb hin.1
  · intro s its hs _ hin
    exact hgO s its hs hin.1

end DisB

/-! ## 3. The range facts at J's block windows -/

section RgJ

open ZK60.Exec.Block ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdJ (gBJ prB)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hcard : 78 < Fintype.card K)
variable (Rm : List UInt8 → Bool) {L : ℕ} (h64 : 64 ≤ L)
variable (key : Option Dig) (kO : Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)
variable (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k))
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (hP : ∀ k, (b4 k).jp.P = jPk tag ioIn ioOut checkOpening Rp k)
variable (hdrSq : ℕ → ℕ) (h1 : ∀ k, (b4 k).hdrLen + 1389 ≤ 2 ^ 20) (h2 : ∀ k, hdrSq k + 935 < 2 ^ 64)
variable {α : Type} (fK : ℕ → α → JOut) (Ap : OC (QB L) Dig α)
variable (Zh : ℕ → JOut → List Link.Stp) (sH eI : ℕ → ℕ)
variable (Alk : ℕ → List (QB L × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : ℕ → TbIxU1 → Tup K)
  (mlk : ℕ → List (QB L × Dig) → TbIxU1 → K)
variable (sh : (k : ℕ) → AlgShape (b4 k).jp.P) (dt : (k : ℕ) → AlgData K L (sh k))
  (Dof : (k : ℕ) → Cuts3 L → RootsO → CmData K (b4 k).jp.P) (nG : ℕ → ℕ)
variable (m : ℕ → ℕ) (h21 : ∀ k, m k ≤ (b4 k).jp.P.draws 21) (h22 : ∀ k, m k ≤ (b4 k).jp.P.draws 22)
  (aIn aOut bIn bOut : (k : ℕ) → Cuts3 L → RootsO → (Fin (m k) → Bool) → K)
variable (gT : Fin blocks → JBW8 → Wins Unit JRootT (ItF Rm (KsT key kO) L) (QB L) Dig α)

/-- **The run-root block kinds' ranges at J**: inside `[lo k, hi k)` when `lo k ≤ hdrLen_k` and `eI k ≤ hi k`. -/
theorem gBJ_rg (lo hi : ℕ → ℕ) (hlo : ∀ k, lo k ≤ (b4 k).hdrLen) (hei : ∀ k, eI k ≤ hi k) :
    ∀ (k : Fin blocks) (j : JBW8) (its : List (ItF Rm (KsT key kO) L)), onT j = false → j ≠ .bind →
      (gBJ U hbij hcard Rm h64 key kO domain hs hL off Wf hW hW64 b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2
        fK Ap Zh sH eI Alk T mlk sh dt Dof nG m h21 h22 aIn aOut bIn bOut gT k j).inW () its →
      lo k.1 ≤ its.length ∧ its.length < hi k.1 := by
  intro k j its hj hb hin
  have e : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen = (b4 k.1).hdrLen := rfl
  have hl := hlo k.1
  have he := hei k.1
  cases j with
  | first => exact absurd hj (by decide)
  | later => exact absurd hj (by decide)
  | bind => exact absurd rfl hb
  | m =>
    have h : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen + 8 ≤ its.length
        ∧ its.length < eI k.1 := hin
    omega
  | lk =>
    have h : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen
        + (jRootHdr (b4 k.1).jp.srcA (b4 k.1).jp.srcH).posA + 1 ≤ its.length ∧ its.length < eI k.1 := hin
    omega
  | sc =>
    have h : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen
        + (jRootHdr (b4 k.1).jp.srcA (b4 k.1).jp.srcH).posH + 1 ≤ its.length ∧ its.length < eI k.1 := hin
    omega
  | rel =>
    have h : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen
        + (jRootHdr (b4 k.1).jp.srcA (b4 k.1).jp.srcH).posH + 1 ≤ its.length ∧ its.length < eI k.1 := hin
    omega
  | io =>
    have h : (prB b4 tag ioIn ioOut checkOpening Rp hP hdrSq h1 h2 k.1).hdrLen
        + (jRootHdr (b4 k.1).jp.srcA (b4 k.1).jp.srcH).posH + 1 ≤ its.length ∧ its.length < eI k.1 := hin
    omega

end RgJ

/-! ## Non-vacuity -/

section NonVac

theorem fxUb_bind : ubJ (fun _ => 7) (.inr (⟨0, by decide⟩, .bind)) = some 7 := rfl

theorem fxUb_m : ubJ (fun _ => 7) (.inr (⟨0, by decide⟩, .m)) = none := rfl

/-- **Failure fixture**: spans with `hi 0 = 5 > lo 1 = 3` are not ordered. -/
theorem fxUb_fail : ¬ (∀ k₁ k₂ : ℕ, k₁ < k₂ → (fun k => if k = 0 then 5 else 9) k₁ ≤ (fun k => 3 * k) k₂) := by
  intro h
  have := h 0 1 (by decide)
  simp at this

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ubJ (fun _ => 7) (.inr (⟨0, by decide⟩, .bind)) = some 7
    ∧ ubJ (fun _ => 7) (.inr (⟨0, by decide⟩, .m)) = none
  honestAccepts _ := ¬ (∀ k₁ k₂ : ℕ, k₁ < k₂ → (fun k => if k = 0 then 5 else 9) k₁ ≤ (fun k => 3 * k) k₂)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fxUb_bind, fxUb_m⟩, fxUb_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ
