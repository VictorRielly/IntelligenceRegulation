/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L13 (record item 3, the later
rungs' schedule): **the six sub-protocols `[W2h, W2b, W3h, W3b, BL, BP]` as ONE hand-off window, with its five
hand-offs discharged by the rungs' own hand-off lemmas.**

`LaterWin.handL` makes a list of sub-protocols one `WinCs` window (each released when the next enters its window
doomed); its cover `handL_end` needs `HandOK` (each receiver's start claim makes its sender alive, the last member
alive at the end). Here the later rungs' schedule `sixCs` is built from two later rungs `L` (W2 → W3) and `L'`
(W3 → BASE, statement `L.nextX`) and BASE's two windows (`BL := headSub cB 1` at the targets absorb, `BP := tailSubE
.. cB 1 aP ..` at the pads absorb, `cB` BASE's `lbaseCSub` at `L'.baseH`/`L'.baseDat`), and the five hand-offs are
`First3.tail_hand` (W2h ← W2b), `LRungP.rung_hand` (W2b ← W3h), `tail_hand` (W3h ← W3b), `LRungP.base_hand`
(W3b ← BL), `LaterBase.tailE_hand` (BL ← BP):

* `sixCs`, `six_and` (windows nondecreasing), **`six_handOK`** (`HandOK` from the five hand-offs, the windows'
  whole-step entries before the chain's end and BP alive at the end), **`six_end`** (W2h entering its window DOOMED,
  BP alive at the end: an ESCAPE of the later rungs' window at the end);
* **`six_rbr`** (every member round-by-round sound: `head_rbr`, `bat_rbr`, `headSub_rbr`/`tailSubE_rbr` of
  `lbaseCSub_rbr`), for `LaterWin.lrW_round`.
Premises: the hand-off lemmas' own (`hxOf`, `hgY`, `hW` for each hand-off: the weights identities `LaterJ.ljRung_hW`
/ `ljRung_hWB` discharge at J's instance), one width rule on the chain (`hWW`), the window order, the entries.
No probability bound here (the round bound is `LaterWin.lrW_round`, whose fixture is `LaterWin.nonVacuity`).

Witness (`nonVacuity`): the window order `ANd` holds for two zero-round sub-protocols at windows `1, 2`
(`Hand3`'s `nvCs`) and fails at `2, 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWin
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRung
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBase

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterSix

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open Code Prob
open scoped ENNReal

section Six

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {μ ν M Sx : Type} [Fintype μ] (L : LRungP F μ ν M Sx)
variable {μ' ν' M' : Type} [Fintype μ'] (L' : LRungP F μ' ν' M' (Option (Sx × List (List UInt8 × List Dig))))

/-- **The later rungs' schedule**: W2's head and BAT tail, W3's head and BAT tail (W3's statement, weights and data
from W2's reading), BASE's `λ` window `headSub cB 1` and positions window `tailSubE .. cB 1 aP ..`. -/
noncomputable def sixCs (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
    (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (gY' : M' → ν' → F)
    (Wt' : Sx × List (List UInt8 × List Dig) → (Fin L'.k → Bool) → μ' → F)
    (Vn : M → (Fin L'.k → Bool) → Fin (2 ^ L'.h) → F) (un : M → Fin (2 ^ L'.h) → F) (cB : CSub Dig) (aP : ℕ)
    (hmP : ℕ → Bool) (labP : ℕ → List UInt8) (ext : List (TItem × Dig) → List UInt8 → List UInt8) :
    List (CSub Dig) :=
  [L.head gY Wt dat, L.bat gY Wt dat, L'.head gY' (LRungP.nextWt Wt') (L.nextDat gY Wt dat Vn un),
    L'.bat gY' (LRungP.nextWt Wt') (L.nextDat gY Wt dat Vn un), headSub cB 1, tailSubE L.W cB 1 aP hmP labP ext]

variable (gY : M → ν → F) (Wt : Sx → (Fin L.k → Bool) → μ → F)
  (dat : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)) (gY' : M' → ν' → F)
  (Wt' : Sx × List (List UInt8 × List Dig) → (Fin L'.k → Bool) → μ' → F)
  (Vn : M → (Fin L'.k → Bool) → Fin (2 ^ L'.h) → F) (un : M → Fin (2 ^ L'.h) → F) (cB : CSub Dig) (aP : ℕ)
  (hmP : ℕ → Bool) (labP : ℕ → List UInt8) (ext : List (TItem × Dig) → List UInt8 → List UInt8)

/-- **The six windows are in order**: `L.a ≤ L.a₃ ≤ L'.a ≤ L'.a₃ ≤ cB.a ≤ aP`. -/
theorem six_and (h0 : L.a ≤ L.a₃) (h1 : L.a₃ ≤ L'.a) (h2 : L'.a ≤ L'.a₃) (h3 : L'.a₃ ≤ cB.a) (h4 : cB.a ≤ aP) :
    ANd (sixCs L L' gY Wt dat gY' Wt' Vn un cB aP hmP labP ext) :=
  ⟨h0, h1, h2, h3, h4, trivial⟩

/-- **The five hand-offs hold at the chain `τ`** (so every member is alive or released there), given BASE's data
equation (`hcB`), the hand-off lemmas' premises, the window order, every receiver entered at a whole step before
`τ`'s end, and BP alive at `τ`. -/
theorem six_handOK {μB Z MB : Type} (hWW : L'.W = L.W) (fl : ((Fin L'.k → Bool) → μ' → F) → ν → F)
    (hxOf : L'.xOf = L.nextX) (hgY : ∀ m, gY m = fl (decodeRows L'.enc L'.e (Vn m)))
    (hW : ∀ x r (X : (Fin L'.k → Bool) → μ' → F), (∑ b, ∑ c, Wt' (x, r) b c * X b c)
      = (L.lG Wt x).nextVal ((L.rd gY).eps (L.ldr r)) ((L.rd gY).rho (L.ldr r)) (fl X) ((L.rd gY).pos (L.ldr r))
        ((L.rd gY).beta (L.ldr r)))
    (pB : ℕ) (eFB : ZMod pB × ZMod pB ≃ F) (hB tB m2B : ℕ) (hnQB : tB ≤ m2B * 4) (gMt : MB → F)
    (gRB : MB → μB → F) (encB : (μB → F) →ₗ[F] (Fin (2 ^ hB) → F)) (eB : ℕ)
    (claimB : (Option (Sx × List (List UInt8 × List Dig))) × List (List UInt8 × List Dig) → (μB → F) →ₗ[F] F)
    (Dn : M' → Fin (2 ^ hB) → F) (Mn : Z → Fin (2 ^ hB) → F) (A eA aB : ℕ) (hasMsgB : ℕ → Bool)
    (labB : ℕ → List UInt8)
    (xOfB : List (TItem × Dig) → Option (Option (Sx × List (List UInt8 × List Dig)) × List (List UInt8 × List Dig)) × Z)
    (zOf : List (TItem × Dig) → Z) (decB : List UInt8 → MB) (relB : List (TItem × Dig) → Prop) (flB : (μB → F) → ν' → F)
    (hxOfB : ∀ hdr, xOfB hdr = (L'.nextX hdr, zOf hdr))
    (hgYB : ∀ m, gY' m = flB (decodeRows encB eB (fun _ : Unit => Dn m) ()))
    (hWB : ∀ x r (v : μB → F), claimB (x, r) v
      = (L'.lG (LRungP.nextWt Wt') x).nextVal ((L'.rd gY').eps (L'.ldr r)) ((L'.rd gY').rho (L'.ldr r)) (flB v)
        ((L'.rd gY').pos (L'.ldr r)) ((L'.rd gY').beta (L'.ldr r)))
    (hcB : cB = lbaseCSub pB eFB hB tB m2B hnQB gMt gRB (LRungP.baseH encB eB claimB)
      (L'.baseDat gY' (LRungP.nextWt Wt') (L.nextDat gY Wt dat Vn un) Dn Mn) A eA aB hasMsgB labB xOfB decB relB)
    (h0 : L.a ≤ L.a₃) (h1 : L.a₃ ≤ L'.a) (h2 : L'.a ≤ L'.a₃) (h3 : L'.a₃ ≤ aB) (h4 : aB ≤ aP)
    (τ : List (TItem × Dig))
    (e1 : L.a₃ < τ.length) (t1 : tRem L.W (τ.take L.a₃) = some 0)
    (e2 : L'.a < τ.length) (t2 : tRem L.W (τ.take L'.a) = some 0)
    (e3 : L'.a₃ < τ.length) (t3 : tRem L.W (τ.take L'.a₃) = some 0)
    (e4 : aB < τ.length) (t4 : tRem L.W (τ.take aB) = some 0)
    (e5 : aP < τ.length) (t5 : tRem L.W (τ.take aP) = some 0)
    (hBP : rdAlive L.W (tailSubE L.W cB 1 aP hmP labP ext) τ) :
    HandOK L.W τ (sixCs L L' gY Wt dat gY' Wt' Vn un cB aP hmP labP ext) := by
  have hcBa : cB.a = aB := by rw [hcB]; rfl
  refine ⟨fun hst => ?_, e1, t1, fun hst => ?_, e2, t2, fun hst => ?_, e3, t3, fun hst => ?_,
    (show cB.a < τ.length by rw [hcBa]; exact e4), (show tRem L.W (τ.take cB.a) = some 0 by rw [hcBa]; exact t4),
    fun hst => ?_, e5, t5, hBP⟩
  · -- W2h ← W2b
    exact tail_hand L.W (L.lsub gY Wt dat) (L.k + 2) L.a₃ (fun _ => true) (fun _ => L.labB) h0 τ e1.le hst
  · -- W2b ← W3h
    exact L.rung_hand L' gY Wt dat gY' Wt' Vn un fl hxOf hgY hW h0 h1 τ e2.le hst
  · -- W3h ← W3b
    have h := tail_hand L'.W (L'.lsub gY' (LRungP.nextWt Wt') (L.nextDat gY Wt dat Vn un)) (L'.k + 2) L'.a₃
      (fun _ => true) (fun _ => L'.labB) h2 τ e3.le hst
    rw [hWW] at h
    exact h
  · -- W3b ← BL
    rw [hcB] at hst
    have h := L'.base_hand gY' (LRungP.nextWt Wt') (L.nextDat gY Wt dat Vn un) pB eFB hB tB m2B hnQB gMt gRB encB eB
      claimB Dn Mn A eA aB hasMsgB labB xOfB zOf decB relB flB hxOfB hgYB hWB h2 h3 τ e4.le hst
    rw [hWW] at h
    exact h
  · -- BL ← BP
    exact tailE_hand L.W cB 1 aP hmP labP ext (by rw [hcBa]; exact h4) τ e5.le hst

/-- **The later rungs' window escapes at the end**: W2's head entering its window DOOMED (at a whole step within the
chain), with the five hand-offs holding (`six_handOK`), is an ESCAPE of the later rungs' window at the chain's end
(`LaterWin.handL_end`). -/
theorem six_end (τ : List (TItem × Dig)) (hok : HandOK L.W τ (sixCs L L' gY Wt dat gY' Wt' Vn un cB aP hmP labP ext))
    (h0 : L.a ≤ L.a₃) (ha : L.a ≤ τ.length) (t0 : tRem L.W (τ.take L.a) = some 0)
    (hdoom : ¬ (L.head gY Wt dat).St (τ.take L.a) []) :
    everSt L.W (handL L.W (sixCs L L' gY Wt dat gY' Wt' Vn un cB aP hmP labP ext)) τ :=
  handL_end L.W (L.head gY Wt dat) _ τ hok ha t0 hdoom (fun c' hc' => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
    subst hc'
    exact h0)

/-- **Every member of the later rungs' schedule is round-by-round sound** (`LaterWin.lrW_round`'s `hR`): the two
rungs' heads and BAT tails (`head_rbr`, `bat_rbr`: their codes' injectivity, distance and BCIKS20 bound) and BASE's
two windows from BASE's own soundness (`hRB`, e.g. `LaterBase.lbaseCSub_rbr`). -/
theorem six_rbr [NeZero L.p] [NeZero L'.p] (hh : L.h ≤ 64) {d : ℕ} (henc : Function.Injective L.enc)
    (hd : MinDist (LinearMap.range L.enc) d) (h2 : 2 * L.e < d) (hmca : MCA (LinearMap.range L.enc) L.e L.B)
    (hh' : L'.h ≤ 64) {d' : ℕ} (henc' : Function.Injective L'.enc) (hd' : MinDist (LinearMap.range L'.enc) d')
    (h2' : 2 * L'.e < d') (hmca' : MCA (LinearMap.range L'.enc) L'.e L'.B)
    (hRB : RbrWide cB.R.n cB.R.w cB.St cB.ε) (h1n : 1 ≤ cB.R.n) :
    ∀ c ∈ sixCs L L' gY Wt dat gY' Wt' Vn un cB aP hmP labP ext, RbrWide c.R.n c.R.w c.St c.ε := by
  intro c hc
  simp only [sixCs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact L.head_rbr hh henc hd h2 hmca gY Wt dat
  · exact L.bat_rbr hh henc hd h2 hmca gY Wt dat
  · exact L'.head_rbr hh' henc' hd' h2' hmca' gY' _ _
  · exact L'.bat_rbr hh' henc' hd' h2' hmca' gY' _ _
  · exact headSub_rbr cB hRB 1 h1n
  · exact tailSubE_rbr L.W cB hRB 1 aP hmP labP ext

end Six

end ZK60.Lib.SegmentRun.JTowerSound.LaterSix

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterSix

open ZK60.Lib.SegmentRun.JTower ZK60.Lib.SegmentRun.JTowerSound.LaterWin ZK60.Lib.SegmentRun.JTowerSound.Hand3

/-- The component's non-vacuity (gate convention): the window order `ANd` holds for two zero-round sub-protocols at
windows `1, 2` and fails at windows `2, 1` (the order premise of `six_and` and `handL_frame` is not vacuous). No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ANd [nvCs 1 True, nvCs 2 True]
  honestAccepts _ := ¬ ANd [nvCs 2 True, nvCs 1 True]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨show 1 ≤ 2 by decide, trivial⟩, fun h => absurd (show 2 ≤ 1 from h.1) (by decide)⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterSix
