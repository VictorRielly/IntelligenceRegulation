/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), tenth piece: **the block run's
reading starts the forest bind window's reading** (`FirstCtSt.bindSt_false`'s `hp`; the forest twin of
`StmtJ.rdJ_cChain_take`).

On the forest (`ForestJ.forestJ`) a root whose start query is the block transcript's `(key, startMsg domain)` reads
its heads through the key-restricted nest link, which IS the nest encoding's link on the underlying nest item
(`nestEncB`'s `link`, the same query). So the forest chain of forest heads `hF` is the nest chain of `hF.map
Subtype.val`, item by item (`ForestJ.chainFrom_map` with `f := Subtype.val`, `WinSt.flatMap_stepsF_val`):

* **`cChain_forest`**: the forest reading through `toTFK` IS `cChain (nestEncB ..) (toTK ..) (stepsK ..)` of the
  underlying nest heads;
* **`rdJ_forest_take`**: when the underlying nest heads are the block run's heads (`nHeads key 0 (vSJ pr o ++ Y)`)
  followed by any heads `r`, and `a₁` covers J's operations through `M`, the block run's reading `rdJ` is a prefix of
  the forest reading's first `a₁` entries: `bindSt_false`'s `hp`.

Named premises (none carrying a conclusion): `hc` (the root's start query is the block transcript's), `hF` (the
forest heads' nest items are the block run's heads followed by `r`), `hok`, `hfit` (`StmtJ.rdJ_cChain_take`'s widths
and fits), `ha` (`a₁` covers J's operations through `M`). No probability bound.

Witness (`nonVacuity`): at `ForestJ`'s fixture encoding (one root, `L = 64`, `Ks := (· = none)`), the empty heads'
forest reading is empty, and so is the nest reading of their (empty) nest items (`fxHp_nil`); failure fixture
`fxHp_ne`: a nonempty reading is not a prefix of the empty one, so the head premise is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtSt

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk
open ZK60.B6b.TowerExec (nestEncB NIt NItB)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ chainFrom_map)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)

section Forest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (key : Option Dig) (domain : List UInt8)
  (hL : (startMsg domain).length ≤ L) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **The forest reading IS the nest reading of the underlying nest heads**, at a root whose start query is the block
transcript's. -/
theorem cChain_forest (hs : decodeLink (startMsg domain) = none) (c : ι) (hc : st c = (key, ⟨startMsg domain, hL⟩))
    (G : QB L → Dig) (hF : List (ItF R Ks L)) :
    (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))
      = cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G (hF.map Subtype.val) := by
  have hm := chainFrom_map ((forestJ R Ks L st hinj hst).toEnc c) (nestEncB R key domain hs L hL) Subtype.val
    (by show (key, (⟨startMsg domain, hL⟩ : {m : List UInt8 // m.length ≤ L})) = st c; exact hc.symm) G
    (hF.flatMap (stepsF R Ks L off W hW hW64).items) (fun _ _ _ => rfl) []
  rw [List.map_nil, flatMap_stepsF_val] at hm
  unfold cChain
  rw [hm, List.map_map]
  rfl

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **`FirstCtSt.bindSt_false`'s `hp` on the forest**: the block run's reading is a prefix of the forest reading's
first `a₁` entries when the forest heads' nest items are the block run's heads followed by any heads. -/
theorem rdJ_forest_take (hs : decodeLink (startMsg domain) = none) (c : ι)
    (hc : st c = (key, ⟨startMsg domain, hL⟩)) (G : QB L → Dig) (o : JOut)
    (Y : List Link.Stp) (r : List (NItB R L)) (hF : List (ItF R Ks L))
    (hFv : hF.map Subtype.val = nHeads R L key 0 (vSJ pr o ++ Y) ++ r)
    (hok : Link.StpOK (fun c => W (c + off key)) 0 (vSJ pr o ++ Y))
    (hfit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o ++ Y)), NIt.Fits R L (.std key it)) (a₁ : ℕ)
    (ha : (Link.stpsOps (vSJ pr o)).length ≤ a₁) :
    rdJ pr key domain off G o <+: ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
      (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map (toTE (toTFK R Ks L off))).take a₁ := by
  rw [cChain_forest R Ks L off st hinj hst key domain hL W hW hW64 hs c hc G hF, hFv]
  exact rdJ_cChain_take R L off key domain hs hL pr G W hW hW64 o Y r hok hfit a₁ ha

end Forest

/-! ## Fixtures -/

section NonVac

/-- **Witness**: the empty heads' forest reading is the nest reading of their nest items (both empty), at
`ForestJ`'s fixture encoding. -/
theorem fxHp_nil (G : QB 64 → Dig) :
    ((ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ.fxForest.toEnc ()).chainFrom G []
      (([] : List (ItF (fun _ => false) (· = none) 64)).flatMap
        (stepsF (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) (fun _ => Nat.one_pos)
          (fun _ => Nat.one_le_two_pow)).items)).map (toTE (toTFK (fun _ => false) (· = none) 64 (fun _ => 0)))
      = [] := rfl

/-- **Failure fixture**: a nonempty reading is not a prefix of the empty reading. -/
theorem fxHp_ne (e : TItem × Dig) : ¬ ([e] <+: ([] : List (TItem × Dig))) := by
  rintro ⟨t, ht⟩
  simp at ht

/-- The component's non-vacuity (gate convention, module header): `fxHp_nil`; failure fixture `fxHp_ne`. No
probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := TItem × Dig
  premises e := ¬ ([e] <+: ([] : List (TItem × Dig)))
  honestAccepts _ := ∀ G : QB 64 → Dig,
    ((ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ.fxForest.toEnc ()).chainFrom G []
      (([] : List (ItF (fun _ => false) (· = none) 64)).flatMap
        (stepsF (fun _ => false) (· = none) 64 (fun _ => 0) (fun _ => 1) (fun _ => Nat.one_pos)
          (fun _ => Nat.one_le_two_pow)).items)).map (toTE (toTFK (fun _ => false) (· = none) 64 (fun _ => 0)))
      = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(.squeeze 0, zeroDig), fxHp_ne _, fxHp_nil⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp
