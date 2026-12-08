/-
Profile J v2 (D109), lane J7 instance, ruling J7-24 option (a), part 7: **J's whole-step parse `Z₁` of the run through
`M` followed by the bind, for the twin's `hZ` and parse premises** (`BatZB.BindHdZ`, `BatZF.FstBatZ`).

* **`zJ_ok`**: at J, `Z₁ := Zh ++ ownStps pr jo` (`Zh` the header's parse, at J `CBHdrJ.zhJ`, `CBHdrJ.zhJ_ok`,
  `zhJ_ops`) has `vSJ pr jo`'s operations, and `Z₁ ++ (ab ++ [.sq wT])` parses under the rule (any absorbs `ab`, the
  bind's `wT` draws at the counter after `vSJ`'s squeezes), from `CBHdrJ.whole_ok`. These are exactly the twin's `hZ`
  and `h1ok` (at `ab := bindAb o`).

Named premises (none carrying a conclusion): `whole_ok`'s (`GoodOJ`, the slots' squeeze count `hsh`, the own-range
rule `hWr`, the header parse `hZh`/`hokZ`), `hab` (absorbs only), and the rule at the bind's draw counter `hw`, `hw0`
(a rule reading: at J the bind's run `156`). No probability bound; the constant does not move.

Non-vacuity: `BatZB`'s, at block `1` (the header parse at block `1` parses, the unit-step form does not).

**Leaf-rule independent (ruling (a) on the first-rung S-instance finding).** Nothing here mentions a leaf rule, a
mask check, a first-rung verifier or a column extractor: the statements read only the run rule, the forest and
`vSJ`'s operations, so they apply unchanged at S's objects.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZB
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatZJ

open ZK60 ZK60.Exec ZK60.J.Blk
open ZK60.Lib.SegmentRun.JTower (AbOnly stpOK_ab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBR (ownStps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (whole_ok)

section Z

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) {L : ℕ} (Wf : UInt64 → ℕ) (o : UInt64)

/-- **J's parse through `M` and the bind** (module header): `Zh ++ ownStps` has `vSJ`'s operations, and followed by
the bind's absorbs and `wT` draws it parses under the rule. -/
theorem zJ_ok (jo : JOut) (hgood : GoodOJ pr L jo)
    (hsh : Link.fullSq J.P 0 jo.2.slots = Link.shapeSq J.P 0 J.P.geom.slots)
    (hWr : ∀ k, pr.hdrSq ≤ k → k < pr.cM + (2 * pr.S + 67) → Wf (UInt64.ofNat k + o) = pr.W (UInt64.ofNat k))
    (Zh : List Link.Stp) (hZh : Link.stpsOps Zh = jo.1.1) (hokZ : Link.StpOK (fun c => Wf (c + o)) 0 Zh)
    (ab : List Link.Stp) (hab : AbOnly ab) (wT : ℕ)
    (hw : Wf (UInt64.ofNat (Link.sqN (Link.stpsOps (vSJ pr jo))) + o) = wT) (hw0 : 0 < wT) :
    Link.StpOK (fun c => Wf (c + o)) 0 ((Zh ++ ownStps pr jo) ++ (ab ++ [.sq wT]))
      ∧ Link.stpsOps (Zh ++ ownStps pr jo) = Link.stpsOps (vSJ pr jo) := by
  obtain ⟨hok, hops⟩ := whole_ok pr Wf o jo hgood hsh hWr Zh hZh hokZ
  refine ⟨Link.StpOK.append _ 0 _ _ hok (stpOK_ab _ _ ab _ hab ⟨?_, hw0, trivial⟩), hops⟩
  show Wf (0 + UInt64.ofNat (Link.stpsSq (Zh ++ ownStps pr jo)) + o) = wT
  rw [← Link.sqN_stpsOps, hops, UInt64.zero_add]
  exact hw

end Z

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatZJ
