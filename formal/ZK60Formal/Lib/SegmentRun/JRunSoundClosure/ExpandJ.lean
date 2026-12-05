/-
D102 step 7, lane J7 closure, session 15, item 2: **the installed first-rung expansion as a `FirstExpandOC`**, from J8's
oracle-computation decoder (`JHonest/RetainedFrontierOC.lean`, `decodeOC`, merged to the main line at `7a504493c`), and
J's installed first rung `BridgeH.First.jcFirstOC` at it.

* **`jcExpandJ tags G`**: `expandH H := BlockFirstWire.decode H tags G` (the installed decoder itself), `oc :=
  decodeOC tags G`, `q := decodeBudget G`; `run_eq` is `decodeOC_run`, `bd` is `decodeOC_bounded` (no field assumed).
* **`jcFirstOCJ`**: `jcFirstOC … (jcExpandJ tags G)`, the endpoint's `F : FirstOC` with `E` DISCHARGED;
  `jcFirstOCJ_fH` (its rung at oracle `H` is `firstBlock H … (BlockFirstWire.decode H tags G)`, the installed rung),
  `jcFirstOCJ_qd` (its decode budget is `decodeBudget G`).

Nothing added: no premise. The endpoint `RunBrM4H.jrun_knowledge_4bNHM` is specialized at `F := jcFirstOCJ …` in the
assembled statement (`AsmJ.lean`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the one-check geometry `jcGeo1` (`decodeBudget = 4`) the adapter's
decoder is bounded by `4` queries at every input; failure fixture `jcExpandJ_fix`: on the empty wire the adapter's
decoder answers `none` with no query at every oracle (it is not a constant accept).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ

open ZK60.Sound
open ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (decodeOC decodeBudget decodeOC_run decodeOC_bounded
  decodeOC_rejects_empty)

/-- **The installed first-rung expansion as an oracle computation** (every field from J8's `decodeOC`). -/
def jcExpandJ {L : ℕ} (tags : Role → MTag) (G : FirstGeo) : FirstExpandOC L where
  expandH H := ZK60.Lib.SegmentRun.JHonest.BlockFirstWire.decode H tags G
  oc := decodeOC (L := L) tags G
  q := decodeBudget G
  run_eq Gr a h b := decodeOC_run Gr tags G a h b
  bd a h b := decodeOC_bounded tags G a h b

/-- **J's installed first rung as a `FirstOC`**, its expansion the installed decoder. -/
def jcFirstOCJ {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) :
    FirstOC L BlockSrc FirstRungP :=
  jcFirstOC tags G kOpen nttLog allowZero (jcExpandJ (L := L) tags G)

/-- Its rung at oracle `H` is the installed rung over `BlockFirstWire.decode`. -/
theorem jcFirstOCJ_fH {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (H : HIn → Dig) (src : BlockSrc) :
    (jcFirstOCJ (L := L) tags G kOpen nttLog allowZero).fH H src
      = firstBlock H tags G kOpen nttLog allowZero src
        (ZK60.Lib.SegmentRun.JHonest.BlockFirstWire.decode H tags G) :=
  rfl

/-- Its decode budget is J8's `decodeBudget`. -/
theorem jcFirstOCJ_qd {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool) :
    (jcFirstOCJ (L := L) tags G kOpen nttLog allowZero).qd = decodeBudget G :=
  rfl

/-! ## Non-vacuity -/

/-- A one-check geometry (`decodeBudget = 4`). -/
def jcGeo1 : FirstGeo := ⟨⟨.a, 1, 2, 1, 1, 0⟩, ⟨.h, 1, 2, 1, 1, 0⟩, ⟨.w2, 1, 2, 1, 1, 0⟩⟩

/-- **Failure fixture**: on the empty wire the adapter's decoder answers `none`, with no query, at every oracle. -/
theorem jcExpandJ_fix {L : ℕ} (tags : Role → MTag) (G : FirstGeo) (a h : Dig) :
    ((jcExpandJ (L := L) tags G).oc a h []).Bounded 0
      ∧ ∀ Gr : QB L → Dig, ((jcExpandJ (L := L) tags G).oc a h []).run Gr = none :=
  decodeOC_rejects_empty tags G a h

/-- The component's non-vacuity (gate convention): at `jcGeo1` the adapter's budget is `4` and its decoder is bounded
by it at every input; the empty wire is rejected. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstGeo
  premises G := G = jcGeo1
  honestAccepts G := (jcExpandJ (L := 128) (fun _ => MTag.legacy) G).q = 4
    ∧ (∀ a h b, ((jcExpandJ (L := 128) (fun _ => MTag.legacy) G).oc a h b).Bounded
      (jcExpandJ (L := 128) (fun _ => MTag.legacy) G).q)
    ∧ ∀ a h (Gr : QB 128 → Dig), ((jcExpandJ (L := 128) (fun _ => MTag.legacy) G).oc a h []).run Gr = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨jcGeo1, rfl, by decide, fun a h b => (jcExpandJ (L := 128) (fun _ => MTag.legacy) jcGeo1).bd a h b,
    fun a h Gr => (jcExpandJ_fix (L := 128) (fun _ => MTag.legacy) jcGeo1 a h).2 Gr⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ExpandJ
