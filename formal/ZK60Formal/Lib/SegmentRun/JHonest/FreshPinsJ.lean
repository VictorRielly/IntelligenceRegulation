/-
J8 completeness, the squeeze-freshness premise, part 17 (item 2 of the session-44 brief): **the configuration pins of
the counter discipline, and their instance at S**.

`FreshBlkJ.disc_stateAtS_full` asks, besides the oracle and the coins, the domain pin and the separation of the run key
from the plane tag's, the stage tag's and the tower tags' keys and from `some K_open`. Here they are one structure,
**`JFreshPinsS cfg v k`**, with:

* **`jFreshPinsS_of`**: at every deployed configuration `cfg : JDeployedConfigS` and the run key `k := cfg.key`, every
  key field HOLDS from the pinned v2 keys (`cfg.hkeys`), through the gated statements `FarDepSJ.keySepS` (the stage tag,
  which is also the input plane's tag, against the run key) and `KeyTailS.twK_ne_key` (the tower tags and `K_open`
  against the run key); only the domain pin remains, a public configuration fact (ruling: the domain is not `35`
  bytes);
* **`disc_stateAtS_pins`**: the tag-free state at S's objects is disciplined from counter `0` under the pins.

The joint commitment's transcript does not appear in the state's model (the joint commitment asks only tree queries
under the tower tags' keys, `FreshStartJ.logBelow_jointCommitOC`), so `K_joint` is not in the list.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the domain pin holds at the empty domain (`startMsg []` has `12` bytes);
failure control: a `35`-byte domain makes the start message `47` bytes (the pin is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.FreshBlkJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.FreshPinsJ

open ZK60 ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.Circuit ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1 ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open JRunInterface (Cursor)
open ZK60.Lib.SegmentRun.JHonest.Bookends (Owner)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC)
open ZK60.Lib.SegmentRun.JHonest.FreshStartJ (tcS)
open ZK60.Lib.SegmentRun.JHonest.FreshBlkJ (disc_stateAtS_full)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (twK_ne_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (keySepS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTop (instS)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JHonest.TagFreeStateSJ (stateAtS)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

section Pins

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0}

/-- **The configuration pins of the counter discipline** under the key `k`: the domain pin, and `k` separated from the
input plane tag's, the stage tag's and the tower tags' keys and from `some K_open`, at every statement root. -/
structure JFreshPinsS (cfg : JDeployedConfigS Hdr PB Θ R) (v : ℕ) (k : Option Dig) : Prop where
  domain : (startMsg cfg.domain).length ≠ 47
  planeLeaf : (shdP_cin Hdr cfg.P₀.stageTag).tag.leaf ≠ k
  planeNode : (shdP_cin Hdr cfg.P₀.stageTag).tag.node ≠ k
  stageLeaf : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.leaf ≠ k
  stageNode : ∀ x : Dig, (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).stageTag.node ≠ k
  towerKeys : ∀ (x : Dig) k',
    RoleK (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).towerTags k' → k' ≠ k
  openKey : ∀ x : Dig, some (shieldConfigR lrV2 (instS cfg (⟨cfg.hdr, x, v⟩ : ClsStmt Hdr))).blockKey ≠ k

/-- **At every deployed configuration and the run key, the key pins HOLD** (from `cfg.hkeys`); only the domain pin is a
premise. -/
theorem jFreshPinsS_of (cfg : JDeployedConfigS Hdr PB Θ R) (v : ℕ) (hd : (startMsg cfg.domain).length ≠ 47) :
    JFreshPinsS cfg v cfg.key where
  domain := hd
  planeLeaf := (keySepS cfg).leaf_ne_key
  planeNode := (keySepS cfg).node_ne_key
  stageLeaf _ := (keySepS cfg).leaf_ne_key
  stageNode _ := (keySepS cfg).node_ne_key
  towerKeys _ k' h := twK_ne_key cfg k' (Or.inr h)
  openKey _ := twK_ne_key cfg _ (Or.inl rfl)

end Pins

/-! ## The state at S under the pins -/

section S

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R) (dBase : ShieldSample.Draws)
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **The tag-free state at S's objects is disciplined from counter `0` under the pins.** -/
theorem disc_stateAtS_pins (G : QB Lq → Dig) (k : Option Dig) (pins : JFreshPinsS cfg v k)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    Disc k G 0 0 (oC (tcS (σ := Owner Committed)))
      (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) :=
  disc_stateAtS_full Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G k pins.domain pins.planeLeaf pins.planeNode
    pins.stageLeaf pins.stageNode pins.towerKeys pins.openKey cs c

/-- **At the run key, only the domain pin remains.** -/
theorem disc_stateAtS_key (G : QB Lq → Dig) (hd : (startMsg cfg.domain).length ≠ 47)
    (cs : JFullSaltedCoins rJ tJ rB tB) (c : Cursor) :
    Disc cfg.key G 0 0 (oC (tcS (σ := Owner Committed)))
      (stateAtS Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv cs c) :=
  disc_stateAtS_pins Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cfg.key (jFreshPinsS_of cfg v hd) cs c

end S

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: a domain; premise: it is empty; conclusion: the domain pin holds at it; failure control: a
`35`-byte domain makes the start message `47` bytes. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises d := d = []
  honestAccepts d := (startMsg d).length ≠ 47 ∧ (startMsg (List.replicate 35 (0 : UInt8))).length = 47

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨([] : List UInt8), rfl, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.FreshPinsJ
