/-
The tower coin shapes of `HonestTowerFacts.TowerFactsJ` (fields `jointCoins`, `blkCoins`, item 2 (c) of the J8 lane
record), derived from the sampler: the deployed installer (`jInstallFullSaltedDraws` → `jInstallFullL1Draws`) fills every
tower's coins with `idealTowerCoins` from one ideal coin sample, and those have the installed shapes.

* `towerCoinsOk_ideal`: `idealTowerCoins orig fill1 t z` satisfies `TowerCoinsOk src G` whenever the chain's fold
  shapes and fill counts match `src` and `G` (lengths by `List.length_ofFn`; every word is `ofK` of a field element,
  canonical).
* `dSample_jointTowerCoins`, `dSample_blkTowerCoins`: at the deployed sample, at every oracle and coin, the joint tower
  coins and every block's tower coins are shaped (fill counts `15823` / `32203` of the first rungs, `771` / `773` and
  `735` / `771` of the tails; closed evaluation of the installed shapes).

Non-vacuity: `HonestTowerInputK.towerCoinsOk_joint_exists` is now witnessed by the sampler's own coins; failure fixture:
a first switch with one unused word too many is refused.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerFacts
import ZK60Formal.Lib.SegmentRun.JHonest.HonestSampleData
import ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SampledCoinsJ

open ZK60 ZK60.B6b ZK60.Circuit ZK60.Exec ZK60.J ZK60.ProtocolClassify
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit
open ZK60.Lib.SegmentRun.JPrivacy
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge
open ZK60.Lib.SegmentRun.JPrivacy.WireVerifyHEndpointBridge (JDeployedConfig)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28FreshSeal
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.B6b.TowerExec (Shp LaterGeo canon)
open private idealExtWords_canon' idealExtWords_len' flat_pads_len flat_pads_canon from
  ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open private fill_joint fill_block from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge

/-! ## 1. Shapes of the ideal tower coins -/

theorem allCanon_ext {n : ℕ} (f : Fin n → shdP_K) : AllCanon (idealExtWords f) :=
  fun x hx => List.all_eq_true.mp (idealExtWords_canon' f) x hx

theorem allCanon_flat {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    AllCanon (List.ofFn (fun i => idealExtWords (p i))).flatten :=
  fun x hx => List.all_eq_true.mp (flat_pads_canon p) x hx

theorem allCanon_append {a b : List Fp2} (ha : AllCanon a) (hb : AllCanon b) : AllCanon (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

/-- An ideal switch's coins (`idealSwitchCoins`) have the next shape's lengths. -/
theorem switchCoinsOk_ideal {r Q k fl : ℕ} (old next : Shp) (fill : Fin fl → shdP_K)
    (z : ZK60.B6b.LaterCoins shdP_K r Q k) (salts : ℕ → Dig)
    (h : carryLen old + fl = next.rows * next.width) (hp : r * Q = next.rows * next.pads)
    (hu : 2 * k + 1 + Q = next.maskWords + next.pads) :
    SwitchCoinsOk old next (next.maskWords + next.pads) (idealSwitchCoins fill z salts) := by
  refine ⟨?_, ?_, ?_, allCanon_ext _, allCanon_flat _, allCanon_append (allCanon_ext _) (allCanon_ext _)⟩
  · change carryLen old + (idealExtWords fill).length = _
    rw [idealExtWords_len']
    exact h
  · change (List.ofFn (fun i => idealExtWords (z.1 i))).flatten.length = _
    rw [flat_pads_len]
    exact hp
  · change (idealExtWords z.2.1 ++ idealExtWords z.2.2).length = _
    rw [List.length_append, idealExtWords_len', idealExtWords_len']
    exact hu

/-- **The ideal tower coins have the installed shapes** when the chain's fold shapes and fill counts match. -/
theorem towerCoinsOk_ideal {w2 w3 : FoldShape} {base : BaseShape} {fl1 : ℕ} (src : Shp) (G : LaterGeo)
    (orig : ProverTower.TowerCoins) (fill1 : Fin fl1 → shdP_K) (t : ChainAt shdP_K [w2, w3] base) (z : t.Coins)
    (h1 : carryLen src + fl1 = G.w2.rows * G.w2.width) (h1p : w2.r * w2.Q = G.w2.rows * G.w2.pads)
    (h1u : 2 * w2.k + 1 + w2.Q = G.w2.maskWords + G.w2.pads)
    (h2 : carryLen G.w2 + tailW2Fl t = G.w3.rows * G.w3.width) (h2p : w3.r * w3.Q = G.w3.rows * G.w3.pads)
    (h2u : 2 * w3.k + 1 + w3.Q = G.w3.maskWords + G.w3.pads)
    (h3 : carryLen G.w3 + tailW3Fl t = G.w4.rows * G.w4.width) (h3p : base.Q = G.w4.rows * G.w4.pads)
    (h4 : base.n = G.w4.width) (h4p : base.Q = G.w4.pads) :
    TowerCoinsOk src G (idealTowerCoins orig fill1 t z) := by
  refine ⟨switchCoinsOk_ideal src G.w2 fill1 (headLaterCoins t z) _ h1 h1p h1u,
    switchCoinsOk_ideal G.w2 G.w3 (tailW2Fill t z) (tailW3Coins t z) _ h2 h2p h2u, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, allCanon_ext _, allCanon_ext _, fun x hx => absurd hx List.not_mem_nil⟩
    · change carryLen G.w3 + (idealExtWords (tailW3Fill t z)).length = _
      rw [idealExtWords_len']
      exact h3
    · change (idealExtWords (tailBaseCoins t z).2.2).length = _
      rw [idealExtWords_len']
      exact h3p
  · refine ⟨?_, ?_, allCanon_ext _, allCanon_ext _⟩
    · change (idealExtWords (tailBaseCoins t z).1).length = _
      rw [idealExtWords_len']
      exact h4
    · change (idealExtWords (tailBaseCoins t z).2.1).length = _
      rw [idealExtWords_len']
      exact h4p

/-! ## 2. At the deployed sample -/

section Deployed

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hWeights : ∀ b ∈ R.blks, b.pub.Valid)
  (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfig Hdr PB Θ R)
  (dBase : ShieldSample.Draws) {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (tok : shieldS0.Tok → ℕ) (v : ℕ) (hv : classifySpecP R tok = some v)

/-- **Joint tower coins of the deployed sample are shaped** (sampler fact, every oracle and coin). -/
theorem dSample_jointTowerCoins (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) :
    TowerCoinsOk (jointCfgJ (dInst Lq hL20 cfg tok v G cs)).geo.src
      (jointCfgJ (dInst Lq hL20 cfg tok v G cs)).geo.later
      (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).joint.switch := by
  have hsw : (dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).joint.switch =
      idealTowerCoins _ (cs.1.1.2.1.2.2.1.2) tJ cs.1.1.2.1.2.2.2 := rfl
  have hg : (jointCfgJ (dInst Lq hL20 cfg tok v G cs)).geo = OutWire.shield3bOutJointGeo := rfl
  rw [hsw, hg]
  refine towerCoinsOk_ideal _ _ _ _ _ _ ?_ (by decide) (by decide) ?_ (by decide) (by decide) ?_ (by decide)
    (by decide) (by decide)
  · rw [fill_joint]; decide
  · rw [joint_w2_fl_eq]; decide
  · rw [joint_w3_fl_eq]; decide

/-- **Every block's tower coins of the deployed sample are shaped.** -/
theorem dSample_blkTowerCoins (G : QB Lq → Dig) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ (dInst Lq hL20 cfg tok v G cs)))
      (ZK60.J.Blk.jCfgV2 (dInst Lq hL20 cfg tok v G cs).blockKey 21).later
      ((dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).tower := by
  have hsw : ((dSample Lq hL20 R hR hWeights hIn hOut cfg dBase tok v hv G cs).middle k).tower =
      idealTowerCoins _ ((cs.1.1.2.2 k).2.2.1.2) (tB k) (cs.1.1.2.2 k).2.2.2 := rfl
  have hg : blockGeoJ (dInst Lq hL20 cfg tok v G cs) = TowerBackend.blockFirstGeometry zeroDig 21 := rfl
  have hl : (ZK60.J.Blk.jCfgV2 (dInst Lq hL20 cfg tok v G cs).blockKey 21).later =
      (ZK60.J.Blk.jCfgV2 zeroDig 21).later := rfl
  rw [hsw, hg, hl]
  refine towerCoinsOk_ideal _ _ _ _ _ _ ?_ (by decide) (by decide) ?_ (by decide) (by decide) ?_ (by decide)
    (by decide) (by decide)
  · rw [fill_block]; decide
  · rw [block_w2_fl_eq]; decide
  · rw [block_w3_fl_eq]; decide

end Deployed

/-! ## Non-vacuity -/

/-- Failure fixture: one unused word too many breaks the first switch's capacity equation at the installed joint
shapes. -/
theorem switchCoins_overfull :
    carryLen OutWire.shield3bOutJointGeo.src + (15823 + 1) ≠
      OutWire.shield3bOutJointGeo.later.w2.rows * OutWire.shield3bOutJointGeo.later.w2.width := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 15823
  honestAccepts n := carryLen OutWire.shield3bOutJointGeo.src + n =
      OutWire.shield3bOutJointGeo.later.w2.rows * OutWire.shield3bOutJointGeo.later.w2.width ∧
    carryLen OutWire.shield3bOutJointGeo.src + (n + 1) ≠
      OutWire.shield3bOutJointGeo.later.w2.rows * OutWire.shield3bOutJointGeo.later.w2.width

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(15823 : ℕ), rfl, by decide, switchCoins_overfull⟩

end ZK60.Lib.SegmentRun.JHonest.SampledCoinsJ
