/-
D102 Step 7 — J9 Privacy Lane: Complete Profile J Level-1 & Two-Level View Hiding
plus First-Principles `ZkRng::fp` (`u128 % p`) Single-Word TV Proof and Explicit Transfer.

Composes EVERY Level-1 component of Profile J (`w16b6j-dev-v1`) into one concrete joint
view-hiding theorem with full native filler fidelity:
  1. 5 legacy endpoint PCS tables:
     - IN-C `TE` (`PcsStdData` → `pcsStd_law_eq`)
     - IN-C `(A, H)` (`PcsAHData` → `pcsAH_law_eq`)
     - OUT-C `(A, H)` (`PcsAHData` → `pcsAH_law_eq`)
  2. 1 joint boundary 4-rung tower (`ChainAt.cons rJ restJ` on `ZK60.J.tower`):
     - 54 executable J8 `SelectedTerminal`s (`TerminalBridge.execTerminals`)
     - Exact shared W2 extension-field switch fill (`z.1.2 : Fin rJ.fl → shdP_K`,
       where `rJ.fl = 15,823` by `TerminalBridge.next_matrix_fill`) on the SINGLE tower coin sample
     - Full 4-rung `ZK60.J.tower` view + 524,180 unused mask-row base-word filler (`pairFillerCount`)
  3. 26 compact `/2` block 4-rung towers (`ChainAt.cons (rB k) (restB k)` on `blockTowerV2`):
     - 155 compact A/H sites each
     - Exact shared block W2 extension-field switch fill (`z.1.2 : Fin (rB k).fl → shdP_K`,
       where `(rB k).fl = 32,203`) on the SINGLE tower coin sample
     - Full 4-rung `blockTowerV2` view + independent initial A/H source base-word fillers
       (`392,994` A + `720,808` H per block)

Then composes `jL1_law_eq` directly with Level-2 (`HonestShieldZKView.shdL2_cond_law_eq`
across all 28 segments' CFS masked sumchecks and `M` openings) via
`HonestShieldZKView.twoLevel_law_eq_of_cond` to obtain `jTwoLevel_law_eq` and `jTwoLevel_hHV`.

Native byte-sampler fidelity (incorporating Astra's `J9ModuloLawFinal` bijection proof and
`j9-endpoint-word-count.json` inventory):
  - Native `Coins::base` (54 J boundary pairs, 26 × 155 compact block pairs, and tower
    `Coins::extension()` pairs) rejection-samples `u64 < p`, which is exact uniform `GF`
    on an ideal independent word tape.
  - Native `ZkRng::fp` (used on retained IN-C/OUT-C A/H site/proximity/U rows, tagged A/H
    PCS pads, and tagged M commitments — `110,192 + 373,862 = 484,054` scoped words for
    retained 3B geometry, including drawn-then-overwritten M coefficients, excluding
    separately prepared TE, 26 blocks, J tower, 32-byte salts, retries, and real PRG)
    reduces a 128-bit draw modulo `p = 2^64 - 2^32 + 1`.
  - Section 3 proves from first principles (`zkRngFp_fiber_count`, `zkRngFp_exact_single_word_TV`)
    that on a uniform `u128` input, the exact total variation distance from uniform `GF` is
    `r * (p - r) / (p * 2^128)` (strictly positive and `< 2^-96`), and provides the explicit
    additive transfer theorem `j_zkL_with_samplerTransfer` keeping `nWords` and its scope visible.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.TerminalBridge
import ZK60Formal.Lib.SegmentRun.JPrivacy
import ZK60Formal.HonestShieldZKView
import ZK60Formal.RunShieldBlkInst
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.Level1View

open scoped BigOperators ENNReal
open ZK60.Circuit (GF)
open ZK60.Exec
open ZK60.B6b
open ZK60.J (blocks sites)
open ZK60.Lib
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.Privacy (PrivacyBudget CoinExpanderIndist protocolMapCoins)
open ZK60.Lib.SegmentRun.JPrivacy.TowerView
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge
open ZK60.Lib.SegmentRun.JPrivacy.Schedule
open ZK60.HonestShield
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hU)

/-! ## 1. Complete Profile J Level-1 specification, coins, view, and data -/

/-- Specification of the 5 legacy endpoint PCS tables in Profile J (`TE`, IN-C `(A, H)`, OUT-C `(A, H)`). -/
structure JEndpointPcsSpec where
  te : PcsTableSpec
  inAH : PcsAHSpec
  outAH : PcsAHSpec

/-- Opened column counts for the 5 legacy endpoint PCS tables. -/
structure JEndpointPcsOpenK where
  te : ℕ
  inA : ℕ
  inH : ℕ
  outA : ℕ
  outH : ℕ

/-- Ideal coins for the 5 legacy endpoint PCS tables. -/
abbrev JEndpointPcsCoins (E : JEndpointPcsSpec) : Type :=
  PcsStdCoins GF E.te × (PcsAHCoins GF E.inAH × PcsAHCoins GF E.outAH)

/-- Joint opening view for the 5 legacy endpoint PCS tables. -/
abbrev JEndpointPcsView (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK) : Type :=
  PcsStdView GF shdP_K E.te ks.te ×
    (PcsAHView GF shdP_K E.inAH ks.inA ks.inH × PcsAHView GF shdP_K E.outAH ks.outA ks.outH)

/-- Opening data and hiding hypotheses for the 5 legacy endpoint PCS tables. -/
structure JEndpointPcsData (Dt : Type) (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK) where
  te : PcsStdData GF shdP_K Dt E.te ks.te
  inAH : PcsAHData GF shdP_K Dt E.inAH ks.inA ks.inH
  outAH : PcsAHData GF shdP_K Dt E.outAH ks.outA ks.outH

noncomputable def JEndpointPcsData.view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (D : JEndpointPcsData Dt E ks) (d : Dt) (c : JEndpointPcsCoins E) :
    JEndpointPcsView E ks :=
  (D.te.view d c.1, (D.inAH.view d c.2.1, D.outAH.view d c.2.2))

private theorem prod_law_eq_opaque {A B V₁ V₂ : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f f' : A → V₁) (g g' : B → V₂)
    (hf : (PMF.uniformOfFintype A).map f = (PMF.uniformOfFintype A).map f')
    (hg : (PMF.uniformOfFintype B).map g = (PMF.uniformOfFintype B).map g') :
    (PMF.uniformOfFintype (A × B)).map (fun z => (f z.1, g z.2))
      = (PMF.uniformOfFintype (A × B)).map (fun z => (f' z.1, g' z.2)) :=
  Privacy.twoLevel_joint_law_eq f f' (fun _ => g) (fun _ => g') hf (fun _ => hg)

/-- Joint hiding across all 5 legacy endpoint PCS tables (`TE`, IN-C `A/H`, OUT-C `A/H`). -/
theorem jEndpointPcs_law_eq {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    (D : JEndpointPcsData Dt E ks) (d d' : Dt) :
    (PMF.uniformOfFintype (JEndpointPcsCoins E)).map (D.view d)
      = (PMF.uniformOfFintype (JEndpointPcsCoins E)).map (D.view d') := by
  have hte := pcsStd_law_eq shdP_finrank D.te d d'
  have hin := pcsAH_law_eq shdP_finrank D.inAH d d'
  have hout := pcsAH_law_eq shdP_finrank D.outAH d d'
  have hIO := prod_law_eq_opaque
    (A := PcsAHCoins GF E.inAH) (B := PcsAHCoins GF E.outAH)
    (D.inAH.view d) (D.inAH.view d') (D.outAH.view d) (D.outAH.view d') hin hout
  exact prod_law_eq_opaque
    (A := PcsStdCoins GF E.te) (B := PcsAHCoins GF E.inAH × PcsAHCoins GF E.outAH)
    (D.te.view d) (D.te.view d')
    (fun z => (D.inAH.view d z.1, D.outAH.view d z.2))
    (fun z => (D.inAH.view d' z.1, D.outAH.view d' z.2)) hte hIO

/-- Base-word unused-cell source fillers across all 26 compact `/2` blocks (`392,994` A + `720,808` H
base words per block). The J mask-row base-word filler (`524,180`) is paired with the J boundary
tower, while the W2 extension-field switch fillers (`15,823` J / `32,203` per block) are shared
directly from each tower's own `ChainAt.Coins` (`z.1.2`). -/
abbrev JBlockSourceFillerCoins : Type :=
  Fin blocks → (Fin jBlkAFiller → GF) × (Fin jBlkHFiller → GF)

/-- First-rung layout type for `ZK60.J.tower` (source → W2). -/
abbrev JJointFirstRung : Type :=
  RungAt shdP_K ZK60.J.sourceRung.foldShape
    (NextIdx ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape)

/-- Tail chain type for `ZK60.J.tower` (W2 → W3 → BASE). -/
abbrev JJointTailChain : Type :=
  ChainAt shdP_K ([ZK60.J.w2, ZK60.J.w3].map Rung.foldShape) ZK60.J.tower.base.baseShape

/-- First-rung layout type for `blockTowerV2` (first → W2). -/
abbrev JBlkFirstRung : Type :=
  RungAt shdP_K firstRungV2.foldShape
    (NextIdx ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape)

/-- Tail chain type for `blockTowerV2` (W2 → W3 → BASE). -/
abbrev JBlkTailChain : Type :=
  ChainAt shdP_K ([w2V2, w3V2].map Rung.foldShape) baseV2.baseShape

/-- Coins for all 27 compact towers (`1` joint boundary tower + `26` `/2` block towers) plus all
independent base-word source fillers (`524,180` J mask-row + `26 × (392,994 A + 720,808 H)`). -/
abbrev JTowersAndFillersCoins
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) : Type :=
  (((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins) × (Fin pairFillerCount → GF)) ×
    (((k : Fin blocks) → (Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins) ×
      JBlockSourceFillerCoins)

/-- View for all 27 compact towers exposing the ACTUAL shared W2 extension-field switch fillers
(`Fin rJ.fl → shdP_K` and `Fin (rB k).fl → shdP_K`) on the same tower coin sample alongside all
base-word source fillers. -/
abbrev JTowersAndFillersView
    (rJ : JJointFirstRung) (rB : Fin blocks → JBlkFirstRung) : Type :=
  (((Fin sites → shdP_K) ×
      ((Fin rJ.fl → shdP_K) ×
        ChainAt.ViewT shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape)) ×
    (Fin pairFillerCount → GF)) ×
    (((k : Fin blocks) → (Fin blkTowerSites → shdP_K) ×
      ((Fin (rB k).fl → shdP_K) ×
        ChainAt.ViewT shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape)) ×
      JBlockSourceFillerCoins)

/-- Complete Profile J Level-1 coins (`5` endpoint PCS tables + `27` compact 4-rung towers +
base-word source fillers; W2/W3/BASE switch fillers live natively inside the tower coins). -/
abbrev JL1Coins (E : JEndpointPcsSpec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) : Type :=
  JEndpointPcsCoins E × JTowersAndFillersCoins rJ restJ rB restB

/-- Complete Profile J Level-1 view. -/
abbrev JL1View (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK)
    (rJ : JJointFirstRung) (rB : Fin blocks → JBlkFirstRung) : Type :=
  JEndpointPcsView E ks × JTowersAndFillersView rJ rB

/-- Bundled Level-1 hiding data for Profile J at fixed public FS challenges:
5 endpoint PCS tables + 54 executable J8 `SelectedTerminal`s + `ZK60.J.tower` (with shared W2
switch fill) + 26 `/2` `blockTowerV2` towers (with shared W2 switch fills) + base-word source fillers. -/
structure JL1Data (Dt : Type) (E : JEndpointPcsSpec) (ks : JEndpointPcsOpenK)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) where
  endpoints : JEndpointPcsData Dt E ks
  cosetH : shdP_K
  hCosetH : cosetH ≠ 0
  -- Joint boundary tower (54 executable J8 SelectedTerminals + shared W2 fill + 4-rung ZK60.J.tower)
  hcosJ : (ChainAt.cons rJ restJ).Coset cosetH
  hhonJ : (ChainAt.cons rJ restJ).Honest
  tsJ : Dt → Fin sites → SelectedTerminal
  hevalJ : ∀ d i, (tsJ d i).eval.Canon
  hokJ : ∀ d i, ChallengesOk (tsJ d i)
  hpubJ : ∀ d d', SameChallenges (tsJ d) (tsJ d')
  buildJ : Dt → (Fin sites → GF × GF) →
    HeadData shdP_K (ZK60.J.tower.folded.map Rung.foldShape) ZK60.J.tower.base.baseShape
  batWJ : Fin sites → shdP_K
  hclaimJ : ∀ d m,
    (ChainAt.cons rJ restJ).claim (buildJ d m) = ∑ i : Fin sites, batWJ i * execTerminals shdP_U (tsJ d) m i
  -- 26 compact /2 block towers (155 sites each + shared W2 fill + 4-rung blockTowerV2)
  hcosB : ∀ k, (ChainAt.cons (rB k) (restB k)).Coset cosetH
  hhonB : ∀ k, (ChainAt.cons (rB k) (restB k)).Honest
  cdB : Fin blocks → Fin blkTowerSites → shdP_K
  cmB : Fin blocks → Fin blkTowerSites → shdP_K
  hcmB : ∀ k i, cmB k i ≠ 0
  evalB : Fin blocks → Dt → Fin blkTowerSites → shdP_K
  buildB : (k : Fin blocks) → Dt → (Fin blkTowerSites → GF × GF) →
    HeadData shdP_K (blockTowerV2.folded.map Rung.foldShape) blockTowerV2.base.baseShape
  batWB : Fin blocks → Fin blkTowerSites → shdP_K
  hclaimB : ∀ k d m,
    (ChainAt.cons (rB k) (restB k)).claim (buildB k d m) =
      ∑ i : Fin blkTowerSites, batWB k i * compactTerminals shdP_U (cdB k) (cmB k) (evalB k d) m i

noncomputable def JL1Data.view {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JL1Data Dt E ks rJ restJ rB restB) (d : Dt) (ω₁ : JL1Coins E rJ restJ rB restB) :
    JL1View E ks rJ rB :=
  (D.endpoints.view d ω₁.1,
    (((execTerminals shdP_U (D.tsJ d) ω₁.2.1.1.1,
        (ω₁.2.1.1.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d ω₁.2.1.1.1) ω₁.2.1.1.2)),
      ω₁.2.1.2),
     ((fun k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (ω₁.2.2.1 k).1,
        ((ω₁.2.2.1 k).2.1.2,
          (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (ω₁.2.2.1 k).1) (ω₁.2.2.1 k).2))),
      ω₁.2.2.2)))

private theorem pi_law_eq_opaque (n : ℕ) {B V : Fin n → Type}
    [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    {f f' : (k : Fin n) → B k → V k}
    (h : ∀ k, (PMF.uniformOfFintype (B k)).map (f k) = (PMF.uniformOfFintype (B k)).map (f' k)) :
    (PMF.uniformOfFintype ((k : Fin n) → B k)).map (fun c k => f k (c k))
      = (PMF.uniformOfFintype ((k : Fin n) → B k)).map (fun c k => f' k (c k)) :=
  Privacy.pi_joint_law_eq n f f' h

/-- **Complete Profile J Level-1 joint law independence (`jL1_law_eq`)**:
on ideal uniform `GF` coins, the joint distribution of ALL 60 Level-1 wire groups — including
the 5 legacy endpoint PCS tables, the 54 executable J8 boundary terminals, the 4-rung
`ZK60.J.tower` with its shared `15,823`-element W2 switch fill, the 26 compact `/2` 4-rung
`blockTowerV2` towers with their shared `32,203`-element W2 switch fills, and all base-word
source fillers (`524,180` J mask-row + `26 × (392,994 A + 720,808 H)`) — is identically
distributed across any two witnesses `d, d'`. -/
theorem jL1_law_eq {Dt : Type} {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (D : JL1Data Dt E ks rJ restJ rB restB) (d d' : Dt) :
    (PMF.uniformOfFintype (JL1Coins E rJ restJ rB restB)).map (D.view d)
      = (PMF.uniformOfFintype (JL1Coins E rJ restJ rB restB)).map (D.view d') := by
  have hEnd : (PMF.uniformOfFintype (JEndpointPcsCoins E)).map (D.endpoints.view d)
      = (PMF.uniformOfFintype (JEndpointPcsCoins E)).map (D.endpoints.view d') :=
    jEndpointPcs_law_eq D.endpoints d d'
  have hJoint := jExec54_and_boundaryTower_with_w2fill_joint_law_eq
    shdP_finrank shdP_U shdP_hU shdP_two_ne_zero D.cosetH D.hCosetH
    rJ restJ D.hcosJ D.hhonJ D.tsJ D.hevalJ D.hokJ D.hpubJ D.buildJ D.batWJ D.hclaimJ d d'
  have hBlks := pi_law_eq_opaque blocks
    (B := fun k => (Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins)
    (fun k => jBlockTowerV2_with_w2fill_joint_law_eq shdP_finrank shdP_hU shdP_two_ne_zero
      D.cosetH D.hCosetH (rB k) (restB k) (D.hcosB k) (D.hhonB k)
      (D.cdB k) (D.hcmB k) (D.evalB k) (D.buildB k) (D.batWB k) (D.hclaimB k) d d')
  have hBlksFill := prod_law_eq_opaque
    (A := (k : Fin blocks) → (Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins)
    (B := JBlockSourceFillerCoins)
    (fun c k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (c k).1,
      ((c k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (c k).1) (c k).2)))
    (fun c k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (c k).1,
      ((c k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d' (c k).1) (c k).2)))
    id id hBlks rfl
  have hTowers := prod_law_eq_opaque
    (A := ((Fin sites → GF × GF) × (ChainAt.cons rJ restJ).Coins) × (Fin pairFillerCount → GF))
    (B := ((k : Fin blocks) → (Fin blkTowerSites → GF × GF) × (ChainAt.cons (rB k) (restB k)).Coins) ×
      JBlockSourceFillerCoins)
    (fun z => ((execTerminals shdP_U (D.tsJ d) z.1.1,
      (z.1.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d z.1.1) z.1.2)), z.2))
    (fun z => ((execTerminals shdP_U (D.tsJ d') z.1.1,
      (z.1.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d' z.1.1) z.1.2)), z.2))
    (fun z => ((fun k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (z.1 k).1,
      ((z.1 k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (z.1 k).1) (z.1 k).2))), z.2))
    (fun z => ((fun k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (z.1 k).1,
      ((z.1 k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d' (z.1 k).1) (z.1 k).2))), z.2))
    hJoint hBlksFill
  exact prod_law_eq_opaque
    (A := JEndpointPcsCoins E)
    (B := JTowersAndFillersCoins rJ restJ rB restB)
    (D.endpoints.view d) (D.endpoints.view d')
    (fun z => (((execTerminals shdP_U (D.tsJ d) z.1.1.1,
      (z.1.1.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d z.1.1.1) z.1.1.2)), z.1.2),
      ((fun k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d) (z.2.1 k).1,
        ((z.2.1 k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d (z.2.1 k).1) (z.2.1 k).2))), z.2.2)))
    (fun z => (((execTerminals shdP_U (D.tsJ d') z.1.1.1,
      (z.1.1.2.1.2, (ChainAt.cons rJ restJ).view (D.buildJ d' z.1.1.1) z.1.1.2)), z.1.2),
      ((fun k => (compactTerminals shdP_U (D.cdB k) (D.cmB k) (D.evalB k d') (z.2.1 k).1,
        ((z.2.1 k).2.1.2, (ChainAt.cons (rB k) (restB k)).view (D.buildB k d' (z.2.1 k).1) (z.2.1 k).2))), z.2.2)))
    hEnd hTowers

/-! ## 2. Full two-level Profile J view hiding (`jL1_law_eq` + 28-segment `shdL2_cond_law_eq`) -/

/-- Complete two-level ideal coins for Profile J: Level-1 (all 60 groups + fillers) × Level-2
(all 28 segments' CFS sumcheck masks + `M` openings + leaf salts). -/
abbrev JTwoLevelCoins (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain) : Type :=
  JL1Coins E rJ restJ rB restB × ShdL2Coins GF shdP_K L2

/-- Complete two-level view for Profile J. -/
abbrev JTwoLevelView (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (rJ : JJointFirstRung) (rB : Fin blocks → JBlkFirstRung) : Type :=
  JL1View E ks rJ rB × ((s : Fin 28) → SegL2View GF shdP_K (L2 s) (qs s))

private theorem twoLevel_opaque {Dt Ω₁ Ω₂ V₁ V₂ : Type}
    [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (X₁ : Dt → Ω₁ → V₁) (X₂ : Dt → Ω₁ → Ω₂ → V₂) (d d' : Dt)
    (h1 : (PMF.uniformOfFintype Ω₁).map (X₁ d) = (PMF.uniformOfFintype Ω₁).map (X₁ d'))
    (h2 : ∀ (d₁ d₂ : Dt) (ω₁ ω₁' : Ω₁), X₁ d₁ ω₁ = X₁ d₂ ω₁' →
      (PMF.uniformOfFintype Ω₂).map (X₂ d₁ ω₁) = (PMF.uniformOfFintype Ω₂).map (X₂ d₂ ω₁')) :
    (PMF.uniformOfFintype (Ω₁ × Ω₂)).map (fun z => (X₁ d z.1, X₂ d z.1 z.2))
      = (PMF.uniformOfFintype (Ω₁ × Ω₂)).map (fun z => (X₁ d' z.1, X₂ d' z.1 z.2)) :=
  twoLevel_law_eq_of_cond X₁ X₂ d d' h1 h2

/-- **Full Profile J 28-segment two-level honest-view law equality (`jTwoLevel_law_eq`)**:
combines `jL1_law_eq` (5 endpoint PCS tables + 54 executable J8 terminals + `ZK60.J.tower` with
shared W2 fill + 26 `/2` `blockTowerV2` towers with shared W2 fills + base-word source fillers)
with `HonestShieldZKView.shdL2_cond_law_eq` (all 28 segments' CFS masked sumchecks and `M` openings). -/
theorem jTwoLevel_law_eq {Dt : Type} {E : JEndpointPcsSpec} {L2 : ShdL2Spec}
    {ks : JEndpointPcsOpenK} {qs : Fin 28 → ℕ}
    {rJ : JJointFirstRung} {restJ : JJointTailChain}
    {rB : Fin blocks → JBlkFirstRung} {restB : Fin blocks → JBlkTailChain}
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JL1Data Dt E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K Dt
      (JL1Coins E rJ restJ rB restB) (JL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (d d' : Dt) :
    (PMF.uniformOfFintype (JTwoLevelCoins E L2 rJ restJ rB restB)).map
        (fun z => (D1.view d z.1, fun s => (D2 s).view d z.1 (z.2 s)))
      = (PMF.uniformOfFintype (JTwoLevelCoins E L2 rJ restJ rB restB)).map
        (fun z => (D1.view d' z.1, fun s => (D2 s).view d' z.1 (z.2 s))) :=
  twoLevel_opaque
    (Ω₁ := JL1Coins E rJ restJ rB restB)
    (Ω₂ := ShdL2Coins GF shdP_K L2)
    D1.view (fun d ω₁ ω₂ s => (D2 s).view d ω₁ (ω₂ s)) d d'
    (jL1_law_eq D1 d d')
    (fun d₁ d₂ ω₁ ω₁' hX => shdL2_cond_law_eq shdP_two_ne_zero shdP_U_not_mem_range shdP_hU hc D2 d₁ d₂ ω₁ ω₁' hX)

/-- **Two-level `hHV` composition for Profile J** on ideal uniform coins: lifts `jTwoLevel_law_eq`
through any uniform coin projection `π` and deterministic transcript rebuilder `build` to the exact
`hHV` equality consumed by `JPrivacy.j_hHV_of_witness` / `ZKHonest.hHV_rel_of_view`. -/
theorem jTwoLevel_hHV {X Coins Out : Type} [Fintype Coins] [Nonempty Coins]
    (E : JEndpointPcsSpec) (L2 : ShdL2Spec)
    (rJ : JJointFirstRung) (restJ : JJointTailChain)
    (rB : Fin blocks → JBlkFirstRung) (restB : Fin blocks → JBlkTailChain)
    (π : Coins → JTwoLevelCoins E L2 rJ restJ rB restB)
    (hπ : (PMF.uniformOfFintype Coins).map π = PMF.uniformOfFintype (JTwoLevelCoins E L2 rJ restJ rB restB))
    (ks : JEndpointPcsOpenK) (qs : Fin 28 → ℕ)
    (hc : ShdHostCoeffs shdP_K)
    (D1 : JL1Data X E ks rJ restJ rB restB)
    (D2 : (s : Fin 28) → ShdSegL2Data GF shdP_K X
      (JL1Coins E rJ restJ rB restB) (JL1View E ks rJ rB)
      D1.view (shdSegKind s) (shdSegHosts hc s) shdP_U (7 : GF) (L2 s) (qs s))
    (build : JTwoLevelView E L2 ks qs rJ rB → Out)
    (outOf : X → Coins → Out)
    (hdecomp : ∀ x c, outOf x c = build (D1.view x (π c).1, fun s => (D2 s).view x (π c).1 ((π c).2 s)))
    (x x' : X) :
    (PMF.uniformOfFintype Coins).map (outOf x) = (PMF.uniformOfFintype Coins).map (outOf x') := by
  have hrew : ∀ y : X, (PMF.uniformOfFintype Coins).map (outOf y)
      = ((PMF.uniformOfFintype (JTwoLevelCoins E L2 rJ restJ rB restB)).map
          (fun z => (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s)))).map build := by
    intro y
    have hfun : outOf y = build ∘ (fun z : JTwoLevelCoins E L2 rJ restJ rB restB =>
        (D1.view y z.1, fun s => (D2 s).view y z.1 (z.2 s))) ∘ π := by
      funext c; exact hdecomp y c
    rw [hfun, ← PMF.map_comp, ← PMF.map_comp, hπ]
  rw [hrew x, hrew x', jTwoLevel_law_eq hc D1 D2 x x']

/-! ## 3. First-principles `ZkRng::fp` (`u128 % p`) single-word TV proof & explicit transfer -/

/-- Exact constants for `u128 % p` on Goldilocks (`N = 2^128`, `p = gP = 2^64 - 2^32 + 1`). -/
abbrev zkRngN : ℕ := 340282366920938463463374607431768211456
abbrev goldilocksP : ℕ := 18446744069414584321
abbrev zkRngQ : ℕ := 18446744078004518911
abbrev zkRngFpRem : ℕ := 18446744065119617025

theorem zkRng_constants_eq :
    zkRngN = 2 ^ 128 ∧ goldilocksP = ZK60.Circuit.gP ∧
    zkRngQ = zkRngN / goldilocksP ∧ zkRngFpRem = zkRngN % goldilocksP ∧
    zkRngFpRem = goldilocksP - 2 ^ 32 := by decide

/-- Exact multiplicity of residue `a : Fin goldilocksP` under `x ↦ x % p` on `Fin (2^128)`. -/
def zkRngFpCount (a : Fin goldilocksP) : ℕ :=
  if a.val < zkRngFpRem then zkRngQ + 1 else zkRngQ

private theorem zkRngFp_fits (a : Fin goldilocksP) (i : ℕ) :
    a.val + goldilocksP * i < zkRngN ↔ i < zkRngFpCount a := by
  have ha := a.isLt
  unfold zkRngFpCount
  split <;> dsimp [goldilocksP, zkRngQ, zkRngFpRem, zkRngN] at * <;> omega

/-- Fiber of all 128-bit words reducing modulo `p` to residue `a`. -/
abbrev ZkRngFpFiber (a : Fin goldilocksP) : Type :=
  { x : Fin zkRngN // x.val % goldilocksP = a.val }

/-- Explicit bijection between `ZkRngFpFiber a` and `Fin (zkRngFpCount a)` (incorporating
Astra's `J9ModuloLawFinal.fiberEquiv`). -/
def zkRngFpFiberEquiv (a : Fin goldilocksP) : ZkRngFpFiber a ≃ Fin (zkRngFpCount a) where
  toFun x := ⟨x.val.val / goldilocksP, (zkRngFp_fits a _).1 (by
    have he := Nat.mod_add_div x.val.val goldilocksP
    rw [x.property] at he
    rw [he]
    exact x.val.isLt)⟩
  invFun i := ⟨⟨a.val + goldilocksP * i.val, (zkRngFp_fits a _).2 i.isLt⟩, by
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have he := Nat.mod_add_div x.val.val goldilocksP
    rw [x.property] at he
    exact he
  right_inv i := by
    apply Fin.ext
    change (a.val + goldilocksP * i.val) / goldilocksP = _
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < goldilocksP), Nat.div_eq_of_lt a.isLt, Nat.zero_add]

theorem zkRngFp_fiber_count (a : Fin goldilocksP) :
    Nat.card (ZkRngFpFiber a) = zkRngFpCount a := by
  simpa using Nat.card_congr (zkRngFpFiberEquiv a)

/-- Exact pushforward probability mass at residue `a` under a uniform `u128` input. -/
noncomputable def zkRngFpMass (a : Fin goldilocksP) : ℚ :=
  (Nat.card (ZkRngFpFiber a) : ℚ) / zkRngN

private def splitResidues : Fin zkRngFpRem ⊕ Fin (goldilocksP - zkRngFpRem) ≃ Fin goldilocksP :=
  finSumFinEquiv

private theorem zkRngFp_low_dev (a : Fin zkRngFpRem) :
    |zkRngFpMass (splitResidues (.inl a)) - 1 / (goldilocksP : ℚ)| =
      ((zkRngQ + 1 : ℕ) : ℚ) / zkRngN - 1 / goldilocksP := by
  have ha : (splitResidues (.inl a)).val < zkRngFpRem := a.isLt
  rw [zkRngFpMass, zkRngFp_fiber_count, zkRngFpCount, ite_eq_left ha]
  exact abs_of_nonneg (by norm_num [zkRngQ, goldilocksP, zkRngN])

private theorem zkRngFp_high_dev (a : Fin (goldilocksP - zkRngFpRem)) :
    |zkRngFpMass (splitResidues (.inr a)) - 1 / (goldilocksP : ℚ)| =
      1 / goldilocksP - (zkRngQ : ℚ) / zkRngN := by
  have ha : ¬ (splitResidues (.inr a)).val < zkRngFpRem :=
    Nat.not_lt.mpr (Nat.le_add_right zkRngFpRem a.val)
  rw [zkRngFpMass, zkRngFp_fiber_count, zkRngFpCount, ite_eq_right ha,
      abs_of_nonpos (by norm_num [zkRngQ, goldilocksP, zkRngN])]
  ring

/-- Closed-form single-word total variation distance `r * (p - r) / (p * 2^128)`. -/
def zkRngFpWordTV : ℚ :=
  ((zkRngFpRem * (goldilocksP - zkRngFpRem) : ℕ) : ℚ) /
    ((goldilocksP * zkRngN : ℕ) : ℚ)

/-- **First-principles exact single-word TV theorem**: half the L1 distance between the
pushforward of uniform `u128` modulo `p` and uniform `Fin p` equals `zkRngFpWordTV`. -/
theorem zkRngFp_exact_single_word_TV :
    (∑ a : Fin goldilocksP, |zkRngFpMass a - 1 / (goldilocksP : ℚ)|) / 2 = zkRngFpWordTV := by
  rw [← splitResidues.sum_comp (fun a => |zkRngFpMass a - 1 / (goldilocksP : ℚ)|),
      Fintype.sum_sum_type]
  simp only [zkRngFp_low_dev, zkRngFp_high_dev, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  unfold zkRngFpWordTV
  norm_num [zkRngFpRem, goldilocksP, zkRngQ, zkRngN]

/-- `ZkRng::fp` has strictly positive per-word TV distance from uniform `GF` (`< 2^-96`). -/
theorem zkRngFpWordTV_bounds :
    (0 : ℚ) < zkRngFpWordTV ∧ zkRngFpWordTV < (1 : ℚ) / (2 ^ 96 : ℚ) := by
  unfold zkRngFpWordTV
  constructor <;> norm_num [zkRngFpRem, goldilocksP, zkRngN]

/-- Scoped retained-3B endpoint reduced-word counts (`ZkRng::fp` / `fill_fp`, from Astra's
`j9-endpoint-word-count.json`, `23:28:27Z`): IN-C = `110,192`, OUT-C = `373,862`, total = `484,054`
across A/H site/proximity/U rows, tagged A/H PCS pads, and tagged M commitments (including
drawn-then-overwritten M coefficients; excluding separately prepared TE, 26 blocks, J tower,
32-byte salts, retries, and real PRG generator). -/
def jEndpointInCReducedWords : ℕ := 110192
def jEndpointOutCReducedWords : ℕ := 373862
def jEndpointReducedWords : ℕ := jEndpointInCReducedWords + jEndpointOutCReducedWords

theorem jEndpointReducedWords_eq : jEndpointReducedWords = 484054 := by decide

/-- Per-request `PrivacyBudget` term accounting for `nWords` independent `ZkRng::fp` (`u128 % p`)
reduced words across `R` proving requests (keeping `nWords` and its exact coverage explicit). -/
noncomputable def zkRngFpBudget (nWords : ℕ) : PrivacyBudget :=
  [{ label := "j.endpoint.zkrng_fp_mod_bias"
     bound := fun i =>
       ((i.R * nWords * zkRngFpRem * (goldilocksP - zkRngFpRem) : ℕ) : ℝ≥0∞) /
         ((goldilocksP * zkRngN : ℕ) : ℝ≥0∞) }]

/-- **Additive transfer for a native byte sampler** (`ZkRng::fp` on retained IN-C/OUT-C rows/pads/M
or a seeded coin expander): delegates directly to `Privacy.zeroKnowledgeL_coinExpander_transfer`,
keeping the explicit sampler budget `Bsamp` and indistinguishability hypothesis `hSamp` visible
rather than hiding them inside an unproved uniform-coin assumption. -/
theorem j_zkL_with_samplerTransfer {Q D IdealCoins NativeCoins L : Type}
    [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    [Fintype IdealCoins] [Nonempty IdealCoins] [Inhabited IdealCoins]
    [Fintype NativeCoins] [Nonempty NativeCoins] [Inhabited NativeCoins]
    {M : IntModel} (P : Protocol Q D IdealCoins M)
    (Λ : M.Input → L) (expand : NativeCoins → IdealCoins)
    (Bideal Bsamp : PrivacyBudget)
    (hSamp : CoinExpanderIndist P expand (fun q R' => Budget.total Bsamp ⟨q, R'⟩))
    (hIdeal : ZeroKnowledgeL M P Λ (fun q R' => Budget.total Bideal ⟨q, R'⟩)) :
    ZeroKnowledgeL M (protocolMapCoins P expand) Λ
        (fun q R' => Budget.total (Bideal ++ Bsamp) ⟨q, R'⟩) ∧
    SemanticHidingL M (protocolMapCoins P expand) Λ
        (fun q => Budget.total (Bideal ++ Bsamp) ⟨q, 1⟩) :=
  Privacy.zeroKnowledgeL_coinExpander_transfer (M := M) (P := P) Λ expand Bideal Bsamp hSamp hIdeal

/-! ## 4. Non-vacuity witness -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ :=
    jEndpointReducedWords = 484054 ∧
    switchFillTriple ZK60.J.sourceRung ZK60.J.w2 ZK60.J.w3 ZK60.J.tower.base = (15823, 771, 773) ∧
    switchFillTriple firstRungV2 w2V2 w3V2 baseV2 = (32203, 735, 771)
  honestAccepts _ :=
    (∑ a : Fin goldilocksP, |zkRngFpMass a - 1 / (goldilocksP : ℚ)|) / 2 = zkRngFpWordTV ∧
    (0 : ℚ) < zkRngFpWordTV ∧
    zkRngFpWordTV < (1 : ℚ) / (2 ^ 96 : ℚ)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨jEndpointReducedWords_eq, installed_switch_fill_counts.1, installed_switch_fill_counts.2⟩,
    ⟨zkRngFp_exact_single_word_TV, zkRngFpWordTV_bounds.1, zkRngFpWordTV_bounds.2⟩⟩

end ZK60.Lib.SegmentRun.JPrivacy.Level1View
