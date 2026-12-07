/-
The corrected temporary input of the J8 completeness assembly (`TowerOkJK`, taken as `hTowerOk`), replacing
`HonestTowerInput.TowerOkJ`.

`HonestTowerInput.TowerOkJ` is not provable as stated: `bindBlock` / `bindJoint` refuse an unkeyed outer transcript,
and its clauses quantify over every `afterMask` / `ending`. Here both clauses are narrowed to keyed transcripts at the
producer's reachable points, and they take as hypotheses the facts the tower provers need, none of which mentions a
proof object:

* (a) **true claims**, executable form (`TowerClaimsTrue`): for each claim, `initialWeights` of its terms (weight one) on the
  source shape returns `w` and `dot w data` is the claimed value. Joint: on the joint source shape and the committed
  source's data. Block: on `ProverBlockTower.unionShape` with data `A.data ++ H.data`, A's claims at row base `0`, H's
  (with the LogUp balance) at `G.a.rows`.
* (b) **claim well-formedness** (`SitesWellFormed`, `BlockClaimsWellFormed`): the `bindJoint` / `claimBatch` guards
  (site count, layout, kind ordinal, canonical values, every term inside the row width with a canonical point of its
  span's log), the block's nonempty claim lists and `auditOk`, and the block opener's value lists.
* (c) **tower coin shapes** (`TowerCoinsOk`): per switch the fresh words fill the next shape after the carried words,
  fresh pads and U have the next shape's lengths (W4: no U), BASE message and pads have W4's width and pads; all
  canonical.

The tower-completeness lane discharges `TowerOkJK` (perfect completeness at J: `allowZero = true` on both towers, so
no probability term). The J8 lane supplies (a)-(c) and keyedness at its reachable points.

The predicates (a)-(c) are generic in the hash, the tags and the geometry (they read no commitment or leaf hash), so
they carry over to a profile version that changes only the Merkle leaf.

Non-vacuity: at J's joint geometry and at the block's union geometry the coin-shape predicate has an instance
(`towerCoinsOk_joint_exists`, `towerCoinsOk_block_exists`); a one-claim toy is true (`towerClaimsTrue_toy`), and a wrong value
is not (`towerClaimsTrue_toy_wrong`, failure fixture).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InstalledCover28Base

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.ProtocolClassify
open JRunInterface
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv
open ZK60.B6b.TowerExec (Shp LaterGeo JointCfg FirstGeo TermJ SiteJ BlockSrc dot canon claimTerms)

open private commitA commitH from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## (a) True claims -/

/-- **True claims** on a source shape `g` and data `data`, terms at row base `base`: each claim's value is the linear
form of its terms (weight one) on the data, in the executable form the tower prover's batch uses. -/
def TowerClaimsTrue (g : Shp) (data : List Fp2) (base : ℕ) (cs : List (List TermJ × Fp2)) : Prop :=
  ∀ c ∈ cs, ∃ w, ProverTower.initialWeights g (claimTerms base Fp2.one c.1) = some w ∧ dot w data = c.2

/-! ## (b) Claim well-formedness -/

/-- One term lies inside the shape (row below `rows` after the base, span inside the width) and its point, if any,
has one canonical coordinate per span bit. -/
def TermOk (g : Shp) (base : ℕ) (m : TermJ) : Prop :=
  base + m.row < g.rows ∧ m.column + 2 ^ m.log ≤ g.width ∧
    ∀ pt, m.point = some pt → pt.length = m.log ∧ ∀ x ∈ pt, canon x = true

/-- Every claim has a canonical value and well-formed terms. -/
def ClaimsWellFormed (g : Shp) (base : ℕ) (cs : List (List TermJ × Fp2)) : Prop :=
  ∀ c ∈ cs, canon c.2 = true ∧ ∀ m ∈ c.1, TermOk g base m

/-- The joint sites pass `bindJoint`'s guards (count, layout, ordinal kind) and their claims are well formed. -/
def SitesWellFormed (C : JointCfg) (sites : List SiteJ) : Prop :=
  sites ≠ [] ∧ sites.length = C.evalSites ∧
    (∀ (o : ℕ) (h : o < sites.length), sites[o].layoutOk = true ∧ sites[o].kind = some o) ∧
    ClaimsWellFormed C.geo.src 0 (sites.map fun c => (c.terms, c.value))

/-- The block's source claims: nonempty A and H lists, the audit flag, the opener's value lists, well-formed claims on
the union shape (A at base `0`, H at `G.a.rows`). -/
def BlockClaimsWellFormed (G : FirstGeo) (src : BlockSrc) (va vh : List Fp2) : Prop :=
  src.a ≠ [] ∧ src.h ≠ [] ∧ src.auditOk = true ∧
    src.a.map Prod.snd = va ∧ src.h.map Prod.snd = vh ∧
    ClaimsWellFormed (ProverBlockTower.unionShape G) 0 src.a ∧
    ClaimsWellFormed (ProverBlockTower.unionShape G) G.a.rows src.h

/-! ## (c) Tower coin shapes -/

/-- Every word canonical. -/
def AllCanon (xs : List Fp2) : Prop := ∀ x ∈ xs, canon x = true

/-- The words one switch carries from shape `old`: folded data (one row), old pads, the old U and its pads. -/
def carryLen (old : Shp) : ℕ := old.width + old.pads + (old.maskWords + old.pads)

/-- One switch's fresh coins fill the next shape: data words after the carry, pads, U of length `uLen`. -/
def SwitchCoinsOk (old next : Shp) (uLen : ℕ) (c : ProverCommit.SwitchCoins) : Prop :=
  carryLen old + c.unusedWords.length = next.rows * next.width ∧ c.freshPads.length = next.rows * next.pads ∧
    c.freshU.length = uLen ∧ AllCanon c.unusedWords ∧ AllCanon c.freshPads ∧ AllCanon c.freshU

/-- BASE coins: W4's width and pads, canonical. -/
def BaseCoinsOk (w4 : Shp) (c : ProverTower.BaseCoins) : Prop :=
  c.message.length = w4.width ∧ c.pads.length = w4.pads ∧ AllCanon c.message ∧ AllCanon c.pads

/-- **Tower coin shapes** for a tower whose first fold is on `src` and whose later rungs are `G`. -/
def TowerCoinsOk (src : Shp) (G : LaterGeo) (c : ProverTower.TowerCoins) : Prop :=
  SwitchCoinsOk src G.w2 (G.w2.maskWords + G.w2.pads) c.firstSwitch ∧
    SwitchCoinsOk G.w2 G.w3 (G.w3.maskWords + G.w3.pads) c.secondSwitch ∧
    SwitchCoinsOk G.w3 G.w4 0 c.thirdSwitch ∧ BaseCoinsOk G.w4 c.base

/-! ## The installed sources and geometries at J -/

/-- The installed joint configuration at `P`. -/
def jointCfgJ (P : NativeWiring.ShieldInstance) : JointCfg := InstalledProducer.attachmentCfg P.jointKey 21

/-- The installed block first-rung geometry at `P`. -/
def blockGeoJ (P : NativeWiring.ShieldInstance) : FirstGeo := TowerBackend.blockFirstGeometry P.blockKey 21

/-- Block `k`'s committed A source (the installed `commitA`). -/
noncomputable def blockSourceA (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks) :
    Option ProverTower.Committed :=
  commitA (NativeWiring.shieldConfig P) (s.middle k)

/-- Block `k`'s committed H source at the draws `bga` (the installed `commitH`). -/
noncomputable def blockSourceH (P : NativeWiring.ShieldInstance) (s : NativeWiring.NativeSample) (k : Fin blocks)
    (bga : Fp2 × Fp2 × Fp2) : Option ProverTower.Committed :=
  commitH (NativeWiring.shieldConfig P) (s.middle k) bga

/-! ## The narrowed tower-success input -/

/-- **Block tower success at reachable states, keyed, on true well-formed claims and shaped coins.** At every
reachable block state, after the block's honest slot loop returns and `openingInput` reads its claims, for every keyed
`afterMask`: if both sources commit, the claims are true on their union and well formed, and the block's tower coins
are shaped, then the installed block tower opener returns bytes and `towerStep` accepts them. -/
def BlkTowerOkK (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (k : Fin blocks) (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs (.block k) →
    pairs.next = census.length → CensusInv census →
    let v := (cfgAlgs P).middle k
    let ro := (cfgAlgs P).blockRoots s k
    let skim := InstalledCover28.blockCore ro.a ro.a ro.m
    let trAbs := jStageAbsC P.H P.blockDigest k.val trIn
    let bga := (jBga P.H v skim trAbs).1
    let core := InstalledCover28.blockCore ro.a (ro.h bga) ro.m
    let cur0 : OwnedSchedule.SlotCursor :=
      { recs := [], acc := {}, emitted := [], tr := jHdr P.H v core trAbs, pairs := pairs, census := census }
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H v.P (fun _ => v.P.endpointLogN) (Blk.selected k.val) ((cfgAlgs P).blockSlot s k)
        s.prepared (.block k.val) bga.1 bga.2.1 bga.2.2 23 0 cur0 = .ok (slots, cur1) →
      let csA := cur1.acc.claims.a
      let csH := cur1.acc.claims.h ++ [v.P.logupSumClaim]
      ∀ src va vh, OwnedBlock.openingInput v.srcEval csA csH = .ok (src, va, vh) →
      ∀ (ca ch : ProverTower.Committed), blockSourceA P s k = some ca → blockSourceH P s k bga = some ch →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data) 0 src.a →
      TowerClaimsTrue (ProverBlockTower.unionShape (blockGeoJ P)) (ca.source.data ++ ch.source.data)
        (blockGeoJ P).a.rows src.h →
      BlockClaimsWellFormed (blockGeoJ P) src va vh →
      TowerCoinsOk (ProverBlockTower.unionShape (blockGeoJ P)) (ZK60.J.Blk.jCfgV2 P.blockKey 21).later
        (s.middle k).tower →
      ∀ afterMask, afterMask.key.isSome = true → ∃ tb et,
        ((cfgAlgs P).blockOpen s k).tower bga core.aRoot core.hRoot src va vh afterMask = .ok tb ∧
        towerStep P.H v core.aRoot core.hRoot csA csH tb afterMask = some et

/-- **OUT-C joint tower success at reachable states, keyed, on true well-formed sites and shaped coins.** At every
reachable OUT-C state, after the OUT-C slot loop returns, for the source `jointCommit` makes from the sealed filled
planes and every keyed `ending`: if the projected census is well formed and true on the committed source's data and
the joint tower coins are shaped, the installed joint tower prover succeeds. -/
def JointTowerOkK (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop :=
  ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census →
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      ∀ (src : ProverTower.Committed),
        TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
          some src →
      let sites := List.map WideExec.projectSite cur1.census
      SitesWellFormed (jointCfgJ P) sites →
      TowerClaimsTrue (jointCfgJ P).geo.src src.source.data 0 (sites.map fun c => (c.terms, c.value)) →
      TowerCoinsOk (jointCfgJ P).geo.src (jointCfgJ P).geo.later s.joint.switch →
      ∀ ending, ending.key.isSome = true → ∃ out,
        ProverTower.produceJointTower P.H P.towerTags (jointCfgJ P) src sites ending s.joint.switch = some out

/-- **`hTowerOk`**, corrected: the one temporary input of the J8 assembly. Discharged by the tower-completeness lane. -/
structure TowerOkJK (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  blk : BlkTowerOkK P t0 s
  joint : JointTowerOkK P t0 s

/-! ## Non-vacuity -/

theorem allCanon_replicate_zero (n : ℕ) : AllCanon (List.replicate n Fp2.zero) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  decide

/-- Shaped coins exist whenever the carry fits the next shapes. -/
theorem towerCoinsOk_of_fits (src : Shp) (G : LaterGeo)
    (h1 : carryLen src ≤ G.w2.rows * G.w2.width) (h2 : carryLen G.w2 ≤ G.w3.rows * G.w3.width)
    (h3 : carryLen G.w3 ≤ G.w4.rows * G.w4.width) :
    ∃ c, TowerCoinsOk src G c := by
  let z := fun n => List.replicate n Fp2.zero
  let sw := fun (old next : Shp) (u : ℕ) =>
    ({ unusedWords := z (next.rows * next.width - carryLen old), freshPads := z (next.rows * next.pads),
       freshU := z u, salts := fun _ => zeroDig } : ProverCommit.SwitchCoins)
  refine ⟨⟨sw src G.w2 (G.w2.maskWords + G.w2.pads), sw G.w2 G.w3 (G.w3.maskWords + G.w3.pads), sw G.w3 G.w4 0,
    ⟨z G.w4.width, z G.w4.pads, fun _ => zeroDig⟩⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by simp [sw, z], by simp [sw, z], allCanon_replicate_zero _, allCanon_replicate_zero _,
      allCanon_replicate_zero _⟩
    simp only [sw, z, List.length_replicate]; omega
  · refine ⟨?_, by simp [sw, z], by simp [sw, z], allCanon_replicate_zero _, allCanon_replicate_zero _,
      allCanon_replicate_zero _⟩
    simp only [sw, z, List.length_replicate]; omega
  · refine ⟨?_, by simp [sw, z], by simp [sw, z], allCanon_replicate_zero _, allCanon_replicate_zero _,
      allCanon_replicate_zero _⟩
    simp only [sw, z, List.length_replicate]; omega
  · exact ⟨by simp [z], by simp [z], allCanon_replicate_zero _, allCanon_replicate_zero _⟩

/-- **Instance at J (joint)**: shaped joint tower coins exist at the installed joint geometry. -/
theorem towerCoinsOk_joint_exists (key : Dig) :
    ∃ c, TowerCoinsOk (InstalledProducer.attachmentCfg key 21).geo.src
      (InstalledProducer.attachmentCfg key 21).geo.later c := by
  have hg : (InstalledProducer.attachmentCfg key 21).geo = (InstalledProducer.attachmentCfg zeroDig 21).geo := rfl
  rw [hg]
  exact towerCoinsOk_of_fits _ _ (by decide) (by decide) (by decide)

/-- **Instance at J (block)**: shaped block tower coins exist at the installed union geometry. -/
theorem towerCoinsOk_block_exists (key : Dig) :
    ∃ c, TowerCoinsOk (ProverBlockTower.unionShape (TowerBackend.blockFirstGeometry key 21))
      (ZK60.J.Blk.jCfgV2 key 21).later c := by
  have hg : TowerBackend.blockFirstGeometry key 21 = TowerBackend.blockFirstGeometry zeroDig 21 := rfl
  have hl : (ZK60.J.Blk.jCfgV2 key 21).later = (ZK60.J.Blk.jCfgV2 zeroDig 21).later := rfl
  rw [hg, hl]
  exact towerCoinsOk_of_fits _ _ (by decide) (by decide) (by decide)

/-- A one-row, two-column toy shape. -/
def toyShp : Shp := ⟨.a, 1, 2, 1, 1, 3⟩

/-- One claim: the first word, with value `v`. -/
def toyClaims (v : Fp2) : List (List TermJ × Fp2) := [([⟨0, 0, 0, Fp2.one, none⟩], v)]

/-- The toy data `[1, 0]`. -/
def toyData : List Fp2 := [Fp2.one, Fp2.zero]

theorem towerClaimsTrue_toy_weights :
    ProverTower.initialWeights toyShp (claimTerms 0 Fp2.one [⟨0, 0, 0, Fp2.one, none⟩]) = some [Fp2.one, Fp2.zero] := by
  decide +kernel

theorem towerClaimsTrue_toy_dot : dot [Fp2.one, Fp2.zero] toyData = Fp2.one := by decide +kernel

/-- **Non-vacuity of (a)**: the toy claim with the true value is true. -/
theorem towerClaimsTrue_toy : TowerClaimsTrue toyShp toyData 0 (toyClaims Fp2.one) := by
  intro c hc
  simp only [toyClaims, List.mem_singleton] at hc
  subst hc
  exact ⟨_, towerClaimsTrue_toy_weights, towerClaimsTrue_toy_dot⟩

/-- **Failure fixture of (a)**: the toy claim with value zero is not true. -/
theorem towerClaimsTrue_toy_wrong : ¬ TowerClaimsTrue toyShp toyData 0 (toyClaims Fp2.zero) := by
  intro h
  obtain ⟨w, hw, hd⟩ := h _ (List.mem_singleton_self _)
  rw [towerClaimsTrue_toy_weights] at hw
  cases hw
  rw [towerClaimsTrue_toy_dot] at hd
  exact absurd hd (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := (b = true → TowerClaimsTrue toyShp toyData 0 (toyClaims Fp2.one)) ∧
    ¬ TowerClaimsTrue toyShp toyData 0 (toyClaims Fp2.zero) ∧
    (∃ c, TowerCoinsOk (InstalledProducer.attachmentCfg zeroDig 21).geo.src
      (InstalledProducer.attachmentCfg zeroDig 21).geo.later c)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, fun _ => towerClaimsTrue_toy, towerClaimsTrue_toy_wrong, towerCoinsOk_joint_exists zeroDig⟩

end ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
