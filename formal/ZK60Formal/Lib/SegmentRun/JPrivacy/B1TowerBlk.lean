/-
Route (b1), D110: fixed-schedule `PProg` model (`blockTowerFixedProg`), exact `_run` agreement with
`produceBlockTowerR lrV2`, and explicit-schedule `SliceSpecJ` proof for all 26 `/2` block towers.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerSuffix

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk

open Finset
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ZKHonest ZK60.HonestShield
open ZK60.B6b.TowerExec
open ZK60.J (blocks sites)
open ZK60.J.Blk (shpAV2 shpHV2 laterV2 jCfgV2)
open ZK60.ProtocolClassify (ClsHdrW abLabShape)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum makeRounds proveMaskedFold)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins initialWeights encodeSuffix)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 laterColsR replayR verifyBaseR laterChainR
  towerVerifyR oldColsR firstBlockReplayR firstBlockR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (commitRowsWithR commitRowsR commitSourceR
  proveLaterR proveBaseLineR proveSuffixR produceBlockTowerR firstEncodeR firstDecodeR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols (opening_colOk)
open ZK60.Lib.SegmentRun.JPrivacy.B1Enc (firstDecodeOC_enc)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirstW (firstEncodeOC_run firstDecodeOC_run)
open ZK60.Lib.SegmentRun.JPrivacy.B1BlockTail (laterOk_of_replayR baseOk_of_verifyBaseR)
open ZK60.Lib.SegmentRun.JHonest.TowerWire (TailOk)
open ZK60.Lib.SegmentRun.JHonest.TowerBlockTower (decodeTower_encode)

/-! ## 3. Block Tower (`blockTowerFixedProg`) & Joint Tower (`jointTowerFixedProg`) -/

section BlockAndJointTower

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The 4 absorbs of `bindBlock` on the outer `.stage` transcript. -/
def bindBlockOuterOps (aRoot hRoot : Dig) (va vh : List Fp2) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-source-bat-a-root", aRoot.toList),
   (ascii "b6b-source-bat-h-root", hRoot.toList),
   (ascii "b6b-source-bat-a-values", va.flatMap Fp2.toBytes),
   (ascii "b6b-source-bat-h-values", vh.flatMap Fp2.toBytes)]

theorem bindBlockOuterOps_lab64 (aRoot hRoot : Dig) (va vh : List Fp2) :
    ∀ p ∈ bindBlockOuterOps aRoot hRoot va vh, p.1.length ≤ 64 := by
  intro p hp
  simp only [bindBlockOuterOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem bindBlockOuterOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (aRoot hRoot : Dig) (va vh : List Fp2)
    (hva : va.length ≤ 256) (hvh : vh.length ≤ 256) :
    ∀ p ∈ bindBlockOuterOps aRoot hRoot va vh, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [bindBlockOuterOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have : (ascii "b6b-source-bat-a-root").length = 21 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-source-bat-h-root").length = 21 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-source-bat-a-values").length = 23 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; omega
  · have : (ascii "b6b-source-bat-h-values").length = 23 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; omega

theorem bindBlockOuterOps_foldl_eq (H : HIn → Dig) (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) :
    (bindBlockOuterOps aRoot hRoot va vh).foldl (fun t x => t.absorb H x.1 x.2) outer =
      (((outer.absorb H (ascii "b6b-source-bat-a-root") aRoot.toList).absorb H
        (ascii "b6b-source-bat-h-root") hRoot.toList).absorbFp2 H
        (ascii "b6b-source-bat-a-values") va).absorbFp2 H
        (ascii "b6b-source-bat-h-values") vh := rfl

/-- The 2 `.pt` absorbs of `bindBlock` on `.blkOpen` (after `q2, q3` `.dep`s). -/
def bindBlockAnchorOps (state : Dig) (counter : UInt64) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-outer-state", state.toList),
   (ascii "b6b-outer-counter", le64 counter)]

theorem bindBlockAnchorOps_lab64 (state : Dig) (counter : UInt64) :
    ∀ p ∈ bindBlockAnchorOps state counter, p.1.length ≤ 64 := by
  intro p hp
  simp only [bindBlockAnchorOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> (dsimp only; decide +kernel)

private theorem leBytes_lenB (k n : ℕ) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

private theorem le64_lenB (u : UInt64) : (le64 u).length = 8 := by
  simp [le64, leBytes_lenB]

theorem bindBlockAnchorOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (state : Dig) (counter : UInt64) :
    ∀ p ∈ bindBlockAnchorOps state counter, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [bindBlockAnchorOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have : (ascii "b6b-outer-state").length = 15 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-outer-counter").length = 17 := by decide +kernel
    have : (le64 counter).length = 8 := le64_lenB counter
    dsimp only; omega

theorem bindBlockAnchorOps_foldl_eq (H : HIn → Dig) (kOpen kStage st : Dig) (ctr : UInt64) :
    (bindBlockAnchorOps st ctr).foldl (fun t x => t.absorb H x.1 x.2)
      ⟨H ⟨some kOpen, absorbMsg (H ⟨some kOpen, startMsg (ascii "b6b-source-bat-outer-anchor")⟩)
        (ascii "b6b-outer-profile-key") kStage.toList⟩, 0, some kOpen⟩ =
      Tr.absorbU64 H (Tr.absorb H (Tr.absorb H (Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen)
        (ascii "b6b-outer-profile-key") kStage.toList)
        (ascii "b6b-outer-state") st.toList) (ascii "b6b-outer-counter") ctr := rfl

/-- The 3 `.pt` absorbs of `context` on `.blkOpen` (after `q4` `.dep`). -/
def contextTailOps (G : LaterGeo) (parent : Dig) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-tower-parent", parent.toList),
   (ascii "b6b-tower-w3-geometry", G.w3.bytes),
   (ascii "b6b-tower-w4-geometry", G.w4.bytes)]

theorem contextTailOps_lab64 (G : LaterGeo) (parent : Dig) :
    ∀ p ∈ contextTailOps G parent, p.1.length ≤ 64 := by
  intro p hp
  simp only [contextTailOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem contextTailOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (G : LaterGeo) (parent : Dig) :
    ∀ p ∈ contextTailOps G parent, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [contextTailOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · have : (ascii "b6b-tower-parent").length = 16 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-tower-w3-geometry").length = 21 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-tower-w4-geometry").length = 21 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega

theorem contextTailOps_foldl_eq (H : HIn → Dig) (kOpen : Dig) (L : LaterGeo) (parent : Dig) :
    ((contextTailOps L parent).foldl (fun (t : Tr) x => t.absorb H x.1 x.2)
      (⟨H ⟨some kOpen, startMsg (ascii "b6b-native-tower-plan")⟩, 0, some kOpen⟩ : Tr)).state =
      context H kOpen L parent := rfl

/-- The 11 `.pt` absorbs of `firstT0` (5, after `q5` `.dep`) + `firstStartT` (6) on `.blkOpen`. -/
def firstBlkHeadOps (G : FirstGeo) (anchor aRoot hRoot : Dig) (tgt maskSum : Fp2) : List (List UInt8 × List UInt8) :=
  let shape := le64 (UInt64.ofNat G.a.rows) ++ le64 (UInt64.ofNat G.h.rows) ++ le64 (UInt64.ofNat G.a.width)
    ++ le64 (UInt64.ofNat G.a.pads) ++ le64 (UInt64.ofNat G.a.checks)
  [(ascii "b6b-native-rung-parent", anchor.toList),
   (ascii "b6b-a-geometry", G.a.bytes),
   (ascii "b6b-h-geometry", G.h.bytes),
   (ascii "b6b-u-coefficients-in-h", le64 (UInt64.ofNat G.uWords)),
   (ascii "b6b-w2-geometry", G.w2.bytes),
   (ascii "b6b-source-fold-shape", shape),
   (ascii "b6b-source-fold-a", aRoot.toList),
   (ascii "b6b-source-fold-h", hRoot.toList),
   (ascii "b6b-source-fold-mask", hRoot.toList),
   (ascii "b6b-source-fold-target", [tgt].flatMap Fp2.toBytes),
   (ascii "b6b-source-fold-mask-sum", [maskSum].flatMap Fp2.toBytes)]

theorem firstBlkHeadOps_lab64 (G : FirstGeo) (anchor aRoot hRoot : Dig) (tgt maskSum : Fp2) :
    ∀ p ∈ firstBlkHeadOps G anchor aRoot hRoot tgt maskSum, p.1.length ≤ 64 := by
  intro p hp
  simp only [firstBlkHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

theorem firstBlkHeadOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (anchor aRoot hRoot : Dig) (tgt maskSum : Fp2) :
    ∀ p ∈ firstBlkHeadOps G anchor aRoot hRoot tgt maskSum, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [firstBlkHeadOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have : (ascii "b6b-native-rung-parent").length = 22 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-a-geometry").length = 14 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-h-geometry").length = 14 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-u-coefficients-in-h").length = 23 := by decide +kernel
    have : (le64 (UInt64.ofNat G.uWords)).length = 8 := le64_lenB _
    dsimp only; omega
  · have : (ascii "b6b-w2-geometry").length = 15 := by decide +kernel
    dsimp only; rw [shp_bytes_length]; omega
  · have : (ascii "b6b-source-fold-shape").length = 21 := by decide +kernel
    have : (le64 (UInt64.ofNat G.a.rows) ++ le64 (UInt64.ofNat G.h.rows) ++ le64 (UInt64.ofNat G.a.width)
      ++ le64 (UInt64.ofNat G.a.pads) ++ le64 (UInt64.ofNat G.a.checks)).length = 40 := by simp [le64_lenB]
    dsimp only; omega
  · have : (ascii "b6b-source-fold-a").length = 17 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-source-fold-h").length = 17 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-source-fold-mask").length = 20 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-source-fold-target").length = 22 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · have : (ascii "b6b-source-fold-mask-sum").length = 24 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem firstBlkHeadOps_foldl_eq (H : HIn → Dig) (kOpen : Dig) (G : FirstGeo) (anchor aRoot hRoot : Dig)
    (tgt maskSum : Fp2) :
    (firstBlkHeadOps G anchor aRoot hRoot tgt maskSum).foldl (fun t x => t.absorb H x.1 x.2)
      ⟨H ⟨some kOpen, startMsg (ascii firstOpeningProfile)⟩, 0, some kOpen⟩ =
      firstStartT H G (firstT0 H kOpen G anchor) aRoot hRoot tgt maskSum := rfl

/-- The `1 + 2 * gens.length` absorb ops of `blockT3`. -/
def blockT3Ops (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List (List UInt8 × List UInt8) :=
  (ascii "b6b-w2-scalar-target", [ptarget].flatMap Fp2.toBytes) ::
    gens.flatMap fun g =>
      [(ascii "b6b-w2-old-index", le64 (UInt64.ofNat g.1)),
       (ascii "b6b-w2-old-targets", [g.2.1, g.2.2].flatMap Fp2.toBytes)]

theorem blockT3Ops_length (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (blockT3Ops ptarget gens).length = 1 + 2 * gens.length := by
  unfold blockT3Ops; rw [List.length_cons, List.length_flatMap]
  have hsum : (gens.map fun g => ([(ascii "b6b-w2-old-index", le64 (UInt64.ofNat g.1)),
      (ascii "b6b-w2-old-targets", [g.2.1, g.2.2].flatMap Fp2.toBytes)] : List _).length).sum = 2 * gens.length := by
    induction gens with
    | nil => rfl
    | cons _ rest ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]; omega
  omega

theorem blockT3Ops_lab64 (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ blockT3Ops ptarget gens, p.1.length ≤ 64 := by
  intro p hp
  simp only [blockT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · dsimp only; decide +kernel
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> (dsimp only; decide +kernel)

theorem blockT3Ops_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ p ∈ blockT3Ops ptarget gens, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [blockT3Ops, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨g, _, hmem⟩
  · have : (ascii "b6b-w2-scalar-target").length = 20 := by decide +kernel
    dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega
  · simp only [List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have : (ascii "b6b-w2-old-index").length = 16 := by decide +kernel
      have : (le64 (UInt64.ofNat g.1)).length = 8 := le64_lenB _
      dsimp only; omega
    · have : (ascii "b6b-w2-old-targets").length = 18 := by decide +kernel
      dsimp only; rw [fp2_flatMap_toBytes_length]; simp; omega

theorem blockT3Ops_foldl_eq (H : HIn → Dig) (t : Tr) (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (blockT3Ops ptarget gens).foldl (fun t x => t.absorb H x.1 x.2) t = blockT3 H t ptarget gens := by
  unfold blockT3Ops blockT3; rw [List.foldl_cons]; dsimp only [Tr.absorbFp2]
  generalize t.absorb H (ascii "b6b-w2-scalar-target") ([ptarget].flatMap Fp2.toBytes) = t0
  induction gens generalizing t0 with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldl_cons]; exact ih _

/-- The 2 absorbs of `absorbTerminal` on `.stage`. -/
def absorbTermOps (terminal : Tr) : List (List UInt8 × List UInt8) :=
  [(ascii "b6b-checked-tower-terminal", terminal.state.toList),
   (ascii "b6b-checked-tower-draws", le64 terminal.counter)]

theorem absorbTermOps_lab64 (terminal : Tr) : ∀ p ∈ absorbTermOps terminal, p.1.length ≤ 64 := by
  intro p hp
  simp only [absorbTermOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> (dsimp only; decide +kernel)

theorem absorbTermOps_fit {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (terminal : Tr) :
    ∀ p ∈ absorbTermOps terminal, 48 + p.1.length + p.2.length ≤ Lq := by
  intro p hp
  simp only [absorbTermOps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have : (ascii "b6b-checked-tower-terminal").length = 26 := by decide +kernel
    dsimp only; rw [List.Vector.toList_length]; omega
  · have : (ascii "b6b-checked-tower-draws").length = 23 := by decide +kernel
    have : (le64 terminal.counter).length = 8 := le64_lenB _
    dsimp only; omega

theorem absorbTermOps_foldl_eq (H : HIn → Dig) (trial terminal : Tr) :
    (absorbTermOps terminal).foldl (fun t x => t.absorb H x.1 x.2) trial =
      absorbTerminal H trial terminal := rfl

/-- Fixed `156 = 111 + 45` claims for every installed `/2` block tower (`BlkSiteStagesJ.preS_total`). -/
def blkTowerClaims : ℕ := 156

def blkTowerFirstTrLen : ℕ :=
  (4 + blkTowerClaims) + 2 + 3 + 11 + 1 + 2 * (blockFirstGeometry jV1OpeningTranscript 21).k +
    1 + (shpAV2.checks + 3) / 4 + (1 + 2 * shpAV2.checks) + (2 + 2 * shpAV2.checks)

def blkTowerTrLen : ℕ := blkTowerFirstTrLen + suffixTrLen laterV2 + 2

def blkTowerLeafLen (k : Fin blocks) : ℕ :=
  2 ^ jTreeDepth (.inr (.blkW2 k)) + suffixLeafLen (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))

def blkTowerNodeLen (k : Fin blocks) : ℕ :=
  (2 ^ jTreeDepth (.inr (.blkW2 k)) - 1) + suffixNodeLen (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))

def blkTowerW2Off : ℕ :=
  (4 + blkTowerClaims) + 2 + 3 + 11 + 1 + 2 * (blockFirstGeometry jV1OpeningTranscript 21).k

def blkTowerFirstIdxOff (k : Fin blocks) : ℕ :=
  blkTowerW2Off + treePtLen (.inr (.blkW2 k)) + 1

def blkTowerSuffixOff (k : Fin blocks) : ℕ :=
  blkTowerFirstTrLen + treePtLen (.inr (.blkW2 k))

def blkTowerLen (k : Fin blocks) : ℕ :=
  blkTowerSuffixOff k + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) + 2

theorem q2_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii "b6b-source-bat-outer-anchor")).length ≤ 2 ^ 20) hL20

theorem q3_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (d : Dig) :
    (absorbMsg d (ascii "b6b-outer-profile-key") jV2StageTranscript.toList).length ≤ Lq := by
  rw [absorbMsg_length_eq, List.Vector.toList_length]
  exact le_trans (by decide +kernel : 48 + (ascii "b6b-outer-profile-key").length + 32 ≤ 2 ^ 20) hL20

theorem q4_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii "b6b-native-tower-plan")).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii "b6b-native-tower-plan")).length ≤ 2 ^ 20) hL20

theorem q5_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii firstOpeningProfile)).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii firstOpeningProfile)).length ≤ 2 ^ 20) hL20

theorem q6_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) :
    (startMsg (ascii jointOpening)).length ≤ Lq :=
  le_trans (by decide +kernel : (startMsg (ascii jointOpening)).length ≤ 2 ^ 20) hL20

theorem q7_le {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (d : Dig) :
    (absorbMsg d (ascii "joint-classifier-outer-key") jV2StageTranscript.toList).length ≤ Lq := by
  rw [absorbMsg_length_eq, List.Vector.toList_length]
  exact le_trans (by decide +kernel : 48 + (ascii "joint-classifier-outer-key").length + 32 ≤ 2 ^ 20) hL20


/-! ### Modular 5-stage decomposition of `blockTowerFixedProg` (keeps kernel `whnf` & `maxRecDepth` tiny) -/

/-- Stage 1 of block tower: `bindBlock` outer absorbs (`4` pts) + `blkTowerClaims` squeezes (`156` pts) on `.stage`. -/
def blockTowerBindProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (aRoot hRoot : Dig) (va vh : List Fp2) (outer : Tr) :
    PProg (QB Lq) Dig (List Fp2 × Tr) :=
  (trAbsOpsFixedProg Lq hL20 .stage outer (bindBlockOuterOps aRoot hRoot va vh)
      (bindBlockOuterOps_lab64 aRoot hRoot va vh)).andThen fun tBind0 =>
  trChallengeFp2VecKeyed Lq (by omega) JTrTag.stage.key blkTowerClaims tBind0

/-- Stage 2 of block tower: `q2..q5` `.dep`s + anchor (`2`) + context (`3`) + first head (`11`) + `eps` (`1`) on `.blkOpen`. -/
def blockTowerPrepProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (aRoot hRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) : PProg (QB Lq) Dig (Fp2 × Tr) :=
  .dep (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), q2_le hL20⟩) fun d2 =>
  .dep (some jV1OpeningTranscript, ⟨absorbMsg d2 (ascii "b6b-outer-profile-key") jV2StageTranscript.toList, q3_le hL20 d2⟩) fun d3 =>
  (trAbsOpsFixedProg Lq hL20 .blkOpen ⟨d3, 0, some jV1OpeningTranscript⟩ (bindBlockAnchorOps trial.state trial.counter)
      (bindBlockAnchorOps_lab64 trial.state trial.counter)).andThen fun tAnc =>
  .dep (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-native-tower-plan"), q4_le hL20⟩) fun d4 =>
  (trAbsOpsFixedProg Lq hL20 .blkOpen ⟨d4, 0, some jV1OpeningTranscript⟩ (contextTailOps laterV2 tAnc.state)
      (contextTailOps_lab64 laterV2 tAnc.state)).andThen fun tCtx =>
  .dep (some jV1OpeningTranscript, ⟨startMsg (ascii firstOpeningProfile), q5_le hL20⟩) fun d5 =>
  (trAbsOpsFixedProg Lq hL20 .blkOpen ⟨d5, 0, some jV1OpeningTranscript⟩
      (firstBlkHeadOps G tCtx.state aRoot hRoot tgt sum)
      (firstBlkHeadOps_lab64 G tCtx.state aRoot hRoot tgt sum)).andThen fun tStart =>
  trChallengeFp2Keyed Lq (by omega) JTrTag.blkOpen.key tStart

/-- Stage 3 of block tower: `foldRoundsFixedProg` (`2 * logical.rowVars` pts) + `tid` tree commit. -/
def blockTowerFoldW2Prog (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (G : FirstGeo) (logical : Shp) (source : SourceRows) (coeff : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) :
    PProg (QB Lq) Dig ((List (Fp2 × Fp2) × RoundState) × SourceRows × OracleData) :=
  (foldRoundsFixedProg Lq hL20 .blkOpen logical.rowVars (source.u.take G.uWords) eps logical.rowVars
      ⟨[], sum.add (eps.mul tgt), trEps, padded logical coeff, padded logical source.data,
        source.pads ++ List.replicate ((2 ^ logical.rowVars - logical.rows) * logical.pads) Fp2.zero⟩).andThen fun rFold =>
  (commitTowerTreeFixedProg Lq hL20 cs tid G.w2 G.w2.maskWords
      ((switchPack logical G.w2 rFold.2 source.u coins.firstSwitch).getD ⟨[], [], []⟩)
      coins.firstSwitch.salts).andThen fun odW2 =>
  .ret (rFold, (switchPack logical G.w2 rFold.2 source.u coins.firstSwitch).getD ⟨[], [], []⟩, odW2)

/-- Stage 4 of block tower: bind `w2` (`1`) + `chIdx` + `blockT3` + `draws` on `.blkOpen`. -/
def blockTowerIdxDrawProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (a h : Committed)
    (stFold : RoundState) (odW2 : OracleData) :
    PProg (QB Lq) Dig (List OldCol × (Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) :=
  (trAbsorbKeyed Lq hL20 JTrTag.blkOpen.key stFold.tr (ascii "b6b-bind-w2-before-old-positions")
      (by decide +kernel) odW2.root.toList).andThen fun tW2 =>
  (chIdxFixedProg Lq (by omega) .blkOpen G.a.checks G.a.domain tW2).andThen fun rIdx =>
  let cols := (rIdx.1.mapM fun position => do
    let ac ← ProverCommit.opening a.oracle position
    let hc ← ProverCommit.opening h.oracle position
    some (⟨position, ac, hc⟩ : OldCol)).getD []
  let gens := ((List.zip rIdx.1 cols).mapM fun x =>
    (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW stFold.point)) (G.a.rows + G.h.rows)
      (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD []
  let t3Ops := padAbsOps (1 + 2 * G.a.checks) (blockT3Ops stFold.sum gens)
  (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2 t3Ops (padAbsOps_lab64 (blockT3Ops_lab64 stFold.sum gens))).andThen fun t3 =>
  (drawsFixedProg Lq hL20 .blkOpen G.a.checks t3 (ascii "b6b-w2-bat-weights") (by decide +kernel)
      stFold.sum gens).andThen fun rDr =>
  .ret (cols, rDr)

/-- Stage 5 of block tower: `suffixFixedProg` (`W3`, `W4`, `baseMask`) + `absorbTerminal` (`2` pts on `.stage`). -/
def blockTowerEndProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (G : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : FirstRungP) (trial : Tr) : PProg (QB Lq) Dig (List UInt8 × Tr) :=
  (suffixFixedProg Lq hL20 cs .blkOpen 21 laterV2 tidW3 tidW4 tidMask
      w2 b2 coins).andThen fun rSuf =>
  (trAbsOpsFixedProg Lq hL20 .stage trial (absorbTermOps rSuf.2) (absorbTermOps_lab64 rSuf.2)).andThen fun endTr =>
  let bEnc := (firstEncodePure G firstP).getD []
  .ret (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix rSuf.1, endTr)

/-- Helper computing the W2 `Batch` from Stage 2/3/4 outputs (keeps `blockTowerFixedProg` and `blockTowerSliceSpecJ` syntactically identical). -/
def blkMakeB2 (G : FirstGeo) (terms : List WTerm) (pt : List Fp2) (eps : Fp2)
    (rDr : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) : Batch :=
  let w0 := (generatorWeights 21 G.a G.uWords G.w2 rDr.2.2.1).getD []
  let scale := rDr.1.mul eps
  let amt : List WTerm := terms.map fun m => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, (scale.mul m.2.2.2.2).mul (eqW pt m.1))
  let w1 := addTerms (w0.take G.a.width) amt ++ w0.drop G.a.width
  let w2v := w1.take (G.a.width + G.a.pads) ++ addPrefix (w1.drop (G.a.width + G.a.pads)) (maskTargetAdd pt rDr.1)
  ⟨G.w2.rows, G.w2.width, w2v, rDr.2.1, rDr.2.2.2, true⟩

/-- Pure helper computing `(source, cb, coeff, sum)` from Stage 1 output (zero `let`s before `.andThen`!). -/
def blkPrepTuple (G : FirstGeo) (logical : Shp) (a h : Committed) (claims : BlockSrc) (ws : List Fp2) :
    SourceRows × (Fp2 × List WTerm) × List Fp2 × Fp2 :=
  let source : SourceRows := (unionWitness G a.source h.source).getD ⟨[], [], []⟩
  let cb := (claimBatch G.k G.a.width true [(0, claims.a), (G.a.rows, claims.h)] ws).getD (Fp2.zero, [])
  let coeff := (initialWeights logical cb.2).getD []
  let sum := maskCubeSum logical.rowVars (source.u.take G.uWords)
  (source, cb, coeff, sum)

/-- Parametric 5-stage block tower `PProg` over opaque tree IDs (prevents kernel `Nat.succ` unrolling on `2^18`). -/
def blockTowerFixedProgGen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) :
    PProg (QB Lq) Dig (List UInt8 × Tr) :=
  (blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).andThen fun rWs =>
  (blockTowerPrepProg Lq hL20 (blockFirstGeometry jV1OpeningTranscript 21) a.oracle.root h.oracle.root rWs.2
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.1.1
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.2.2).andThen fun rEps =>
  (blockTowerFoldW2Prog Lq hL20 cs tid2 (blockFirstGeometry jV1OpeningTranscript 21)
      (unionShape (blockFirstGeometry jV1OpeningTranscript 21))
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).1
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.2.1
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.1.1
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.2.2
      rEps.1 rEps.2 coins).andThen fun rFW =>
  (blockTowerIdxDrawProg Lq hL20 (blockFirstGeometry jV1OpeningTranscript 21) a h rFW.1.2 rFW.2.2).andThen fun rID =>
  blockTowerEndProg Lq hL20 cs tid3 tid4 tidM
    (blockFirstGeometry jV1OpeningTranscript 21) ⟨rFW.2.1, rFW.2.2⟩
    (blkMakeB2 (blockFirstGeometry jV1OpeningTranscript 21)
      (blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.1.2
      rFW.1.2.point rEps.1 rID.2)
    coins
    ⟨rFW.2.2.root, ⟨(blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims rWs.1).2.2.2, rFW.1.1⟩, rID.1⟩
    rWs.2

/-- Fixed-schedule `produceBlockTowerR lrV2` for block `k : Fin 26` at the installed v2 geometry and keys.
Emits all 4 tower trees (`blkW2 k, blkW3 k, blkW4 k, blkBaseMask k`), 4 `.dep`s (`q2..q5`), and exact transcript
queries on `.stage` (`bindBlock` outer + `absorbTerminal`) and `.blkOpen` (entire tower), with zero replay/verify queries! -/
def blockTowerFixedProg (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) :
    PProg (QB Lq) Dig (List UInt8 × Tr) :=
  blockTowerFixedProgGen Lq hL20 cs (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    a h claims outer coins

theorem drawFields_true_eq (H : HIn → Dig) :
    ∀ (n : ℕ) (t : Tr), drawFields H t n true = some (t.challengeFp2Vec H n)
  | 0, _ => rfl
  | n + 1, t => by
    unfold drawFields drawField
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      drawFields_true_eq H n (t.challengeFp2 H).2]
    rfl

private theorem oldColsR_eq_pure {lr : LeafRule} (H : HIn → Dig) (tags : Role → MTag) (G : FirstGeo)
    (aRoot hRoot : Dig) (point : List Fp2) (pos : List ℕ) (cols : List OldCol) (gens : List (ℕ × Fp2 × Fp2))
    (h : oldColsR lr H tags G aRoot hRoot point pos cols = some gens) :
    ((List.zip pos cols).mapM fun x =>
      (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW point)) (G.a.rows + G.h.rows)
        (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)) = some gens := by
  unfold oldColsR at h
  generalize List.zip pos cols = pairs at h ⊢
  induction pairs generalizing gens with
  | nil => simpa using h
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨_, _, _, _, _, _, fu, hfu, rfl⟩ := hy
    exact ⟨(x.1, fu.1, fu.2), by rw [hfu]; rfl, ys, ih ys hys, rfl⟩

private theorem foldl_absorb_keyB (H : HIn → Dig) (ops : List (List UInt8 × List UInt8)) (t : Tr) :
    (ops.foldl (fun t x => t.absorb H x.1 x.2) t).key = t.key := by
  induction ops generalizing t with
  | nil => rfl
  | cons _ rest ih => exact ih _

private theorem sqDs_lenB (H : HIn → Dig) : ∀ (n : ℕ) (t : Tr), (sqDs H t n).length = n
  | 0, _ => rfl
  | m + 1, t => by
    change ((t.squeeze H).1 :: sqDs H (t.squeeze H).2 m).length = m + 1
    rw [List.length_cons, sqDs_lenB H m]

private theorem foldRounds_keyB (H : HIn → Dig) :
    ∀ (ws : List (Fp2 × Fp2)) (pt : List Fp2) (s0 : Fp2) (t : Tr) (cf : List Fp2)
      (pt' : List Fp2) (s' : Fp2) (t' : Tr) (cf' : List Fp2),
      foldRounds H ws pt s0 t cf = some (pt', s', t', cf') → t'.key = t.key
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.2.1 ▸ rfl
  | w :: rest, pt, s0, t, cf, pt', s', t', cf', h => by
    unfold foldRounds at h
    cases hadv : advance H w s0 t with
    | none => rw [hadv] at h; cases h
    | some r =>
      rw [hadv] at h
      have ht1 : r.2.2.key = t.key := by
        unfold advance at hadv
        split at hadv
        · dsimp only at hadv
          split at hadv
          · have heq := Prod.mk.inj (Option.some.inj hadv)
            have heq2 := Prod.mk.inj heq.2
            rw [← heq2.2]; rfl
          · cases hadv
        · cases hadv
      exact (foldRounds_keyB H rest _ _ _ _ _ _ _ _ h).trans ht1

private theorem challengeFp2_keyB (H : HIn → Dig) (t : Tr) : (t.challengeFp2 H).2.key = t.key := rfl

private theorem firstStartT_key (H : HIn → Dig) (G : FirstGeo) (t : Tr) (aRoot hRoot : Dig) (tgt maskSum : Fp2) :
    (firstStartT H G t aRoot hRoot tgt maskSum).key = t.key := rfl

private theorem firstT0_key (H : HIn → Dig) (k : Dig) (G : FirstGeo) (d : Dig) :
    (firstT0 H k G d).key = some k := rfl

private theorem drawField_keyB (H : HIn → Dig) (t : Tr) (az : Bool) (x : Fp2) (t' : Tr)
    (h : drawField H t az = some (x, t')) : t'.key = t.key := by
  unfold drawField at h; dsimp only at h
  split at h
  · cases h
  · exact (Prod.mk.inj (Option.some.inj h)).2 ▸ rfl

private theorem drawStep_foldl_keyB (H : HIn → Dig) (az : Bool) :
    ∀ (gs : List (ℕ × Fp2 × Fp2)) (tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t : Tr)
      (tg' : Fp2) (ps' : List (ℕ × Fp2 × Fp2)) (t' : Tr),
      gs.foldl (drawStep H az) (some (tg, ps, t)) = some (tg', ps', t') → t'.key = t.key
  | [], _, _, _, _, _, _, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2 ▸ rfl
  | g :: rest, tg, ps, t, tg', ps', t', h => by
    simp only [List.foldl_cons, drawStep] at h
    cases h1 : drawField H t az with
    | none => rw [h1] at h; exact (by
        have hnone : ∀ (l : List (ℕ × Fp2 × Fp2)), l.foldl (drawStep H az) none = none := fun l => by
          induction l with | nil => rfl | cons _ r ih => exact ih
        rw [hnone] at h; cases h)
    | some r1 =>
      rw [h1] at h; dsimp only at h
      cases h2 : drawField H r1.2 az with
      | none => rw [h2] at h; exact (by
          have hnone : ∀ (l : List (ℕ × Fp2 × Fp2)), l.foldl (drawStep H az) none = none := fun l => by
            induction l with | nil => rfl | cons _ r ih => exact ih
          rw [hnone] at h; cases h)
      | some r2 =>
        rw [h2] at h; dsimp only at h
        exact (drawStep_foldl_keyB H az rest _ _ _ _ _ _ h).trans
          ((drawField_keyB H r1.2 az r2.1 r2.2 h2).trans (drawField_keyB H t az r1.1 r1.2 h1))

private theorem draws_keyB (H : HIn → Dig) (t : Tr) (lab : List UInt8) (tgt : Fp2)
    (gs : List (ℕ × Fp2 × Fp2)) (az : Bool) (sc dtgt : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr)
    (h : draws H t lab tgt gs az = some (sc, dtgt, ps, t')) : t'.key = t.key := by
  unfold draws at h
  cases h1 : drawField H (t.absorb H lab (ascii "scalar,ordered-source-and-u")) az with
  | none => rw [h1] at h; cases h
  | some r1 =>
    rw [h1] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨tg', ps', tb⟩, h2, heq⟩ := h
    have htbEq : tb = t' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
    subst htbEq
    exact (drawStep_foldl_keyB H az gs _ _ r1.2 tg' ps' tb h2).trans
      (drawField_keyB H (t.absorb H lab (ascii "scalar,ordered-source-and-u")) az r1.1 r1.2 h1)

private theorem isPow2_two_powB (n : ℕ) : isPow2 (2 ^ n) = true := by
  unfold isPow2
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  simp

private theorem bindBlock_unpack (H : HIn → Dig) (kOpen : Dig) (outer : Tr) (kOuter : Dig)
    (hk : outer.key = some kOuter) (aRoot hRoot : Dig) (va vh : List Fp2)
    (trial : Tr) (parent : Dig) (ws : List Fp2)
    (h : bindBlock H kOpen outer aRoot hRoot va vh true = some (trial, parent, ws)) :
    ((bindBlockOuterOps aRoot hRoot va vh).foldl (fun t x => t.absorb H x.1 x.2) outer).challengeFp2Vec H
        (va.length + vh.length) = (ws, trial) ∧
    parent = (Tr.absorbU64 H (Tr.absorb H (Tr.absorb H (Tr.newTagged H (ascii "b6b-source-bat-outer-anchor") kOpen)
      (ascii "b6b-outer-profile-key") kOuter.toList)
      (ascii "b6b-outer-state") trial.state.toList) (ascii "b6b-outer-counter") trial.counter).state := by
  unfold bindBlock at h
  rw [hk] at h
  simp only [Option.bind_eq_bind, Option.bind_some, drawFields_true_eq, pure] at h
  have h1 := Option.some.inj h
  have h2 := Prod.mk.inj h1
  have h3 := Prod.mk.inj h2.2
  refine ⟨?_, ?_⟩
  · rw [bindBlockOuterOps_foldl_eq]
    exact Prod.ext h3.2 h2.1
  · rw [← h3.1, h2.1]

private theorem proveMaskedFold_unpack (H : HIn → Dig) (s : Shp) (coeff data pads u : List Fp2)
    (start : Fp2 → Option (Fp2 × Fp2 × Tr)) (fp : FoldP) (stOut : RoundState)
    (h : proveMaskedFold H s coeff data pads u start = some (fp, stOut)) :
    ∃ eps tgt0 trEps words,
      start (maskCubeSum s.rowVars u) = some (eps, tgt0, trEps) ∧
      makeRounds H s.rowVars u eps s.rowVars
        ⟨[], tgt0, trEps, padded s coeff, padded s data,
          pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero⟩ = some (words, stOut) ∧
      fp = ⟨maskCubeSum s.rowVars u, words⟩ := by
  unfold proveMaskedFold at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, ⟨eps, tgt0, trEps⟩, hst, ⟨words, written⟩, hmr, fold', hrf, _, _, hfpEq⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfpEq)
  have hfoldEq : written = fold' := Option.some.inj
    ((replayFold_of_makeRounds H s.rowVars u eps s.rowVars _ written words hmr).symm.trans hrf)
  subst hfoldEq
  exact ⟨eps, tgt0, trEps, words, hst, hmr, rfl⟩

private theorem idxLoop_keyB (H : HIn → Dig) (bound : ℕ) :
    ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ), (idxLoop H bound fuel t rem acc).2.key = t.key
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    unfold idxLoop
    split_ifs
    · rfl
    · rfl
    · exact idxLoop_keyB H bound fuel (t.squeeze H).2 _ _

private theorem chIdx_keyB (H : HIn → Dig) (n bound : ℕ) (t : Tr) (pos : List ℕ) (t' : Tr)
    (h : t.challengeIndices H n bound = some (pos, t')) : t'.key = t.key := by
  unfold Tr.challengeIndices at h
  split at h
  · have ht := (Prod.mk.inj (Option.some.inj h)).2
    rw [← ht]
    exact idxLoop_keyB H bound _ t _ _
  · cases h


/-! ### Stage `_run` lemmas -/

private theorem blockTowerBindProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (aRoot hRoot : Dig)
    (va vh : List Fp2) (outer : Tr) (G : QB Lq → Dig) (ws : List Fp2) (trial : Tr)
    (htKey : outer.key = some jV2StageTranscript) (hva : va.length ≤ 256) (hvh : vh.length ≤ 256)
    (hvecEq : ((bindBlockOuterOps aRoot hRoot va vh).foldl (fun t x => t.absorb (liftH G) x.1 x.2) outer).challengeFp2Vec
      (liftH G) blkTowerClaims = (ws, trial)) :
    (blockTowerBindProg Lq hL20 aRoot hRoot va vh outer).run G = (ws, trial) := by
  unfold blockTowerBindProg
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G outer _ _ htKey
    (bindBlockOuterOps_fit hL20 aRoot hRoot va vh hva hvh)]
  have htOuterKey : ((bindBlockOuterOps aRoot hRoot va vh).foldl (fun t x => t.absorb (liftH G) x.1 x.2) outer).key =
      JTrTag.stage.key := by rw [foldl_absorb_keyB]; exact htKey
  rw [trChallengeFp2VecKeyed_run Lq (by omega) JTrTag.stage.key G blkTowerClaims _ htOuterKey, hvecEq]

private theorem blockTowerPrepProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Gf : FirstGeo) (aRoot hRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) (G : QB Lq → Dig) (parent : Dig) (eps : Fp2) (trEps : Tr)
    (hpar0 : parent = (Tr.absorbU64 (liftH G) (Tr.absorb (liftH G) (Tr.absorb (liftH G)
      (Tr.newTagged (liftH G) (ascii "b6b-source-bat-outer-anchor") jV1OpeningTranscript)
      (ascii "b6b-outer-profile-key") jV2StageTranscript.toList)
      (ascii "b6b-outer-state") trial.state.toList) (ascii "b6b-outer-counter") trial.counter).state)
    (hdrawEps' : (firstStartT (liftH G) Gf (firstT0 (liftH G) jV1OpeningTranscript Gf
      (context (liftH G) jV1OpeningTranscript laterV2 parent)) aRoot hRoot tgt sum).challengeFp2 (liftH G) =
      (eps, trEps)) :
    (blockTowerPrepProg Lq hL20 Gf aRoot hRoot trial tgt sum).run G = (eps, trEps) := by
  unfold blockTowerPrepProg
  dsimp only [PProg.run]
  have hq2 : G (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), q2_le hL20⟩) =
      liftH G ⟨some jV1OpeningTranscript, startMsg (ascii "b6b-source-bat-outer-anchor")⟩ :=
    (liftH_eq G _ _ (q2_le hL20)).symm
  have hq3 : G (some jV1OpeningTranscript, ⟨absorbMsg (G (some jV1OpeningTranscript,
      ⟨startMsg (ascii "b6b-source-bat-outer-anchor"), q2_le hL20⟩)) (ascii "b6b-outer-profile-key")
      jV2StageTranscript.toList, q3_le hL20 _⟩) =
      liftH G ⟨some jV1OpeningTranscript, absorbMsg (liftH G ⟨some jV1OpeningTranscript,
        startMsg (ascii "b6b-source-bat-outer-anchor")⟩) (ascii "b6b-outer-profile-key") jV2StageTranscript.toList⟩ := by
    rw [hq2]; exact (liftH_eq G _ _ (q3_le hL20 _)).symm
  have hq4 : G (some jV1OpeningTranscript, ⟨startMsg (ascii "b6b-native-tower-plan"), q4_le hL20⟩) =
      liftH G ⟨some jV1OpeningTranscript, startMsg (ascii "b6b-native-tower-plan")⟩ :=
    (liftH_eq G _ _ (q4_le hL20)).symm
  have hq5 : G (some jV1OpeningTranscript, ⟨startMsg (ascii firstOpeningProfile), q5_le hL20⟩) =
      liftH G ⟨some jV1OpeningTranscript, startMsg (ascii firstOpeningProfile)⟩ :=
    (liftH_eq G _ _ (q5_le hL20)).symm
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .blkOpen G _ _ _ rfl (bindBlockAnchorOps_fit hL20 _ _)]
  dsimp only [PProg.run]
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .blkOpen G _ _ _ rfl (contextTailOps_fit hL20 laterV2 _)]
  dsimp only [PProg.run]
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .blkOpen G _ _ _ rfl (firstBlkHeadOps_fit hL20 Gf _ _ _ _ _)]
  rw [hq3, bindBlockAnchorOps_foldl_eq, ← hpar0, hq4, contextTailOps_foldl_eq, hq5, firstBlkHeadOps_foldl_eq]
  have hfirstKey : (firstStartT (liftH G) Gf (firstT0 (liftH G) jV1OpeningTranscript Gf
      (context (liftH G) jV1OpeningTranscript laterV2 parent)) aRoot hRoot tgt sum).key = JTrTag.blkOpen.key := by
    rw [firstStartT_key, firstT0_key]; rfl
  rw [trChallengeFp2Keyed_run Lq (by omega) JTrTag.blkOpen.key _ hfirstKey G, hdrawEps']

private theorem blockTowerFoldW2Prog_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (Gf : FirstGeo) (logical : Shp) (source : SourceRows) (coeff : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) (G : QB Lq → Dig)
    (words : List (Fp2 × Fp2)) (stFold : RoundState) (w2Src : SourceRows) (odW2 : OracleData)
    (htrEpsKey : trEps.key = JTrTag.blkOpen.key)
    (hmr : makeRounds (liftH G) logical.rowVars (source.u.take Gf.uWords) eps logical.rowVars
      ⟨[], sum.add (eps.mul tgt), trEps, padded logical coeff, padded logical source.data,
        source.pads ++ List.replicate ((2 ^ logical.rowVars - logical.rows) * logical.pads) Fp2.zero⟩ =
      some (words, stFold))
    (hsw : switchPack logical Gf.w2 stFold source.u coins.firstSwitch = some w2Src)
    (hsd : Gf.w2.codeLog = jTreeDepth tid) (hsl : 8 * Gf.w2.lanes ≤ Lq - 32)
    (hs2 : ∀ j : Fin (2 ^ jTreeDepth tid), coins.firstSwitch.salts j.val = jLeafSalt cs ⟨tid, j⟩)
    (hcomW2' : commitRowsWithR lrV2 (liftH G) jV2TowerTags Gf.w2 Gf.w2.maskWords w2Src coins.firstSwitch.salts = some odW2) :
    (blockTowerFoldW2Prog Lq hL20 cs tid Gf logical source coeff tgt sum eps trEps coins).run G =
      ((words, stFold), w2Src, odW2) := by
  unfold blockTowerFoldW2Prog
  rw [PProg.run_andThen, foldRoundsFixedProg_run Lq hL20 .blkOpen logical.rowVars _ eps G logical.rowVars _ words stFold
    htrEpsKey hmr]
  dsimp only
  rw [hsw]; dsimp only [Option.getD]
  rw [PProg.run_andThen, commitTowerTreeFixedProg_run Lq hL20 cs tid Gf.w2 hsd hsl
    Gf.w2.maskWords w2Src coins.firstSwitch.salts hs2 G odW2 hcomW2']
  rfl

private theorem blockTowerIdxDrawProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (Gf : FirstGeo) (a h : Committed)
    (stFold : RoundState) (odW2 : OracleData) (G : QB Lq → Dig)
    (ps : List ℕ) (tCh : Tr) (cols : List OldCol) (gens1 : List (ℕ × Fp2 × Fp2))
    (sc1 dtgt1 : Fp2) (pairs1 : List (ℕ × Fp2 × Fp2)) (tDr1 : Tr)
    (hwrKey : stFold.tr.key = JTrTag.blkOpen.key)
    (hpowA : isPow2 Gf.a.domain = true)
    (hch : (stFold.tr.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") odW2.root.toList).challengeIndices
      (liftH G) Gf.a.checks Gf.a.domain = some (ps, tCh))
    (hcols : (ps.mapM fun position => do
      let ac ← ProverCommit.opening a.oracle position
      let hc ← ProverCommit.opening h.oracle position
      some (⟨position, ac, hc⟩ : OldCol)) = some cols)
    (hcolsLen : cols.length = ps.length)
    (hoc1 : oldColsR lrV2 (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root stFold.point ps cols = some gens1)
    (hdr1 : draws (liftH G) (blockT3 (liftH G) tCh stFold.sum gens1) (ascii "b6b-w2-bat-weights") stFold.sum gens1 true =
      some (sc1, dtgt1, pairs1, tDr1)) :
    (blockTowerIdxDrawProg Lq hL20 Gf a h stFold odW2).run G = (cols, (sc1, dtgt1, pairs1, tDr1)) := by
  have hbindW2Fit : 48 + (ascii "b6b-bind-w2-before-old-positions").length + odW2.root.toList.length ≤ Lq := by
    have : (ascii "b6b-bind-w2-before-old-positions").length = 32 := by decide +kernel
    rw [List.Vector.toList_length]; omega
  have hbindW2Key : (stFold.tr.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") odW2.root.toList).key =
      JTrTag.blkOpen.key := hwrKey
  have hchRun : (chIdxFixedProg Lq (by omega) .blkOpen Gf.a.checks Gf.a.domain
      (stFold.tr.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") odW2.root.toList)).run G =
      (ps, tCh) := Option.some.inj ((chIdxFixedProg_run Lq (by omega) .blkOpen Gf.a.checks Gf.a.domain _ hbindW2Key
    hpowA G).trans hch)
  have hgensPure := oldColsR_eq_pure (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root stFold.point ps cols gens1 hoc1
  have hpsLenEq : ps.length = Gf.a.checks := by
    have hcr := congrArg Prod.fst hchRun
    unfold chIdxFixedProg at hcr
    rw [PProg.run_andThen, trSqueezeVecKeyed_run Lq (by omega) JTrTag.blkOpen.key G _ _ hbindW2Key] at hcr
    dsimp only [PProg.run] at hcr
    rw [← hcr]
    exact decodeChIdx_length Gf.a.domain Gf.a.checks _ (sqDs_lenB (liftH G) _ _)
  have hgensLen : gens1.length = Gf.a.checks := by
    have hml := mapM_length_eq _ (List.zip ps cols) gens1 hgensPure
    rw [List.length_zip, hcolsLen, min_self, hpsLenEq] at hml
    exact hml
  have hpad : padAbsOps (1 + 2 * Gf.a.checks) (blockT3Ops stFold.sum gens1) = blockT3Ops stFold.sum gens1 :=
    padAbsOps_eq (by rw [blockT3Ops_length, hgensLen])
  have htChKey : tCh.key = JTrTag.blkOpen.key :=
    (chIdx_keyB (liftH G) Gf.a.checks Gf.a.domain _ ps tCh hch).trans hbindW2Key
  have ht3Key : (blockT3 (liftH G) tCh stFold.sum gens1).key = JTrTag.blkOpen.key := by
    rw [← blockT3Ops_foldl_eq, foldl_absorb_keyB]; exact htChKey
  have hdrRun : (drawsFixedProg Lq hL20 .blkOpen Gf.a.checks (blockT3 (liftH G) tCh stFold.sum gens1)
      (ascii "b6b-w2-bat-weights") (by decide +kernel) stFold.sum gens1).run G = (sc1, dtgt1, pairs1, tDr1) :=
    Option.some.inj ((drawsFixedProg_run Lq hL20 .blkOpen Gf.a.checks _ _ _ stFold.sum gens1 ht3Key hgensLen G).trans hdr1)
  unfold blockTowerIdxDrawProg
  rw [PProg.run_andThen, trAbsorbKeyed_run Lq hL20 JTrTag.blkOpen.key stFold.tr hwrKey _ _ _ hbindW2Fit G,
    PProg.run_andThen, hchRun]
  dsimp only
  simp only [hcols, Option.getD]
  simp only [hgensPure]
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .blkOpen G tCh _ _ htChKey
    (by rw [hpad]; exact blockT3Ops_fit hL20 stFold.sum gens1),
    hpad, blockT3Ops_foldl_eq (liftH G) tCh stFold.sum gens1,
    PProg.run_andThen, hdrRun]
  rfl

private theorem blockTowerEndProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (hD3 : laterV2.w3.codeLog = jTreeDepth tidW3)
    (hD4 : laterV2.w4.codeLog = jTreeDepth tidW4) (hDM : laterV2.w4.codeLog = jTreeDepth tidMask)
    (Gf : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : FirstRungP) (trial : Tr) (G : QB Lq → Dig) (tail : LaterTail) (endSuf : Tr) (bEnc : List UInt8)
    (hb2Key : b2.tr.key = JTrTag.blkOpen.key) (hb2AZ : b2.allowZero = true)
    (hs3 : ∀ j : Fin (2 ^ jTreeDepth tidW3), coins.secondSwitch.salts j.val = jLeafSalt cs ⟨tidW3, j⟩)
    (hs4 : ∀ j : Fin (2 ^ jTreeDepth tidW4), coins.thirdSwitch.salts j.val = jLeafSalt cs ⟨tidW4, j⟩)
    (hsM : ∀ j : Fin (2 ^ jTreeDepth tidMask), coins.base.salts j.val = jLeafSalt cs ⟨tidMask, j⟩)
    (hsuf : proveSuffixR lrV2 (liftH G) jV2TowerTags 21 laterV2 w2 b2 coins = some (tail, endSuf))
    (hbEncPure : firstEncodePure Gf firstP = some bEnc)
    (htrialKey : trial.key = JTrTag.stage.key) :
    (blockTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask Gf w2 b2 coins firstP trial).run G =
      (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix tail, absorbTerminal (liftH G) trial endSuf) := by
  have hSufRun := suffixFixedProg_run Lq hL20 cs .blkOpen 21 laterV2 tidW3 tidW4 tidMask
    hD3 (by have : 8 * laterV2.w3.lanes ≤ 1024 := (by decide +kernel); omega) (isPow2_two_powB 18)
    hD4 (by have : 8 * laterV2.w4.lanes ≤ 1024 := (by decide +kernel); omega) (isPow2_two_powB 15)
    hDM (by have : 8 * (laterV2.w4.withRole .baseMask).lanes ≤ 1024 := (by decide +kernel); omega)
    (isPow2_two_powB 16) (by decide +kernel) (by decide +kernel)
    w2 b2 coins hb2Key hb2AZ hs3 hs4 hsM G tail endSuf hsuf
  unfold blockTowerEndProg
  rw [PProg.run_andThen, hSufRun]
  dsimp only
  rw [PProg.run_andThen, trAbsOpsFixedProg_run Lq hL20 .stage G trial _ _ htrialKey (absorbTermOps_fit hL20 endSuf),
    absorbTermOps_foldl_eq]
  dsimp only [PProg.run]
  rw [hbEncPure]; rfl

theorem blockTowerFixedProg_run (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (k : Fin blocks) (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (htKey : outer.key = some jV2StageTranscript)
    (hva : claims.a.length ≤ 256) (hvh : claims.h.length ≤ 256)
    (htot : claims.a.length + claims.h.length = blkTowerClaims)
    (haRows : a.oracle.rows.length = shpAV2.lanes) (hhRows : h.oracle.rows.length = shpHV2.lanes)
    (hs2 : ∀ j : Fin (2 ^ 18), coins.firstSwitch.salts j.val = jLeafSalt cs ⟨.inr (.blkW2 k), j⟩)
    (hs3 : ∀ j : Fin (2 ^ 15), coins.secondSwitch.salts j.val = jLeafSalt cs ⟨.inr (.blkW3 k), j⟩)
    (hs4 : ∀ j : Fin (2 ^ 16), coins.thirdSwitch.salts j.val = jLeafSalt cs ⟨.inr (.blkW4 k), j⟩)
    (hsM : ∀ j : Fin (2 ^ 16), coins.base.salts j.val = jLeafSalt cs ⟨.inr (.blkBaseMask k), j⟩)
    (G : QB Lq → Dig) (bytes : List UInt8) (endTr : Tr)
    (hok : produceBlockTowerR lrV2 (liftH G) jV2TowerTags
      (blockFirstGeometry jV1OpeningTranscript 21) (jCfgV2 jV1OpeningTranscript 21)
      a h claims outer coins = some (bytes, endTr)) :
    (blockTowerFixedProg Lq hL20 cs k a h claims outer coins).run G = (bytes, endTr) := by
  let Gf := blockFirstGeometry jV1OpeningTranscript 21
  let logical := unionShape Gf
  unfold produceBlockTowerR at hok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
  obtain ⟨_, hgd0, _, _, source, huw, ⟨trial, parent, ws⟩, hbb, ⟨tgt, terms⟩, hcb, coeff, hiw,
    ⟨foldP, stFold⟩, hpmf, w2Src, hsw, w2, hcomW2, ⟨ps, tCh⟩, hch, cols, hcols,
    b2, hrep1, ⟨tail, endSuf⟩, hsuf, bEnc, henc, _, hblen, endTr', htv, hres⟩ := hok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres)
  have hshAH : a.oracle.shape = Gf.a ∧ h.oracle.shape = Gf.h := by
    unfold guard at hgd0
    split at hgd0
    · rename_i hh; exact ⟨hh.1, hh.2.1⟩
    · cases hgd0
  have hblen' : bEnc.length < 2 ^ 32 := by
    unfold guard at hblen
    split at hblen
    · rename_i hh; exact hh
    · cases hblen
  -- Unpack `bindBlock` symbolically so `challengeFp2Vec 156` NEVER unfolds in kernel `whnf`!
  have hbb' := hbb
  obtain ⟨hvecRaw, hpar0⟩ := bindBlock_unpack (liftH G) jV1OpeningTranscript outer jV2StageTranscript htKey
    a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) trial parent ws hbb
  have hvecEq : ((bindBlockOuterOps a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)).foldl
      (fun t x => t.absorb (liftH G) x.1 x.2) outer).challengeFp2Vec (liftH G) blkTowerClaims = (ws, trial) := by
    rw [← htot, ← List.length_map Prod.snd, ← List.length_map Prod.snd]
    exact hvecRaw
  -- Unpack `proveMaskedFold` symbolically so `padded (unionShape Gf)` NEVER unfolds in kernel `whnf`!
  obtain ⟨eps, tgt0, trEps, words, hst, hmr, rfl⟩ := proveMaskedFold_unpack (liftH G) logical coeff source.data
    source.pads (source.u.take Gf.uWords) _ foldP stFold hpmf
  simp only [Option.bind_eq_some_iff] at hst
  obtain ⟨⟨eps', trEps'⟩, hdrawEps, _, _, hstEq⟩ := hst
  have hstEq1 := Prod.mk.inj (Option.some.inj hstEq)
  have hstEq2 := Prod.mk.inj hstEq1.2
  have heps' : eps' = eps := hstEq1.1
  have htgt' : tgt0 = (maskCubeSum logical.rowVars (source.u.take Gf.uWords)).add (eps'.mul tgt) := hstEq2.1.symm
  have htr' : trEps' = trEps := hstEq2.2
  subst eps'; subst tgt0; subst trEps'
  have hdrawEps' : (firstStartT (liftH G) Gf (firstT0 (liftH G) jV1OpeningTranscript Gf
      (context (liftH G) jV1OpeningTranscript laterV2 parent)) a.oracle.root h.oracle.root tgt
      (maskCubeSum logical.rowVars (source.u.take Gf.uWords))).challengeFp2 (liftH G) = (eps, trEps) := by
    unfold drawField at hdrawEps
    simp only [jCfgV2, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrawEps
    exact hdrawEps
  -- Unpack `commitSourceR` for W2
  unfold commitSourceR commitRowsR at hcomW2
  simp only [Option.map_eq_some_iff] at hcomW2
  obtain ⟨odW2, hcomW2', rfl⟩ := hcomW2
  -- Unpack `firstBlockReplayR`
  have hrep1' := hrep1
  unfold firstBlockReplayR at hrep1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrep1
  obtain ⟨_, _, ⟨tgt1, ts1⟩, hcb1, _, _, _, _, _, _, ⟨eps1, t1⟩, hde1, _, _,
    ⟨pt1, ptgt1, tFold1, _⟩, hfr1, ⟨ps1, tIdx1⟩, hch1, _, hpsLen, gens1, hoc1, hfbw⟩ := hrep1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hcb1.symm.trans hcb))
  have hde1' : (eps1, t1) = (eps, trEps) := (Option.some.inj hde1).symm.trans hdrawEps'
  obtain ⟨he1, ht1⟩ := Prod.mk.inj hde1'
  subst eps1; subst t1
  have hfr1' : (pt1, ptgt1, tFold1) = (stFold.point, stFold.sum, stFold.tr) := by
    have hmr1 := makeRounds_replayFold (liftH G) logical.rowVars (source.u.take Gf.uWords) eps logical.rowVars
      _ stFold words hmr
    have hcfIndep : ∀ (ws : List (Fp2 × Fp2)) (pt : List Fp2) (s0 : Fp2) (t : Tr) (c1 c2 : List Fp2)
        (ptA ptB : List Fp2) (sA sB : Fp2) (tA tB : Tr) (cA cB : List Fp2),
        foldRounds (liftH G) ws pt s0 t c1 = some (ptA, sA, tA, cA) →
        foldRounds (liftH G) ws pt s0 t c2 = some (ptB, sB, tB, cB) →
        ptA = ptB ∧ sA = sB ∧ tA = tB := by
      intro ws; induction ws with
      | nil =>
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
        simp only [foldRounds, Option.some.injEq, Prod.mk.injEq] at h1 h2
        exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.1.symm.trans h2.2.2.1⟩
      | cons w rest ih =>
        intro pt s0 t c1 c2 ptA ptB sA sB tA tB cA cB h1 h2
        unfold foldRounds at h1 h2
        cases ha : advance (liftH G) w s0 t with
        | none => rw [ha] at h1; cases h1
        | some r =>
          rw [ha] at h1 h2
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
    have ⟨hp', hs', ht'⟩ := hcfIndep words [] _ trEps [] (padded logical coeff) _ _ _ _ _ _ _ _ hfr1 hmr1
    rw [hp', hs', ht']
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hfr1'
  obtain ⟨hps1, ht1'⟩ := Prod.mk.inj (Option.some.inj (hch1.symm.trans hch))
  subst ps1; subst tIdx1
  -- Unpack `firstBatchW`
  unfold firstBatchW at hfbw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfbw
  obtain ⟨⟨sc1, dtgt1, pairs1, tDr1⟩, hdr1, w1, hgw1, hb2Eq⟩ := hfbw
  -- Extract `laterChainR` and `TailOk` from `proveSuffixR`
  have hSufChain : laterChainR lrV2 (liftH G) jV2TowerTags 21 laterV2 odW2.root b2 tail = some endSuf ∧
      TailOk laterV2 tail := by
    unfold proveSuffixR at hsuf
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hsuf
    obtain ⟨⟨p2, w3, b3⟩, hp2, ⟨p3, w4, b4⟩, hp3, ⟨pb, eb⟩, hpb, heq⟩ := hsuf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    have hr2 : replayR lrV2 (liftH G) jV2TowerTags 21 ⟨laterV2.w2, laterV2.w3⟩ odW2.root b2 p2 = some b3 ∧
        w3.oracle.root = p2.nextRoot := by
      unfold proveLaterR at hp2; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, b3', hr, heq2⟩ := hp2
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq2); exact ⟨hr, rfl⟩
    have hr3 : replayR lrV2 (liftH G) jV2TowerTags 21 ⟨laterV2.w3, laterV2.w4⟩ p2.nextRoot b3 p3 = some b4 ∧
        w4.oracle.root = p3.nextRoot := by
      unfold proveLaterR at hp3; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp3
      obtain ⟨_, _, _, _, _, _, _, _, _, _, b4', hr, heq3⟩ := hp3
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq3); rw [← hr2.2]; exact ⟨hr, rfl⟩
    have hvb : verifyBaseR lrV2 (liftH G) jV2TowerTags laterV2.w4 p3.nextRoot b4 pb = some eb := by
      unfold proveBaseLineR at hpb; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hpb
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, et, hv, heqb⟩ := hpb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heqb); rw [← hr3.2]; exact hv
    refine ⟨by unfold laterChainR; simp only [Option.bind_eq_bind, hr2.1, hr3.1, hvb, Option.bind_some],
      laterOk_of_replayR lrV2 (liftH G) jV2TowerTags 21 _ _ _ _ _ hr2.1,
      laterOk_of_replayR lrV2 (liftH G) jV2TowerTags 21 _ _ _ _ _ hr3.1,
      baseOk_of_verifyBaseR lrV2 (liftH G) jV2TowerTags _ _ _ _ _ hvb⟩
  -- Unpack `firstDecodeR` on `bEnc` using `B1Enc.firstDecodeOC_enc`!
  have hdecFirst : firstDecodeR lrV2 (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root bEnc =
      some ⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩ := by
    have hcolsOk : ∀ o ∈ cols,
        ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols.OpenOk a.oracle.rows a.oracle.salts Gf.a a.oracle.tree o.pos o.a ∧
        ZK60.Lib.SegmentRun.JPrivacy.B1TOCCols.OpenOk h.oracle.rows h.oracle.salts Gf.h h.oracle.tree o.pos o.h := by
      have hmem : ∀ (l : List ℕ) (cs' : List OldCol),
          l.mapM (fun position => do
            let ac ← ProverCommit.opening a.oracle position
            let hc ← ProverCommit.opening h.oracle position
            some (⟨position, ac, hc⟩ : OldCol)) = some cs' →
          ∀ o ∈ cs', ProverCommit.opening a.oracle o.pos = some o.a ∧
            ProverCommit.opening h.oracle o.pos = some o.h := by
        intro l; induction l with
        | nil => intro cs' hm; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; intro _ h; cases h
        | cons x rest ih =>
          intro cs' hm
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
          obtain ⟨o0, ⟨ac, hac, hc, hhc, rfl⟩, cr, hcr, rfl⟩ := hm
          intro o ho; rcases List.mem_cons.mp ho with rfl | ho'
          · exact ⟨hac, hhc⟩
          · exact ih cr hcr o ho'
      intro o ho
      obtain ⟨haO, hhO⟩ := hmem ps cols hcols o ho
      have ha1 := opening_colOk a.oracle o.pos o.a haO
      have hh1 := opening_colOk h.oracle o.pos o.h hhO
      rw [hshAH.1] at ha1; rw [hshAH.2] at hh1
      exact ⟨ha1, hh1⟩
    have hdecOC := firstDecodeOC_enc (lrV2OC (L := Lq)) G jV2TowerTags Gf a.oracle.root h.oracle.root
      ⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩ bEnc
      (by rw [firstEncodeOC_run]; exact henc) a.oracle.rows h.oracle.rows a.oracle.salts h.oracle.salts
      a.oracle.tree h.oracle.tree haRows hhRows hcolsOk
    rwa [firstDecodeOC_run] at hdecOC
  have hdecTow : decodeTower laterV2 (firstDecodeR lrV2 (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root)
      (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix tail) =
      some (⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩, tail) :=
    decodeTower_encode laterV2 (by decide +kernel) _ bEnc hblen' _ hdecFirst tail hSufChain.2
  have hendV : endTr' = absorbTerminal (liftH G) trial endSuf := by
    unfold towerVerifyR at htv
    dsimp only [jCfgV2, firstBlockR] at htv
    simp only [Option.bind_eq_bind] at htv
    rw [show decodeTower laterV2 (firstDecodeR lrV2 (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root)
        (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix tail) =
        some (⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩, tail) from hdecTow] at htv
    simp only [Option.bind_some] at htv
    rw [show bindBlock (liftH G) jV1OpeningTranscript outer a.oracle.root h.oracle.root
        (claims.a.map Prod.snd) (claims.h.map Prod.snd) true = some (trial, parent, ws) from hbb'] at htv
    simp only [Option.bind_some] at htv
    rw [show firstBlockReplayR lrV2 (liftH G) jV2TowerTags Gf jV1OpeningTranscript 21 true claims
        (context (liftH G) jV1OpeningTranscript laterV2 parent) ws a.oracle.root h.oracle.root
        ⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩ = some b2 from hrep1'] at htv
    simp only [Option.bind_some] at htv
    rw [hSufChain.1] at htv
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at htv
    exact htv.symm
  subst hendV

  -- Combine the 5 modular stages in 5 crisp `rw` steps!
  have hbEncPure : firstEncodePure Gf ⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩ =
      some bEnc := firstEncodeR_eq_pure lrV2 (liftH G) jV2TowerTags Gf a.oracle.root h.oracle.root _ bEnc henc
  have htOuterKey : ((bindBlockOuterOps a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)).foldl
      (fun t x => t.absorb (liftH G) x.1 x.2) outer).key = JTrTag.stage.key := by
    rw [foldl_absorb_keyB]; exact htKey
  have hfirstKey : (firstStartT (liftH G) Gf (firstT0 (liftH G) jV1OpeningTranscript Gf
      (context (liftH G) jV1OpeningTranscript laterV2 parent)) a.oracle.root h.oracle.root tgt1
      (maskCubeSum logical.rowVars (source.u.take Gf.uWords))).key = JTrTag.blkOpen.key := by
    rw [firstStartT_key, firstT0_key]; rfl
  have htrEpsKey : trEps.key = JTrTag.blkOpen.key := by
    have h := congrArg Prod.snd hdrawEps'; dsimp only at h
    rw [← h, challengeFp2_keyB]; exact hfirstKey
  have hwrKey : stFold.tr.key = JTrTag.blkOpen.key := by
    have hmr1 := makeRounds_replayFold (liftH G) logical.rowVars _ eps logical.rowVars _ stFold words hmr
    exact (foldRounds_keyB (liftH G) words _ _ trEps _ _ _ stFold.tr _ hmr1).trans htrEpsKey
  have hcolsLen : cols.length = ps.length := by
    unfold guard at hpsLen
    split at hpsLen
    · rename_i hh; exact hh.symm
    · cases hpsLen
  have hbindW2Key : (stFold.tr.absorb (liftH G) (ascii "b6b-bind-w2-before-old-positions") odW2.root.toList).key =
      JTrTag.blkOpen.key := hwrKey
  have htChKey : tCh.key = JTrTag.blkOpen.key :=
    (chIdx_keyB (liftH G) Gf.a.checks Gf.a.domain _ ps tCh hch).trans hbindW2Key
  have ht3Key : (blockT3 (liftH G) tCh stFold.sum gens1).key = JTrTag.blkOpen.key := by
    rw [← blockT3Ops_foldl_eq, foldl_absorb_keyB]; exact htChKey
  have hb2Eq' := Option.some.inj hb2Eq
  have hb2Key : b2.tr.key = JTrTag.blkOpen.key ∧ b2.allowZero = true := by
    rw [← hb2Eq']
    exact ⟨(draws_keyB (liftH G) _ _ _ _ _ _ _ _ _ hdr1).trans ht3Key, rfl⟩
  have htrialKey : trial.key = JTrTag.stage.key := by
    have ht0 : trial = (((bindBlockOuterOps a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd)).foldl
        (fun t x => t.absorb (liftH G) x.1 x.2) outer).challengeFp2Vec (liftH G) blkTowerClaims).2 :=
      (congrArg Prod.snd hvecEq).symm
    rw [ht0]
    have hchKey : ∀ (m : ℕ) (t : Tr), (t.challengeFp2Vec (liftH G) m).2.key = t.key := by
      intro m; induction m with | zero => intro _; rfl | succ m ih => intro t; exact ih _
    exact (hchKey _ _).trans htOuterKey
  dsimp only at hcols
  dsimp only [jCfgV2] at hcb hgw1 hb2Eq'; dsimp only at hiw hsw
  have hprep : blkPrepTuple Gf logical a h claims ws =
      (source, (tgt1, ts1), coeff, maskCubeSum logical.rowVars (source.u.take Gf.uWords)) := by
    unfold blkPrepTuple; dsimp only
    rw [huw]; dsimp only [Option.getD]
    rw [hcb]; dsimp only [Option.getD]
    rw [hiw]
  unfold blockTowerFixedProg blockTowerFixedProgGen
  rw [PProg.run_andThen, blockTowerBindProg_run Lq hL20 a.oracle.root h.oracle.root _ _ outer G ws trial
    htKey (by simp [hva]) (by simp [hvh]) hvecEq]
  dsimp only
  rw [show blkPrepTuple (blockFirstGeometry jV1OpeningTranscript 21) (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) a h claims ws =
      (source, (tgt1, ts1), coeff, maskCubeSum logical.rowVars (source.u.take Gf.uWords)) from hprep]
  dsimp only
  rw [PProg.run_andThen, blockTowerPrepProg_run Lq hL20 Gf a.oracle.root h.oracle.root trial tgt1
    (maskCubeSum logical.rowVars (source.u.take Gf.uWords)) G parent eps trEps hpar0 hdrawEps']
  dsimp only
  rw [PProg.run_andThen, blockTowerFoldW2Prog_run Lq hL20 cs (.inr (.blkW2 k)) Gf logical source coeff tgt1
    (maskCubeSum logical.rowVars (source.u.take Gf.uWords)) eps trEps coins G words stFold w2Src odW2
    htrEpsKey hmr hsw rfl (by have : 8 * Gf.w2.lanes ≤ 1024 := (by decide +kernel); omega) hs2 hcomW2']
  dsimp only
  rw [PProg.run_andThen, blockTowerIdxDrawProg_run Lq hL20 Gf a h stFold odW2 G ps tCh cols gens1
    sc1 dtgt1 pairs1 tDr1 hwrKey (isPow2_two_powB 21) hch hcols hcolsLen hoc1 hdr1]
  dsimp only [blkMakeB2]
  rw [hgw1]; dsimp only [Option.getD]
  rw [hb2Eq']
  exact blockTowerEndProg_run Lq hL20 cs (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    rfl rfl rfl Gf ⟨w2Src, odW2⟩ b2 coins
    ⟨odW2.root, ⟨maskCubeSum logical.rowVars (source.u.take Gf.uWords), words⟩, cols⟩ trial G
    tail endSuf bEnc hb2Key.1 hb2Key.2 hs3 hs4 hsM hsuf hbEncPure htrialKey

/-! ### Stage schedules & `SliceSpecJ` lemmas (depth ≤ 4 each -> fast kernel check) -/

/-- Two-step dependent `.dep` prefix (`q2` may depend on the answer to `q1`). -/
theorem sliceSpecJ_dep2 {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {α : Type}
    {q1 : QB Lq} {q2 : Dig → QB Lq} {k : Dig → Dig → PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (hq1 : ∀ H, q1 ∈ depS H) (hq2 : ∀ H, q2 (H q1) ∈ depS H)
    (hk : ∀ d1 d2, SliceSpecJ Lq depS cs (k d1 d2) base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs (.dep q1 fun d1 => .dep (q2 d1) fun d2 => k d1 d2)
      base len nT nL nN stIn stOut trees sched pre post :=
  let h0 := hk zeroDig zeroDig
  { hptLen := fun d1 d2 => (hk d1 d2).hptLen
    hdepInD := fun H => ⟨hq1 H, hq2 H, (hk (H q1) (H (q2 (H q1)))).hdepInD H⟩
    hstep := h0.hstep
    hcntT := h0.hcntT
    hcntL := h0.hcntL
    hcntN := h0.hcntN
    hleaf_tree := h0.hleaf_tree
    hleaf_inj := h0.hleaf_inj
    hnode_bounds := h0.hnode_bounds
    hnode_disj := h0.hnode_disj
    htr_lt := h0.htr_lt
    htr_entry := h0.htr_entry
    htr_exit := h0.htr_exit
    htr_internal := h0.htr_internal
    hpt_match := fun H v j hp hlo hhi => (hk (H q1) (H (q2 (H q1)))).hpt_match H v j hp hlo hhi
    hpost := fun H v hp => (hk (H q1) (H (q2 (H q1)))).hpost H v hp }

private theorem keepFactB {α : Type} {Lq : ℕ} {depS : (QB Lq → Dig) → Set (QB Lq)}
    {cs : JFullSaltedCoins rJ tJ rB tB} {p : PProg (QB Lq) Dig α}
    {base len nT nL nN : ℕ} {stIn : JTrTag → TrChainState base} {stOut : JTrTag → TrChainState (base + len)}
    {trees : JTreeId → Prop} {sched : ℕ → RawPtSpecJ}
    {pre : (QB Lq → Dig) → (ℕ → Dig) → Prop} {post : (QB Lq → Dig) → (ℕ → Dig) → α → Prop}
    (P : (QB Lq → Dig) → (ℕ → Dig) → Prop)
    (h : SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched pre post) :
    SliceSpecJ Lq depS cs p base len nT nL nN stIn stOut trees sched
      (fun H v => P H v ∧ pre H v) (fun H v a => P H v ∧ post H v a) :=
  h.congr rfl le_rfl le_rfl le_rfl rfl (fun _ ht => ht) (fun _ _ hp => hp.2) (fun _ _ _ hp hr => ⟨hp.1, hr⟩)

def blockTowerBindSchedJ (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  spliceSchedJ (base + 4) (absVecSchedJ .stage base tipStage)
    (rawPtSpecToJ .stage jV2StageTag.node ∘ squeezeVecSched (base + 4) (base + 3))

def blockTowerPrepSchedJ (base : ℕ) : ℕ → RawPtSpecJ :=
  spliceSchedJ (base + 2) (fun j => if j = base then .absorbLast .blkOpen (base - 1) else .absorb .blkOpen (j - 1)) <|
  spliceSchedJ (base + 5) (fun j => if j = base + 2 then .absorbLast .blkOpen (base + 1) else .absorb .blkOpen (j - 1)) <|
  spliceSchedJ (base + 16) (fun j => if j = base + 5 then .absorbLast .blkOpen (base + 4) else .absorb .blkOpen (j - 1)) <|
  (rawPtSpecToJ .blkOpen jV2StageTag.node ∘ spliceSched (base + 17) (fun _ => .squeeze (base + 15)) (fun _ => .absorb 0))

def blockTowerFoldW2SchedJ (tid : JTreeId) (nFold base : ℕ) : ℕ → RawPtSpecJ :=
  spliceSchedJ (base + 2 * nFold) (foldSchedJ .blkOpen base (base - 1))
    (spliceSchedJ (base + 2 * nFold + treePtLen tid)
      (jMerkleSched tid (jV2TowerTags .w2).node (base + 2 * nFold)) (fun _ => .absorb .stage 0))

def blockTowerIdxDrawLen (checks : ℕ) : ℕ :=
  1 + (checks + 3) / 4 + (1 + 2 * checks) + (2 + 2 * checks)

def blockTowerIdxDrawSchedJ (checks base tipBlk : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + 1
  let b2 := b1 + (checks + 3) / 4
  let b3 := b2 + (1 + 2 * checks)
  spliceSchedJ b1 (fun _ => .absorb .blkOpen tipBlk) <|
  spliceSchedJ b2 (spliceSchedJ b2 (rawPtSpecToJ .blkOpen jV2StageTag.node ∘ squeezeVecSched b1 base) (fun _ => .absorb .stage 0)) <|
  spliceSchedJ b3 (absVecSchedJ .blkOpen b2 (b2 - 1)) <|
  drawsSchedJ .blkOpen b3 (b3 - 1)

def blockTowerEndSchedJ (tidW3 tidW4 tidMask : JTreeId) (base tipBlk tipStage : ℕ) : ℕ → RawPtSpecJ :=
  let b1 := base + suffixLen laterV2 tidW3 tidW4 tidMask
  spliceSchedJ b1
    (suffixSchedJ .blkOpen laterV2 tidW3 tidW4 tidMask base tipBlk)
    (absVecSchedJ .stage b1 tipStage)

def blockTowerSchedGen (tid2 tid3 tid4 tidM : JTreeId) (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  let G := blockFirstGeometry jV1OpeningTranscript 21
  let b1 := base + (4 + blkTowerClaims)
  let b2 := b1 + 17
  let b3 := b2 + (2 * G.k + treePtLen tid2)
  let b4 := b3 + blockTowerIdxDrawLen G.a.checks
  spliceSchedJ b1 (blockTowerBindSchedJ base tipStage) <|
  spliceSchedJ b2 (blockTowerPrepSchedJ b1) <|
  spliceSchedJ b3 (blockTowerFoldW2SchedJ tid2 G.k b2) <|
  spliceSchedJ b4 (blockTowerIdxDrawSchedJ G.a.checks b3 (b2 + 2 * G.k - 1)) <|
  blockTowerEndSchedJ tid3 tid4 tidM b4 (b4 - 1) (b1 - 1)

/-- Explicit schedule of `blockTowerFixedProg` for block `k`. -/
def blockTowerSchedJ (k : Fin blocks) (base tipStage : ℕ) : ℕ → RawPtSpecJ :=
  blockTowerSchedGen (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)) base tipStage

private theorem blockTowerBindSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (aRoot hRoot : Dig) (va vh : List Fp2) (outer : Tr) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    SliceSpecJ Lq depS cs (blockTowerBindProg Lq hL20 aRoot hRoot va vh outer)
      base (4 + blkTowerClaims) (4 + blkTowerClaims) 0 0 st
      (trStateUpd st .stage (trChainTip base (4 + blkTowerClaims) (by decide)))
      (fun _ => False) (blockTowerBindSchedJ base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v r => r.2.state = v (base + (4 + blkTowerClaims) - 1)) := by
  let b1 := base + 4
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base 4 (by decide))
  let stEnd : JTrTag → TrChainState (base + (4 + blkTowerClaims)) :=
    trStateUpd st .stage (trChainTip base (4 + blkTowerClaims) (by decide))
  have h10 := trAbsOpsSpecJ hL20 depS cs .stage (bindBlockOuterOps aRoot hRoot va vh)
    (bindBlockOuterOps_lab64 aRoot hRoot va vh) outer base st htip
  have h1 : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 .stage outer (bindBlockOuterOps aRoot hRoot va vh) (bindBlockOuterOps_lab64 aRoot hRoot va vh))
      base 4 4 0 0 st st1 (fun _ => False) (absVecSchedJ .stage base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip) (fun _ v t => t.state = v (base + 3)) :=
    h10.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .stage
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp [TrChainState.cast, trChainAfterVec, trChainTip, bindBlockOuterOps]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t _ ht => by simp only [trChainAfterVec, trChainTip, bindBlockOuterOps] at ht; exact ht.1)
  have htip1 : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .stage).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .stage).trTip = base + 3 := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  unfold blockTowerBindProg blockTowerBindSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h1 (fun tBind0 => ?_)
    (fun _ hf => False.elim hf) rfl le_rfl (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have h20 := trChallengeFp2VecSliceSpecJ (by omega) depS cs .stage blkTowerClaims tBind0 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h20
  exact h20.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .stage
      · subst htk; dsimp only [stEnd, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        have hne : blkTowerClaims ≠ 0 := by decide
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip, b1]
        omega
      · dsimp only [stEnd, trStateCast]
        apply TrChainState.ext <;> simp only [st1, TrChainState.cast, trStateUpd_ne _ htk])
    (fun _ h => h) (fun _ _ hp => hp)
    (fun _ _ r _ hr => by simp only [trChainAfterVec, trChainTip, blkTowerClaims, b1] at hr ⊢; exact hr.2)

private theorem blockTowerPrepSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (G : FirstGeo) (aRoot hRoot : Dig) (trial : Tr) (tgt sum : Fp2)
    (base : ℕ) (h1 : 1 ≤ base) (st : JTrTag → TrChainState base) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    SliceSpecJ Lq depS cs (blockTowerPrepProg Lq hL20 G aRoot hRoot trial tgt sum)
      base 17 17 0 0 st (trStateUpd st .blkOpen (trChainTip base 17 (by decide)))
      (fun _ => False) (blockTowerPrepSchedJ base)
      (fun _ v => trial.state = v (base - 1))
      (fun _ v r => r.2.state = v (base + 16)) := by
  intro depS
  let b1 := base + 2
  let b2 := b1 + 3
  let b3 := b2 + 11
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .blkOpen (trChainTip base 2 (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .blkOpen (trChainTip b1 3 (by decide))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .blkOpen (trChainTip b2 11 (by decide))
  let stEnd : JTrTag → TrChainState (base + 17) := trStateUpd st .blkOpen (trChainTip base 17 (by decide))
  unfold blockTowerPrepProg blockTowerPrepSchedJ
  refine sliceSpecJ_dep2
    (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])))
    (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList])))
    fun d2 d3 => ?_
  have hge0 : (st .blkOpen).hasTip = true → (st .blkOpen).trTip ≤ base - 1 := fun hh => by
    have := (st .blkOpen).htip_lt hh; omega
  have h3 := trAbsOpsFromLastSpecJ hL20 depS cs .blkOpen ⟨d3, 0, some jV1OpeningTranscript⟩
    (ascii "b6b-outer-state") trial.state.toList [(ascii "b6b-outer-counter", le64 trial.counter)]
    (bindBlockAnchorOps_lab64 trial.state trial.counter) base (base - 1) (by omega)
    st hge0 (fun _ v => trial.state = v (base - 1)) (fun _ v hs => by
      have hfit : 48 + (ascii "b6b-outer-state").length + trial.state.toList.length ≤ Lq := by
        have : (ascii "b6b-outer-state").length = 15 := by decide +kernel
        rw [List.Vector.toList_length]; omega
      have hfb := fitBytes_eq Lq (ascii "b6b-outer-state") trial.state.toList hfit
      have hq : ((JTrTag.blkOpen.key, ⟨absorbMsg d3 (ascii "b6b-outer-state") (fitBytes Lq _ trial.state.toList),
          fitBytes_fit Lq hL20 d3 _ trial.state.toList (by decide +kernel)⟩) : QB Lq) =
        (JTrTag.blkOpen.key, ⟨absorbMsg d3 (ascii "b6b-outer-state") trial.state.toList,
          by rw [absorbMsg_length_eq]; exact hfit⟩) := Prod.ext rfl (Subtype.ext (by dsimp only; rw [hfb]))
      rw [hq, qLastDig_absorb_dig, hs])
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h3 (fun tAnc => ?_)
    (fun _ hf => False.elim hf) (show 2 + 15 = 17 by rfl) (show 2 + 15 ≤ 17 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  refine sliceSpecJ_dep (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList]))) fun d4 => ?_
  have hge1 : (st1 .blkOpen).hasTip = true → (st1 .blkOpen).trTip ≤ base + 1 := fun _ => by
    dsimp only [st1]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h4 := trAbsOpsFromLastSpecJ hL20 depS cs .blkOpen ⟨d4, 0, some jV1OpeningTranscript⟩
    (ascii "b6b-tower-parent") tAnc.state.toList
    [(ascii "b6b-tower-w3-geometry", laterV2.w3.bytes), (ascii "b6b-tower-w4-geometry", laterV2.w4.bytes)]
    (contextTailOps_lab64 laterV2 tAnc.state) b1 (base + 1) (by omega)
    st1 hge1 (fun _ v => tAnc.state = v (base + 1)) (fun _ v hs => by
      have hfit : 48 + (ascii "b6b-tower-parent").length + tAnc.state.toList.length ≤ Lq := by
        have : (ascii "b6b-tower-parent").length = 16 := by decide +kernel
        rw [List.Vector.toList_length]; omega
      have hfb := fitBytes_eq Lq (ascii "b6b-tower-parent") tAnc.state.toList hfit
      have hq : ((JTrTag.blkOpen.key, ⟨absorbMsg d4 (ascii "b6b-tower-parent") (fitBytes Lq _ tAnc.state.toList),
          fitBytes_fit Lq hL20 d4 _ tAnc.state.toList (by decide +kernel)⟩) : QB Lq) =
        (JTrTag.blkOpen.key, ⟨absorbMsg d4 (ascii "b6b-tower-parent") tAnc.state.toList,
          by rw [absorbMsg_length_eq]; exact hfit⟩) := Prod.ext rfl (Subtype.ext (by dsimp only; rw [hfb]))
      rw [hq, qLastDig_absorb_dig, hs])
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by dsimp only [b1]; simp only [List.length_cons, List.length_nil]) stEnd) h4 (fun tCtx => ?_)
    (fun _ hf => False.elim hf) (show 3 + 12 = 15 by rfl) (show 3 + 12 ≤ 15 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => by simpa [b1] using hp.2.1) (fun _ _ _ _ hr => hr)
  refine sliceSpecJ_dep (fun H => Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [jDepList]))) fun d5 => ?_
  have hge2 : (st2 .blkOpen).hasTip = true → (st2 .blkOpen).trTip ≤ base + 4 := fun _ => by
    dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h5 := trAbsOpsFromLastSpecJ hL20 depS cs .blkOpen ⟨d5, 0, some jV1OpeningTranscript⟩
    (ascii "b6b-native-rung-parent") tCtx.state.toList
    (firstBlkHeadOps G tCtx.state aRoot hRoot tgt sum).tail
    (firstBlkHeadOps_lab64 G tCtx.state aRoot hRoot tgt sum) b2 (base + 4) (by omega)
    st2 hge2 (fun _ v => tCtx.state = v (base + 4)) (fun _ v hs => by
      have hfit : 48 + (ascii "b6b-native-rung-parent").length + tCtx.state.toList.length ≤ Lq := by
        have : (ascii "b6b-native-rung-parent").length = 22 := by decide +kernel
        rw [List.Vector.toList_length]; omega
      have hfb := fitBytes_eq Lq (ascii "b6b-native-rung-parent") tCtx.state.toList hfit
      have hq : ((JTrTag.blkOpen.key, ⟨absorbMsg d5 (ascii "b6b-native-rung-parent") (fitBytes Lq _ tCtx.state.toList),
          fitBytes_fit Lq hL20 d5 _ tCtx.state.toList (by decide +kernel)⟩) : QB Lq) =
        (JTrTag.blkOpen.key, ⟨absorbMsg d5 (ascii "b6b-native-rung-parent") tCtx.state.toList,
          by rw [absorbMsg_length_eq]; exact hfit⟩) := Prod.ext rfl (Subtype.ext (by dsimp only; rw [hfb]))
      rw [hq, qLastDig_absorb_dig, hs])
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by dsimp only [b2, b1, firstBlkHeadOps]; simp only [List.tail_cons, List.length_cons, List.length_nil]) stEnd) h5 (fun tStart => ?_)
    (fun _ hf => False.elim hf) (show 11 + 1 = 12 by rfl) (show 11 + 1 ≤ 12 by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => by simpa [b2, b1] using hp.2.1) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .blkOpen).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have hnoPos3 : (st3 .blkOpen).afterPosTag = false := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .blkOpen).trTip = base + 15 := by dsimp only [st3]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h60 := trChallengeFp2SliceSpecJ (by omega) depS cs .blkOpen tStart b3 st3 htip3 hnoPos3
  rw [htip3_val] at h60
  exact h60.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      by_cases htk : tk' = .blkOpen
      · subst htk; dsimp only [stEnd, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
        apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip, b3]; omega
      · dsimp only [stEnd, trStateCast]
        apply TrChainState.ext <;> simp only [st3, st2, st1, TrChainState.cast, trStateUpd_ne _ htk])
    (fun _ h => h) (fun _ _ hp => by simpa [b3, b2, b1, firstBlkHeadOps] using hp.2.1)
    (fun _ _ r _ hr => by simpa [b3] using hr.2.2)

private theorem blockTowerFoldW2SpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (G : FirstGeo) (hw2r : G.w2.role = .w2) (logical : Shp) (hpos : 0 < logical.rowVars)
    (source : SourceRows) (coeff : List Fp2) (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins)
    (base : ℕ) (st : JTrTag → TrChainState base)
    (htip : (st .blkOpen).hasTip = true) (htipVal : (st .blkOpen).trTip = base - 1) :
    let len := 2 * logical.rowVars + treePtLen tid
    let stEnd : JTrTag → TrChainState (base + len) :=
      trStateCast (by omega) (trStateKeep (treePtLen tid)
        (trStateUpd st .blkOpen (trChainTip base (2 * logical.rowVars) (by omega))))
    SliceSpecJ Lq depS cs (blockTowerFoldW2Prog Lq hL20 cs tid G logical source coeff tgt sum eps trEps coins)
      base len (2 * logical.rowVars) (2 ^ jTreeDepth tid) (2 ^ jTreeDepth tid - 1)
      st stEnd (fun t => t = tid)
      (blockTowerFoldW2SchedJ tid logical.rowVars base)
      (fun _ v => trEps.state = v (base - 1))
      (fun _ v res => res.1.2.tr.state = v (base + 2 * logical.rowVars - 1)) := by
  intro len stEnd
  let b1 := base + 2 * logical.rowVars
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .blkOpen (trChainTip base (2 * logical.rowVars) (by omega))
  let init : RoundState := ⟨[], sum.add (eps.mul tgt), trEps, padded logical coeff, padded logical source.data,
    source.pads ++ List.replicate ((2 ^ logical.rowVars - logical.rows) * logical.pads) Fp2.zero⟩
  have h70 := foldRoundsSpecJ hL20 depS cs .blkOpen logical.rowVars (source.u.take G.uWords) eps logical.rowVars init base st htip
  rw [htipVal] at h70
  have h7 : SliceSpecJ Lq depS cs
      (foldRoundsFixedProg Lq hL20 .blkOpen logical.rowVars (source.u.take G.uWords) eps logical.rowVars init)
      base (2 * logical.rowVars) (2 * logical.rowVars) 0 0 st st1 (fun _ => False)
      (foldSchedJ .blkOpen base (base - 1))
      (fun _ v => trEps.state = v (base - 1)) (fun _ v res => res.2.tr.state = v (b1 - 1)) :=
    h70.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .blkOpen
        · subst htk; dsimp only [st1, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          have hne : 2 * logical.rowVars ≠ 0 := by omega
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip]
        · dsimp only [st1, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ res _ hres => by
        have hne : 2 * logical.rowVars ≠ 0 := by omega
        simp only [trChainAfterVec, dite_eq_right hne, trChainTip] at hres; exact hres)
  unfold blockTowerFoldW2Prog blockTowerFoldW2SchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h7 (fun rFold => ?_)
    (fun _ hf => False.elim hf) rfl
    (show 2 * logical.rowVars + 0 ≤ 2 * logical.rowVars by omega)
    (show 0 + 2 ^ jTreeDepth tid ≤ 2 ^ jTreeDepth tid by omega)
    (show 0 + (2 ^ jTreeDepth tid - 1) ≤ 2 ^ jTreeDepth tid - 1 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  let w2Src : SourceRows := (switchPack logical G.w2 rFold.2 source.u coins.firstSwitch).getD ⟨[], [], []⟩
  have h80 := commitTowerTreeSliceSpecJ hL20 depS cs tid G.w2 G.w2.maskWords w2Src
    coins.firstSwitch.salts b1 st1 (fun _ v => rFold.2.tr.state = v (b1 - 1))
  rw [hw2r] at h80
  have h8 : SliceSpecJ Lq depS cs
      (commitTowerTreeFixedProg Lq hL20 cs tid G.w2 G.w2.maskWords w2Src coins.firstSwitch.salts)
      b1 (treePtLen tid) 0 (2 ^ jTreeDepth tid) (2 ^ jTreeDepth tid - 1)
      st1 (trStateKeep (treePtLen tid) st1) (fun t => t = tid)
      (spliceSchedJ (b1 + treePtLen tid)
        (jMerkleSched tid (jV2TowerTags .w2).node b1) (fun _ => .absorb .stage 0))
      (fun _ v => rFold.2.tr.state = v (b1 - 1)) (fun _ v _ => rFold.2.tr.state = v (b1 - 1)) :=
    h80.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by dsimp only [trStateCast, trStateKeep]; apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ ht => ht) (fun _ _ hp => hp) (fun _ _ _ hp _ => hp)
  refine sliceSpecJ_congrSched (SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len; omega) stEnd) h8 (fun odW2 =>
    retSliceSpecJ (rFold, w2Src, odW2) (b1 + treePtLen tid)
      (trStateKeep (treePtLen tid) st1)
      (fun _ v => rFold.2.tr.state = v (b1 - 1)) (fun _ v res => res.1.2.tr.state = v (b1 - 1))
      (fun _ _ hr => hr) (fun _ => .absorb .stage 0))
    (fun _ _ hf => False.elim hf)
    (show treePtLen tid + 0 = treePtLen tid by omega)
    (show 0 + 0 ≤ 0 by omega)
    (show 2 ^ jTreeDepth tid + 0 ≤ 2 ^ jTreeDepth tid by omega)
    (show (2 ^ jTreeDepth tid - 1) + 0 ≤ 2 ^ jTreeDepth tid - 1 by omega)
    (fun tk' => by
      dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast, st1]
      exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact h; exact False.elim h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by
      unfold spliceSchedJ; rw [ite_eq_left (by omega), ite_eq_left (by omega)])

private theorem blockTowerIdxDrawSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (G : FirstGeo) (hchk : 0 < G.a.checks) (a h : Committed) (stFold : RoundState) (odW2 : OracleData)
    (base : ℕ) (st : JTrTag → TrChainState base) (htip : (st .blkOpen).hasTip = true) :
    let len := blockTowerIdxDrawLen G.a.checks
    SliceSpecJ Lq depS cs (blockTowerIdxDrawProg Lq hL20 G a h stFold odW2)
      base len len 0 0 st
      (trStateUpd st .blkOpen (trChainTip base len (by unfold len blockTowerIdxDrawLen; omega)))
      (fun _ => False) (blockTowerIdxDrawSchedJ G.a.checks base (st .blkOpen).trTip)
      (fun _ v => stFold.tr.state = v (st .blkOpen).trTip)
      (fun _ v r => r.2.2.2.2.state = v (base + len - 1)) := by
  intro len
  let b1 := base + 1
  let b2 := b1 + (G.a.checks + 3) / 4
  let b3 := b2 + (1 + 2 * G.a.checks)
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .blkOpen (trChainTip base 1 Nat.zero_lt_one)
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .blkOpen (trChainTip b1 ((G.a.checks + 3) / 4) (by omega))
  let st3 : JTrTag → TrChainState b3 := trStateUpd st2 .blkOpen (trChainTip b2 (1 + 2 * G.a.checks) (by omega))
  let stEnd : JTrTag → TrChainState (base + len) :=
    trStateUpd st .blkOpen (trChainTip base len (by unfold len blockTowerIdxDrawLen; omega))
  have h9 := trAbsorbSliceSpecJ hL20 depS cs .blkOpen stFold.tr
    (ascii "b6b-bind-w2-before-old-positions") (by decide +kernel) odW2.root.toList base st htip
  unfold blockTowerIdxDrawProg blockTowerIdxDrawSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len blockTowerIdxDrawLen; omega) stEnd) h9 (fun tW2 => ?_)
    (fun _ hf => False.elim hf)
    (show 1 + ((G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) = len by unfold len blockTowerIdxDrawLen; omega)
    (show 1 + ((G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) ≤ len by unfold len blockTowerIdxDrawLen; omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip1 : (st1 .blkOpen).hasTip = true := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have hnoPos1 : (st1 .blkOpen).afterPosTag = false := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have htip1_val : (st1 .blkOpen).trTip = base := by dsimp only [st1]; rw [trStateUpd_self]; rfl
  have h100 := chIdxFixedSliceSpecJ (by omega) depS cs .blkOpen G.a.checks G.a.domain tW2 b1 st1 htip1 hnoPos1
  rw [htip1_val] at h100
  have h10 : SliceSpecJ Lq depS cs (chIdxFixedProg Lq (by omega) .blkOpen G.a.checks G.a.domain tW2)
      b1 ((G.a.checks + 3) / 4) ((G.a.checks + 3) / 4) 0 0 st1 st2 (fun _ => False)
      (spliceSchedJ b2 (rawPtSpecToJ .blkOpen jV2StageTag.node ∘ squeezeVecSched b1 base) (fun _ => .absorb .stage 0))
      (fun _ v => tW2.state = v base) (fun _ v r => r.2.state = v (b2 - 1)) :=
    h100.congr rfl le_rfl le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .blkOpen
        · subst htk; dsimp only [st2, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          have hne : (G.a.checks + 3) / 4 ≠ 0 := by omega
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, dite_eq_right hne, trChainTip]
        · dsimp only [st2, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ r _ hr => by
        have hne : (G.a.checks + 3) / 4 ≠ 0 := by omega
        simp only [trChainAfterVec, dite_eq_right hne, trChainTip] at hr; exact hr.2)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len blockTowerIdxDrawLen; omega) stEnd) h10 (fun rIdx => ?_)
    (fun _ hf => False.elim hf)
    (show (G.a.checks + 3) / 4 + ((1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) = (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) by omega)
    (show (G.a.checks + 3) / 4 + ((1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) ≤ (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp.2.1) (fun _ _ _ _ hr => hr)
  have htip2 : (st2 .blkOpen).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .blkOpen).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  let cols := (rIdx.1.mapM fun position => do
    let ac ← ProverCommit.opening a.oracle position
    let hc ← ProverCommit.opening h.oracle position
    some (⟨position, ac, hc⟩ : OldCol)).getD []
  let gens := ((List.zip rIdx.1 cols).mapM fun x =>
    (srcCol ((List.range (G.a.rows + G.h.rows)).map (eqW stFold.point)) (G.a.rows + G.h.rows)
      (x.2.a.words ++ x.2.h.words)).map fun fu => (x.1, fu.1, fu.2)).getD []
  let t3Ops := padAbsOps (1 + 2 * G.a.checks) (blockT3Ops stFold.sum gens)
  have ht3Len : t3Ops.length = 1 + 2 * G.a.checks := padAbsOps_length _ _
  have h110 := trAbsOpsSpecJ hL20 depS cs .blkOpen t3Ops (padAbsOps_lab64 (blockT3Ops_lab64 stFold.sum gens))
    rIdx.2 b2 st2 htip2
  rw [htip2_val] at h110
  have h11 : SliceSpecJ Lq depS cs
      (trAbsOpsFixedProg Lq hL20 .blkOpen rIdx.2 t3Ops (padAbsOps_lab64 (blockT3Ops_lab64 stFold.sum gens)))
      b2 (1 + 2 * G.a.checks) (1 + 2 * G.a.checks) 0 0 st2 st3 (fun _ => False)
      (absVecSchedJ .blkOpen b2 (b2 - 1))
      (fun _ v => rIdx.2.state = v (b2 - 1)) (fun _ v t3 => t3.state = v (b3 - 1)) :=
    h110.congr ht3Len (by rw [ht3Len]) le_rfl le_rfl
      (funext fun tk' => by
        by_cases htk : tk' = .blkOpen
        · subst htk; dsimp only [st3, trStateCast]; rw [trStateUpd_self, trStateUpd_self]
          apply TrChainState.ext <;> simp only [TrChainState.cast, trChainAfterVec, trChainTip]
          · simp [ht3Len]
          · simp [ht3Len]
          · simp [ht3Len]
        · dsimp only [st3, trStateCast]; rw [trStateUpd_ne _ htk, trStateUpd_ne _ htk]
          apply TrChainState.ext <;> simp [TrChainState.cast])
      (fun _ h => h) (fun _ _ hp => hp)
      (fun _ _ t3 _ ht3 => by
        have hne : t3Ops.length ≠ 0 := by rw [ht3Len]; omega
        simp only [trChainAfterVec, dite_eq_right hne, ht3Len, trChainTip] at ht3; exact ht3.1)
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by unfold len blockTowerIdxDrawLen; omega) stEnd) h11 (fun t3 => ?_)
    (fun _ hf => False.elim hf)
    (show (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) = (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) by rfl)
    (show (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) ≤ (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) by omega)
    (show 0 + 0 ≤ 0 by omega) (show 0 + 0 ≤ 0 by omega) (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have htip3 : (st3 .blkOpen).hasTip = true := by dsimp only [st3]; rw [trStateUpd_self]; rfl
  have htip3_val : (st3 .blkOpen).trTip = b3 - 1 := by dsimp only [st3]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have h120 := drawsSpecJ hL20 depS cs .blkOpen G.a.checks t3 (ascii "b6b-w2-bat-weights") (by decide +kernel)
    stFold.sum gens b3 st3 htip3
  rw [htip3_val] at h120
  refine sliceSpecJ_congrSched (h120.seq (fun rDr =>
    retSliceSpecJ (cols, rDr) (b3 + (2 + 2 * G.a.checks))
      (trStateUpd st3 .blkOpen (trChainTip b3 (2 + 2 * G.a.checks) (by omega)))
      (fun _ v => rDr.2.2.2.state = v (b3 + 1 + 2 * G.a.checks))
      (fun _ v res => res.2.2.2.2.state = v (base + len - 1))
      (fun _ v hr => by
        rw [show base + len - 1 = b3 + 1 + 2 * G.a.checks by unfold len blockTowerIdxDrawLen; omega]
        exact hr))
    (fun _ hf => False.elim hf) (by omega) (by omega) le_rfl le_rfl
    (fun tk' => by
      by_cases htk : tk' = .blkOpen
      · subst htk; dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self, trStateUpd_self]
        refine ⟨rfl, ?_, rfl⟩; simp only [trChainTip, len, blockTowerIdxDrawLen, b3, b2, b1]; omega
      · simp only [stEnd, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ htk]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by unfold spliceSchedJ; rw [ite_eq_left (by omega)])

private theorem blockTowerEndSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (depS : (QB Lq → Dig) → Set (QB Lq)) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (h34 : tidW3 ≠ tidW4) (h3M : tidW3 ≠ tidMask) (h4M : tidW4 ≠ tidMask)
    (G : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : FirstRungP) (trial : Tr) (base : ℕ) (st : JTrTag → TrChainState base)
    (htipB : (st .blkOpen).hasTip = true) (htipS : (st .stage).hasTip = true) :
    let sLen := suffixLen laterV2 tidW3 tidW4 tidMask
    let len := sLen + 2
    let stEnd : JTrTag → TrChainState (base + len) := fun tk =>
      match tk with
      | .stage => trChainTip base len (by omega)
      | .blkOpen =>
        let s := trChainTip base sLen (by unfold sLen suffixLen laterRungLen laterRungTrLen; omega)
        ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; omega, s.afterPosTag, s.hpos⟩
      | .jointOpen => ⟨(st .jointOpen).hasTip, (st .jointOpen).trTip,
          fun hh => by have := (st .jointOpen).htip_lt hh; omega, (st .jointOpen).afterPosTag, (st .jointOpen).hpos⟩
    SliceSpecJ Lq depS cs (blockTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask G w2 b2 coins firstP trial)
      base len (suffixTrLen laterV2 + 2)
      (suffixLeafLen tidW3 tidW4 tidMask)
      (suffixNodeLen tidW3 tidW4 tidMask)
      st stEnd
      (fun t => t = tidW3 ∨ t = tidW4 ∨ t = tidMask)
      (blockTowerEndSchedJ tidW3 tidW4 tidMask base (st .blkOpen).trTip (st .stage).trTip)
      (fun _ v => trial.state = v (st .stage).trTip ∧ b2.tr.state = v (st .blkOpen).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) := by
  intro sLen len stEnd
  let b1 := base + sLen
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .blkOpen (trChainTip base sLen (by unfold sLen suffixLen laterRungLen laterRungTrLen; omega))
  have h130 := suffixSliceSpecJ hL20 depS cs .blkOpen 21 laterV2
    tidW3 tidW4 tidMask w2 b2 coins h34 h3M h4M base st htipB
  have h13 := keepFactB (fun _ v => trial.state = v (st .stage).trTip) h130
  unfold blockTowerEndProg blockTowerEndSchedJ
  refine SliceSpecJ.seq (stOut₂ := trStateCast (by omega) stEnd) h13 (fun rSuf => ?_)
    (fun _ _ hf => False.elim hf) rfl le_rfl
    (show suffixLeafLen tidW3 tidW4 tidMask + 0 ≤ suffixLeafLen tidW3 tidW4 tidMask by omega)
    (show suffixNodeLen tidW3 tidW4 tidMask + 0 ≤ suffixNodeLen tidW3 tidW4 tidMask by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact h; exact False.elim h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  have hne : JTrTag.stage ≠ JTrTag.blkOpen := by decide
  have htip1S : (st1 .stage).hasTip = true := by dsimp only [st1]; rw [trStateUpd_ne _ hne]; exact htipS
  have htip1S_val : (st1 .stage).trTip = (st .stage).trTip := by dsimp only [st1]; rw [trStateUpd_ne _ hne]
  have h14 := trAbsOpsSpecJ hL20 depS cs .stage (absorbTermOps rSuf.2) (absorbTermOps_lab64 rSuf.2)
    trial b1 st1 htip1S
  rw [htip1S_val] at h14
  refine sliceSpecJ_congrSched (h14.seq (fun endTr =>
    retSliceSpecJ (let bEnc := (firstEncodePure G firstP).getD []; (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++ encodeSuffix rSuf.1, endTr))
      (b1 + 2) (trStateUpd st1 .stage (trChainAfterVec b1 (st1 .stage) 2))
      (fun _ v => endTr.state = v (trChainAfterVec b1 (st1 .stage) 2).trTip ∧ endTr.counter = trial.counter ∧
        (absorbTermOps rSuf.2 ≠ [] → endTr.key = JTrTag.stage.key))
      (fun _ v res => res.2.state = v (base + len - 1))
      (fun _ _ hr => by
        have ht : (trChainAfterVec b1 (st1 .stage) 2).trTip = base + len - 1 := by
          rw [trChainAfterVec, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]; simp only [trChainTip, b1, len]; omega
        rw [ht] at hr; exact hr.1))
    (fun _ hf => False.elim hf) (by rfl) (by simp only [absorbTermOps, List.length_cons, List.length_nil]; omega) le_rfl le_rfl
    (fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_self]
        refine ⟨by simp [trChainAfterVec, trChainTip], ?_, by simp [trChainAfterVec, trChainTip]⟩
        rw [trChainAfterVec, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]; simp only [trChainTip, b1, len]; omega
      | blkOpen =>
        dsimp only [stEnd, trStateCast, trStateKeep, TrChainState.cast]; rw [trStateUpd_ne _ (by decide)]
        dsimp only [st1]; rw [trStateUpd_self]; exact ⟨rfl, rfl, rfl⟩
      | jointOpen =>
        have hne1 : JTrTag.jointOpen ≠ JTrTag.stage := by decide
        have hne2 : JTrTag.jointOpen ≠ JTrTag.blkOpen := by decide
        simp only [stEnd, st1, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_ne _ hne1, trStateUpd_ne _ hne2]
        exact ⟨trivial, trivial, trivial⟩)
    (fun _ h => by rcases h with h | h <;> exact h) (fun _ _ hp => hp.1) (fun _ _ _ _ hr => hr))
    (fun j _ hhi => by
      unfold spliceSchedJ
      rw [ite_eq_left (by simp only [absorbTermOps, List.length_cons, List.length_nil]; omega)])

private theorem blockTowerSliceSpecJ_gen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (tid2 tid3 tid4 tidM : JTreeId)
    (h23 : tid2 ≠ tid3) (h24 : tid2 ≠ tid4) (h2M : tid2 ≠ tidM)
    (h34 : tid3 ≠ tid4) (h3M : tid3 ≠ tidM) (h4M : tid4 ≠ tidM)
    (a h : Committed) (claims : BlockSrc) (outer : Tr) (coins : TowerCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let sufOff := blkTowerFirstTrLen + treePtLen tid2
    let len := sufOff + suffixLen laterV2 tid3 tid4 tidM + 2
    let stEnd : JTrTag → TrChainState (base + len) :=
      fun tk =>
        match tk with
        | .stage => trChainTip base len (by unfold len sufOff blkTowerFirstTrLen blkTowerClaims; omega)
        | .blkOpen => trChainTip base (sufOff + suffixLen laterV2 tid3 tid4 tidM)
            (by unfold sufOff blkTowerFirstTrLen blkTowerClaims; omega)
            |> fun s => ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; unfold len; omega, s.afterPosTag, s.hpos⟩
        | .jointOpen => ⟨(st .jointOpen).hasTip, (st .jointOpen).trTip,
            fun hh => by have := (st .jointOpen).htip_lt hh; omega, (st .jointOpen).afterPosTag, (st .jointOpen).hpos⟩
    SliceSpecJ Lq depS cs (blockTowerFixedProgGen Lq hL20 cs tid2 tid3 tid4 tidM a h claims outer coins)
      base len blkTowerTrLen
      (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM)
      ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM)
      st stEnd
      (fun t => t = tid2 ∨ t = tid3 ∨ t = tid4 ∨ t = tidM)
      (blockTowerSchedGen tid2 tid3 tid4 tidM base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) := by
  intro depS sufOff len stEnd
  let G := blockFirstGeometry jV1OpeningTranscript 21
  let logical := unionShape G
  have hGchk : G.a.checks = shpAV2.checks := rfl
  have hlogK : logical.rowVars = G.k := rfl
  let l5 := suffixLen laterV2 tid3 tid4 tidM + 2
  let l4 := blockTowerIdxDrawLen G.a.checks + l5
  let l3 := (2 * G.k + treePtLen tid2) + l4
  let l2 := 17 + l3
  let b1 := base + (4 + blkTowerClaims)
  let b2 := b1 + 17
  let b3 := b2 + (2 * G.k + treePtLen tid2)
  let b4 := b3 + blockTowerIdxDrawLen G.a.checks
  let st1 : JTrTag → TrChainState b1 := trStateUpd st .stage (trChainTip base (4 + blkTowerClaims) (by decide))
  let st2 : JTrTag → TrChainState b2 := trStateUpd st1 .blkOpen (trChainTip b1 17 (by decide))
  let st3 : JTrTag → TrChainState b3 :=
    trStateCast (by omega) (trStateKeep (treePtLen tid2)
      (trStateUpd st2 .blkOpen (trChainTip b2 (2 * G.k) (by dsimp only [G]; unfold blockFirstGeometry; decide +kernel))))
  let st4 : JTrTag → TrChainState b4 :=
    trStateUpd st3 .blkOpen (trChainTip b3 (blockTowerIdxDrawLen G.a.checks) (by unfold blockTowerIdxDrawLen; omega))
  unfold blockTowerFixedProgGen blockTowerSchedGen
  -- Stage 1: bindBlock
  have hS1 := blockTowerBindSpecJ hL20 depS cs a.oracle.root h.oracle.root
    (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer base st htip
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff blkTowerFirstTrLen blkTowerClaims l2 l3 l4 l5 blockTowerIdxDrawLen; rw [hGchk]; dsimp only [G]; omega) stEnd)
    hS1 (fun rWs => ?_) (fun _ hf => False.elim hf)
    (show (4 + blkTowerClaims) + l2 = len by
      unfold len sufOff blkTowerFirstTrLen blkTowerClaims l2 l3 l4 l5 blockTowerIdxDrawLen; rw [hGchk]; dsimp only [G]; omega)
    (show (4 + blkTowerClaims) + (17 + 2 * G.k + blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2)) ≤ blkTowerTrLen by
      unfold blkTowerTrLen blkTowerFirstTrLen blkTowerClaims blockTowerIdxDrawLen; rw [hGchk]; dsimp only [G]; omega)
    (show 0 + (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM) ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM) ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  -- Stage 2: prep (`q2..q5` + anchor/context/head/`eps`)
  have hS20 := blockTowerPrepSpecJ hL20 domain shape hdom hsh cs G a.oracle.root h.oracle.root rWs.2
    (blkPrepTuple G logical a h claims rWs.1).2.1.1 (blkPrepTuple G logical a h claims rWs.1).2.2.2 b1 (by omega) st1
  have hS2 := keepFactB (fun _ v => rWs.2.state = v (b1 - 1)) hS20
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff blkTowerFirstTrLen blkTowerClaims l3 l4 l5 blockTowerIdxDrawLen; rw [hGchk]; dsimp only [G]; omega) stEnd)
    hS2 (fun rEps => ?_) (fun _ hf => False.elim hf)
    (show 17 + l3 = l2 by rfl)
    (show 17 + (2 * G.k + blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2)) ≤
      17 + 2 * G.k + blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2) by omega)
    (show 0 + (2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM) ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + ((2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM) ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => ⟨hp, hp⟩) (fun _ _ _ _ hr => hr)
  -- Stage 3: fold + W2 tree
  have htip2 : (st2 .blkOpen).hasTip = true := by dsimp only [st2]; rw [trStateUpd_self]; rfl
  have htip2_val : (st2 .blkOpen).trTip = b2 - 1 := by dsimp only [st2]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have hS30 := blockTowerFoldW2SpecJ hL20 depS cs tid2 G rfl logical (by decide +kernel)
    (blkPrepTuple G logical a h claims rWs.1).1 (blkPrepTuple G logical a h claims rWs.1).2.2.1
    (blkPrepTuple G logical a h claims rWs.1).2.1.1 (blkPrepTuple G logical a h claims rWs.1).2.2.2
    rEps.1 rEps.2 coins b2 st2 htip2 htip2_val
  have hS3 := keepFactB (fun _ v => rWs.2.state = v (b1 - 1)) hS30
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff blkTowerFirstTrLen blkTowerClaims l4 l5 blockTowerIdxDrawLen; rw [hGchk]; omega) stEnd)
    (trees₂ := fun t => t = tid3 ∨ t = tid4 ∨ t = tidM)
    hS3 (fun rFW => ?_)
    (fun t h1 h2 => by rcases h2 with h | h | h <;> rw [h1] at h; exact h23 h; exact h24 h; exact h2M h)
    (show (2 * logical.rowVars + treePtLen tid2) + l4 = l3 by rw [hlogK])
    (show 2 * logical.rowVars + (blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2)) ≤
      2 * G.k + blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2) by rw [hlogK]; omega)
    (show 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM ≤ 2 ^ jTreeDepth tid2 + suffixLeafLen tid3 tid4 tidM by omega)
    (show (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM ≤ (2 ^ jTreeDepth tid2 - 1) + suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun t h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))
    (fun _ _ hp => ⟨hp.1, by rw [show b2 - 1 = b1 + 16 by omega]; exact hp.2⟩) (fun _ _ _ _ hr => hr)
  -- Stage 4: bindW2 + chIdx + blockT3 + draws
  have htip3 : (st3 .blkOpen).hasTip = true := by
    simp only [st3, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self]; rfl
  have htip3_val : (st3 .blkOpen).trTip = b2 + 2 * G.k - 1 := by
    simp only [st3, trStateCast, trStateKeep, TrChainState.cast, trStateUpd_self, trChainTip]
  have hS40 := blockTowerIdxDrawSpecJ hL20 depS cs G (by decide +kernel) a h rFW.1.2 rFW.2.2 b3 st3 htip3
  rw [htip3_val] at hS40
  have hS4 := keepFactB (fun _ v => rWs.2.state = v (b1 - 1)) hS40
  refine SliceSpecJ.seq
    (stOut₂ := trStateCast (by unfold len sufOff blkTowerFirstTrLen blkTowerClaims l5 blockTowerIdxDrawLen; rw [hGchk]; omega) stEnd)
    hS4 (fun rID => ?_) (fun _ hf => False.elim hf)
    (show blockTowerIdxDrawLen G.a.checks + l5 = l4 by rfl)
    (show blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2) ≤
      blockTowerIdxDrawLen G.a.checks + (suffixTrLen laterV2 + 2) by omega)
    (show 0 + suffixLeafLen tid3 tid4 tidM ≤ suffixLeafLen tid3 tid4 tidM by omega)
    (show 0 + suffixNodeLen tid3 tid4 tidM ≤ suffixNodeLen tid3 tid4 tidM by omega)
    (fun _ => by dsimp only [trStateCast, TrChainState.cast]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
    (fun _ _ hp => hp) (fun _ _ _ _ hr => hr)
  -- Stage 5: suffix + absorbTerminal
  have htip4B : (st4 .blkOpen).hasTip = true := by dsimp only [st4]; rw [trStateUpd_self]; rfl
  have htip4B_val : (st4 .blkOpen).trTip = b4 - 1 := by dsimp only [st4]; rw [trStateUpd_self]; simp only [trChainTip]; omega
  have hneSB : JTrTag.stage ≠ JTrTag.blkOpen := by decide
  have htip4S : (st4 .stage).hasTip = true := by
    simp only [st4, st3, st2, st1, trStateCast, trStateKeep, trStateUpd_ne _ hneSB, trStateUpd_self]; rfl
  have htip4S_val : (st4 .stage).trTip = b1 - 1 := by
    simp only [st4, st3, st2, trStateCast, trStateKeep, trStateUpd_ne _ hneSB, TrChainState.cast]
    simp only [st1, trStateUpd_self, trChainTip]; omega
  have hS50 := blockTowerEndSpecJ hL20 depS cs tid3 tid4 tidM h34 h3M h4M
    G ⟨rFW.2.1, rFW.2.2⟩ (blkMakeB2 G (blkPrepTuple G logical a h claims rWs.1).2.1.2 rFW.1.2.point rEps.1 rID.2) coins
    ⟨rFW.2.2.root, ⟨(blkPrepTuple G logical a h claims rWs.1).2.2.2, rFW.1.1⟩, rID.1⟩ rWs.2 b4 st4 htip4B htip4S
  rw [htip4B_val, htip4S_val] at hS50
  exact hS50.congr rfl le_rfl le_rfl le_rfl
    (funext fun tk' => by
      cases tk' with
      | stage =>
        dsimp only [stEnd, trStateCast]; apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        unfold b4 b3 b2 b1 len sufOff blkTowerFirstTrLen blkTowerClaims blockTowerIdxDrawLen
        rw [hGchk]; dsimp only [G]; omega
      | blkOpen =>
        dsimp only [stEnd, trStateCast]; apply TrChainState.ext <;> simp only [TrChainState.cast, trChainTip]
        unfold b4 b3 b2 b1 sufOff blkTowerFirstTrLen blkTowerClaims blockTowerIdxDrawLen
        rw [hGchk]; dsimp only [G]; omega
      | jointOpen =>
        have hne1 : JTrTag.jointOpen ≠ JTrTag.stage := by decide
        have hne2 : JTrTag.jointOpen ≠ JTrTag.blkOpen := by decide
        apply TrChainState.ext <;>
          simp only [stEnd, st4, st3, st2, st1, trStateCast, trStateKeep, TrChainState.cast,
            trStateUpd_ne _ hne1, trStateUpd_ne _ hne2])
    (fun _ h => h)
    (fun _ _ hp => hp)
    (fun _ v _ _ hr => by
      rw [show base + len - 1 = b4 + (suffixLen laterV2 tid3 tid4 tidM + 2) - 1 by
        unfold b4 b3 b2 b1 len sufOff blkTowerFirstTrLen blkTowerClaims blockTowerIdxDrawLen
        rw [hGchk]; dsimp only [G]; omega]
      exact hr)

theorem blockTowerSliceSpecJ {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (domain shape : List UInt8)
    (hdom : (startMsg domain).length ≤ Lq) (hsh : 48 + abLabShape.length + shape.length ≤ Lq)
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) (a h : Committed) (claims : BlockSrc)
    (outer : Tr) (coins : TowerCoins) (base : ℕ)
    (st : JTrTag → TrChainState base) (htip : (st .stage).hasTip = true) :
    let depS : (QB Lq → Dig) → Set (QB Lq) := fun H => (jDepFinset hL20 domain shape hdom hsh H : Set (QB Lq))
    let len := blkTowerLen k
    let stEnd : JTrTag → TrChainState (base + len) :=
      fun tk =>
        match tk with
        | .stage => trChainTip base len (by unfold len blkTowerLen blkTowerSuffixOff blkTowerFirstTrLen blkTowerClaims; omega)
        | .blkOpen => trChainTip base (blkTowerSuffixOff k + suffixLen laterV2 (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k)))
            (by unfold blkTowerSuffixOff blkTowerFirstTrLen blkTowerClaims; omega)
            |> fun s => ⟨s.hasTip, s.trTip, fun hh => by have := s.htip_lt hh; unfold len blkTowerLen; omega, s.afterPosTag, s.hpos⟩
        | .jointOpen => ⟨(st .jointOpen).hasTip, (st .jointOpen).trTip,
            fun hh => by have := (st .jointOpen).htip_lt hh; omega, (st .jointOpen).afterPosTag, (st .jointOpen).hpos⟩
    SliceSpecJ Lq depS cs (blockTowerFixedProg Lq hL20 cs k a h claims outer coins)
      base len blkTowerTrLen (blkTowerLeafLen k) (blkTowerNodeLen k) st stEnd
      (fun t => t = .inr (.blkW2 k) ∨ t = .inr (.blkW3 k) ∨ t = .inr (.blkW4 k) ∨ t = .inr (.blkBaseMask k))
      (blockTowerSchedJ k base (st .stage).trTip)
      (fun _ v => outer.state = v (st .stage).trTip)
      (fun _ v res => res.2.state = v (base + len - 1)) :=
  blockTowerSliceSpecJ_gen hL20 domain shape hdom hsh cs
    (.inr (.blkW2 k)) (.inr (.blkW3 k)) (.inr (.blkW4 k)) (.inr (.blkBaseMask k))
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
    a h claims outer coins base st htip

end BlockAndJointTower

/-! ## 2. Owned Non-Vacuity Fixture & Discriminating Failure Controls -/

section NonVac

theorem b1TowerBlk_fixture :
    blkTowerClaims = 156 ∧ blkTowerFirstTrLen = 1364 ∧ blkTowerClaims ≠ blkTowerFirstTrLen := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = blkTowerClaims
  honestAccepts n := n = 156 ∧ n ≠ blkTowerFirstTrLen

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨blkTowerClaims, rfl, b1TowerBlk_fixture.1, b1TowerBlk_fixture.2.2⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk
