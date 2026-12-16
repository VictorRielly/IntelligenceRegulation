/-
Route (b1), D110: structural `.res` shape-independence theorems for all Profile J v2 tower
commitments and fixed-schedule tower programs (`commitTowerTreeFixedProg`, `laterRungFixedProg`,
`baseLineFixedProg`, `suffixFixedProg`, `blockTowerFixedProgGen`, `jointTowerFixedProgGen`).

Proves that at any fixed answer vector `v : ℕ → Dig`:
* Every tower commitment `OracleData` has `rows.length = s.lanes`, canonical column words
  (`vget_encodeCoeffRow_lt`), and Merkle tree anchored at `levelsOfV v s.codeLog base`;
* `switchPack` succeeds on every well-shaped fold round output and preserves `SourceWell`;
* Every block tower produces `towBytes` with exact pure-`v` byte length `blkTowerBytesLen`
  (always positive) and exact output transcript counter & key;
* Every joint tower produces `towBytes` of constant byte length `jointWireLen shield3bOutJointGeo`
  and exact output transcript counter & key.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1PackRes
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTowerInputK

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding scProveFixedProg_ptLen
  trChallengeFp2VecKeyed_res trChallengeFp2Keyed_res trSqueezeVecKeyed_res trAbsorbVecsFixed_res
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Shp Trans LaterGeo JointGeo FirstGeo Col Opened LaterP BaseCol BaseP LaterTail FoldP
  FirstRungP OldCol BlockSrc SiteJ Batch canon padded towerMagic jointMagic jointWireLen)
open ZK60.J.Blk (laterV2)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverCommit (SourceRows OracleData SwitchCoins physicalRows
  sourceRowsOk sourceRowsOkWith encodeCoeffRow switchPack)
open ZK60.Lib.SegmentRun.JHonest.ProverFold (RoundState maskCubeSum)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed BaseCoins TowerCoins encodeSuffix encodeJointTower)
open ZK60.Lib.SegmentRun.JHonest.ProverBlockTower (unionShape unionWitness)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo jOutColumnsLimit)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK (AllCanon carryLen SwitchCoinsOk BaseCoinsOk TowerCoinsOk)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins JTreeId jTreeDepth)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV1OpeningTranscript jV2TowerTags)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix hiding nonVacuitySpec nonVacuity sliceSpecJ_congrSched
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerBlk hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerJnt hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity

open private vget wantMask extRows rowSlice lanes data_lane_count read_canon encoded_canon from ZK60Formal.Lib.SegmentRun.JHonest.ProverCommit
open private openAt encBody encFold encLater encBase from ZK60Formal.Lib.SegmentRun.JHonest.ProverTower
open private wellSized geometry plainRecord foldBytes from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire
open private packCandidate sortedUnique from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private jntPrepTuple jntMakeB2 from ZK60Formal.Lib.SegmentRun.JPrivacy.B1TowerJnt

/-! ## 1. Tower Commitment Well-Formedness and `PProg.PtLen` Lemmas -/

section TowerRes

private theorem ptLen_andThen_ret' {Q D α β : Type} {p : PProg Q D α} {f : α → β} {n : ℕ}
    (hp : p.PtLen n) : (p.andThen fun a => .ret (f a)).PtLen n :=
  (Nat.add_zero n) ▸ PProg.PtLen.andThen hp fun _ => rfl

theorem vget_encodeCoeffRow_lt (s : Shp) (m p : List Fp) (j : ℕ) :
    (vget (encodeCoeffRow s m p) j).v < P64 := by
  have hc : (vget (encodeCoeffRow s m p) j).Canon := read_canon _ (encoded_canon s m p) j
  have hp : P64.toNat = gP := by decide
  exact UInt64.lt_iff_toNat_lt.mpr (hp.symm ▸ hc)

private theorem trAbsOpsFixedProg_pad_ptLen {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag)
    (n : ℕ) (t : Tr) (ops : List (List UInt8 × List UInt8))
    (hlab : ∀ p ∈ padAbsOps n ops, p.1.length ≤ 64) :
    (trAbsOpsFixedProg Lq hL20 tk t (padAbsOps n ops) hlab).PtLen n := by
  have h := trAbsOpsFixedProg_ptLen Lq hL20 tk t (padAbsOps n ops) hlab
  rwa [padAbsOps_length n ops] at h

theorem physicalRows_length (s : Shp) (uWords : ℕ) (src : SourceRows) :
    (physicalRows s uWords src).length = s.lanes := by
  have hdc := data_lane_count s src
  unfold ProverCommit.physicalRows
  split <;> simp only [List.length_append, lanes, ite_true, List.length_cons, List.length_nil, Nat.zero_add] <;> try rw [hdc]
  all_goals cases hs : s.role <;> simp_all [wantMask, extRows, Shp.lanes] <;> omega

/-- Well-formed committed tower oracle anchored at `levelsOfV v s.codeLog base`. -/
structure OracleWell (s : Shp) (od : OracleData) (v : ℕ → Dig) (base : ℕ) : Prop where
  shape : od.shape = s
  rowsLen : od.rows.length = s.lanes
  tree : od.tree = merkleLevelsToArrays (levelsOfV v s.codeLog base)
  wordsLt : ∀ row ∈ od.rows, ∀ j, (vget row j).v < P64

/-- Well-formed tower `SourceRows` (lengths + canonicality, matching `sourceRowsOkWith`). -/
structure SourceWell (s : Shp) (uWords : ℕ) (src : SourceRows) : Prop where
  dataLen : src.data.length = s.rows * s.width
  padsLen : src.pads.length = s.rows * s.pads
  uLen : src.u.length = if wantMask s then uWords + s.pads else 0
  dataCan : AllCanon src.data
  padsCan : AllCanon src.pads
  uCan : AllCanon src.u

theorem sourceWell_of_ok {s : Shp} {uWords : ℕ} {src : SourceRows} (h : sourceRowsOkWith s uWords src = true) :
    SourceWell s uWords src := by
  unfold sourceRowsOkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append] at h
  obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, hd, hp, hu⟩, _⟩, hcan⟩, _⟩ := h
  exact ⟨hd, hp, hu, fun x hx => hcan x (Or.inl (Or.inl hx)),
    fun x hx => hcan x (Or.inl (Or.inr hx)), fun x hx => hcan x (Or.inr hx)⟩

section TowerPtLen
variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

theorem chIdxFixedProg_ptLen (Lq : ℕ) (h47 : 47 ≤ Lq) (tk : JTrTag) (n bound : ℕ) (t : Tr) :
    (chIdxFixedProg Lq h47 tk n bound t).PtLen ((n + 3) / 4) :=
  ptLen_andThen_ret' (trSqueezeVecKeyed_ptLen Lq h47 tk.key ((n + 3) / 4) t)

theorem drawsFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (tk : JTrTag) (n : ℕ)
    (t : Tr) (label : List UInt8) (hlab : label.length ≤ 64) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (drawsFixedProg Lq hL20 tk n t label hlab target gens).PtLen (2 + 2 * n) := by
  unfold drawsFixedProg
  rw [show 2 + 2 * n = 1 + (1 + 2 * n) by omega]
  exact PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 tk.key t label hlab _) fun t1 =>
    ptLen_andThen_ret' (trChallengeFp2VecKeyed_ptLen Lq (by omega) tk.key (1 + 2 * n) t1)

theorem commitTowerTreeFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (uW : ℕ) (src : SourceRows) (salts : ℕ → Dig) :
    (commitTowerTreeFixedProg Lq hL20 cs tid s uW src salts).PtLen (treePtLen tid) := by
  unfold commitTowerTreeFixedProg treePtLen
  exact ptLen_andThen_ret' (saltedMerkleFixedProg_ptLen Lq (by omega) (jV2TowerTags s.role) (jTreeDepth tid) _ _ _)

theorem commitTowerTreeFixedProg_res_well (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (s : Shp) (hD : s.codeLog = jTreeDepth tid) (uW : ℕ) (src : SourceRows) (salts : ℕ → Dig)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    OracleWell s ((commitTowerTreeFixedProg Lq hL20 cs tid s uW src salts).res H v base) v base := by
  rw [commitTowerTreeFixedProg_res]
  refine ⟨rfl, by rw [List.length_map, physicalRows_length], by rw [hD], fun row hrow j => ?_⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
  exact vget_encodeCoeffRow_lt s r.1 r.2 j

theorem laterRungFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (data : Committed) (batch : Batch) (coins : SwitchCoins) :
    (laterRungFixedProg Lq hL20 cs tk nttLog T tidNxt data batch coins).PtLen (laterRungLen T tidNxt) := by
  unfold laterRungFixedProg laterRungLen laterRungTrLen
  rw [show 5 + 1 + 2 * T.src.rowVars + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks) +
      (2 + 2 * T.src.checks) + treePtLen tidNxt =
      5 + (1 + (2 * T.src.rowVars + (treePtLen tidNxt + (1 + ((T.src.checks + 3) / 4 +
        ((1 + 2 * T.src.checks) + (2 + 2 * T.src.checks))))))) by omega]
  exact PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _) fun _ =>
    PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _) fun _ =>
      PProg.PtLen.andThen (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _) fun _ =>
        PProg.PtLen.andThen (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidNxt T.nxt T.nxt.maskWords _ _) fun _ =>
          PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 tk.key _ _ _ _) fun _ =>
            PProg.PtLen.andThen (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain _) fun _ =>
              PProg.PtLen.andThen (trAbsOpsFixedProg_pad_ptLen hL20 tk (1 + 2 * T.src.checks) _ _ _) fun _ =>
                ptLen_andThen_ret' (drawsFixedProg_ptLen Lq hL20 tk T.src.checks _ _ _ _ _)

theorem baseLineFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (s : Shp) (tidMask : JTreeId) (data : Committed) (batch : Batch) (coins : BaseCoins) :
    (baseLineFixedProg Lq hL20 cs tk s tidMask data batch coins).PtLen (baseLineLen s tidMask) := by
  unfold baseLineFixedProg baseLineLen baseLineTrLen
  rw [show treePtLen tidMask + (7 + (s.checks + 3) / 4) = treePtLen tidMask + (4 + (1 + (2 + (s.checks + 3) / 4))) by omega]
  exact PProg.PtLen.andThen (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidMask _ _ _ _) fun _ =>
    PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _) fun _ =>
      PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _) fun _ =>
        PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 tk _ _ _) fun _ =>
          ptLen_andThen_ret' (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain _)

theorem suffixFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId)
    (w2 : Committed) (b2 : Batch) (coins : TowerCoins) :
    (suffixFixedProg Lq hL20 cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).PtLen (suffixLen G tidW3 tidW4 tidMask) := by
  unfold suffixFixedProg suffixLen
  rw [Nat.add_assoc]
  exact PProg.PtLen.andThen (laterRungFixedProg_ptLen Lq hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2 b2 coins.secondSwitch) fun _ =>
    PProg.PtLen.andThen (laterRungFixedProg_ptLen Lq hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 _ _ coins.thirdSwitch) fun _ =>
      ptLen_andThen_ret' (baseLineFixedProg_ptLen Lq hL20 cs tk G.w4 tidMask _ _ coins.base)

theorem blockTowerBindProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (aRoot hRoot : Dig) (va vh : List Fp2) (outer : Tr) :
    (blockTowerBindProg Lq hL20 aRoot hRoot va vh outer).PtLen (4 + blkTowerClaims) :=
  PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .stage outer _ _) fun _ =>
    trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key blkTowerClaims _

theorem blockTowerPrepProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (aRoot hRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) :
    (blockTowerPrepProg Lq hL20 G aRoot hRoot trial tgt sum).PtLen (2 + 3 + 11 + 1) := by
  unfold blockTowerPrepProg
  intro _ _
  rw [show 2 + 3 + 11 + 1 = 2 + (3 + (11 + 1)) by omega]
  exact PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ _ _) fun _ =>
    fun _ => PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ _ _) fun _ =>
      fun _ => PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .blkOpen _ _ _) fun _ =>
        trChallengeFp2Keyed_ptLen Lq (by omega) JTrTag.blkOpen.key _

theorem blockTowerFoldW2Prog_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (G : FirstGeo) (logical : Shp) (source : SourceRows) (coeff : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) :
    (blockTowerFoldW2Prog Lq hL20 cs tid G logical source coeff tgt sum eps trEps coins).PtLen
      (2 * logical.rowVars + treePtLen tid) :=
  PProg.PtLen.andThen (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen logical.rowVars _ eps logical.rowVars _) fun _ =>
    ptLen_andThen_ret' (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid G.w2 G.w2.maskWords _ _)

theorem blockTowerIdxDrawProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (G : FirstGeo) (a h : Committed)
    (stFold : RoundState) (odW2 : OracleData) :
    (blockTowerIdxDrawProg Lq hL20 G a h stFold odW2).PtLen
      (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks)) := by
  unfold blockTowerIdxDrawProg
  rw [show 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks) =
      1 + ((G.a.checks + 3) / 4 + ((1 + 2 * G.a.checks) + (2 + 2 * G.a.checks))) by omega]
  exact PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key stFold.tr _ _ _) fun _ =>
    PProg.PtLen.andThen (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain _) fun _ =>
      PProg.PtLen.andThen (trAbsOpsFixedProg_pad_ptLen hL20 .blkOpen (1 + 2 * G.a.checks) _ _ _) fun _ =>
        ptLen_andThen_ret' (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks _ _ _ _ _)

theorem blockTowerEndProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (G : FirstGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : FirstRungP) (trial : Tr) :
    (blockTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask G w2 b2 coins firstP trial).PtLen
      (suffixLen laterV2 tidW3 tidW4 tidMask + 2) :=
  PProg.PtLen.andThen (suffixFixedProg_ptLen Lq hL20 cs .blkOpen 21 laterV2 tidW3 tidW4 tidMask w2 b2 coins) fun _ =>
    ptLen_andThen_ret' (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)

theorem jointTowerBindProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (srcRoot : Dig) (claims : List SiteJ) (outer : Tr) :
    (jointTowerBindProg Lq hL20 srcRoot claims outer).PtLen (jointOuterAbsLen + sites) :=
  PProg.PtLen.andThen (trAbsOpsFixedProg_pad_ptLen hL20 .stage jointOuterAbsLen outer _ _) fun _ =>
    trChallengeFp2VecKeyed_ptLen Lq (by omega) JTrTag.stage.key sites _

theorem jointTowerPrepProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo) (srcRoot : Dig)
    (trial : Tr) (tgt sum : Fp2) :
    (jointTowerPrepProg Lq hL20 g srcRoot trial tgt sum).PtLen (9 + 1) := by
  unfold jointTowerPrepProg
  intro _ _
  exact PProg.PtLen.andThen (trAbsOpsFixedProg_ptLen Lq hL20 .jointOpen _ _ _) fun _ =>
    trChallengeFp2Keyed_ptLen Lq (by omega) JTrTag.jointOpen.key _

theorem jointTowerFoldW2Prog_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid : JTreeId) (g : JointGeo) (source : Committed) (coeff uTake : List Fp2)
    (tgt sum eps : Fp2) (trEps : Tr) (coins : TowerCoins) :
    (jointTowerFoldW2Prog Lq hL20 cs tid g source coeff uTake tgt sum eps trEps coins).PtLen
      (2 * g.src.rowVars + treePtLen tid) :=
  PProg.PtLen.andThen (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars uTake eps g.src.rowVars _) fun _ =>
    ptLen_andThen_ret' (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid g.later.w2 g.later.w2.maskWords _ _)

theorem jointTowerIdxDrawProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (g : JointGeo)
    (source : Committed) (stFold : RoundState) (odW2 : OracleData) :
    (jointTowerIdxDrawProg Lq hL20 g source stFold odW2).PtLen (jointTowerIdxDrawLen g.src.checks) := by
  unfold jointTowerIdxDrawProg jointTowerIdxDrawLen
  rw [show 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks) + (2 + 2 * g.src.checks) =
      1 + ((g.src.checks + 3) / 4 + ((1 + 2 * g.src.checks) + (2 + 2 * g.src.checks))) by omega]
  exact PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key stFold.tr _ _ _) fun _ =>
    PProg.PtLen.andThen (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain _) fun _ =>
      PProg.PtLen.andThen (trAbsOpsFixedProg_pad_ptLen hL20 .jointOpen (1 + 2 * g.src.checks) _ _ _) fun _ =>
        ptLen_andThen_ret' (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks _ _ _ _ _)

theorem jointTowerEndProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tidW3 tidW4 tidMask : JTreeId) (g : JointGeo) (w2 : Committed) (b2 : Batch) (coins : TowerCoins)
    (firstP : LaterP) (trial : Tr) :
    (jointTowerEndProg Lq hL20 cs tidW3 tidW4 tidMask g w2 b2 coins firstP trial).PtLen
      (suffixLen g.later tidW3 tidW4 tidMask + 2) :=
  PProg.PtLen.andThen (suffixFixedProg_ptLen Lq hL20 cs .jointOpen 21 g.later tidW3 tidW4 tidMask w2 b2 coins) fun _ =>
    ptLen_andThen_ret' (trAbsOpsFixedProg_ptLen Lq hL20 .stage trial _ _)

end TowerPtLen

/-! ## 2. Opening, `switchPack`, Suffix, Block Tower, and Joint Tower `.res` Shapes -/

theorem decodeChIdx_lt (d n : ℕ) (ds : List Dig) : ∀ x ∈ decodeChIdx (2 ^ d) n ds, x < 2 ^ d := by
  intro x hx
  unfold decodeChIdx at hx
  have hm := List.mem_of_mem_take hx
  obtain ⟨dig, _, hmem⟩ := List.mem_flatMap.mp hm
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem openAt_levelsOfV {s : Shp} {src : SourceRows} {od : OracleData} {v : ℕ → Dig} {base : ℕ}
    (hod : OracleWell s od v base) (pos : List ℕ) (hpos : ∀ p ∈ pos, p < 2 ^ s.codeLog) :
    ∃ cols : List Opened,
      openAt ⟨src, od⟩ pos = some cols ∧
      cols.length = pos.length ∧
      cols.map Opened.pos = pos ∧
      ∀ o ∈ cols, o.pos < 2 ^ s.codeLog ∧ o.col.words.length = s.lanes ∧ o.col.path.length = s.codeLog ∧
        ∀ w ∈ o.col.words, w.v < P64 := by
  induction pos with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    have hp : p < 2 ^ s.codeLog := hpos p List.mem_cons_self
    cases od with | mk shp root rows salts tree =>
    have hshp : shp = s := hod.shape
    have hrl : rows.length = s.lanes := hod.rowsLen
    have htr : tree = merkleLevelsToArrays (levelsOfV v s.codeLog base) := hod.tree
    have hwlt : ∀ row ∈ rows, ∀ j, (vget row j).v < P64 := hod.wordsLt
    subst hshp; subst htr
    obtain ⟨path, hplen, hopen⟩ := proverCommit_opening_levelsOfV shp root rows salts v base p hp
    obtain ⟨colsR, hrest, hrlen, hrmap, hrall⟩ := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p, ⟨rows.map (fun row => vget row p), salts p, path⟩⟩ :: colsR, ?_, by simp [hrlen], by simp [hrmap], ?_⟩
    · unfold openAt at hrest ⊢
      simp only [List.mapM_cons, hopen, Option.map_some, Bind.bind, Option.bind_some, hrest, Pure.pure]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hm
      · refine ⟨hp, by rw [List.length_map, hrl], hplen, fun w hw => ?_⟩
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw
        exact hwlt row hrow p
      · exact hrall o hm

theorem pairOpen_levelsOfV {α : Type} (mk : ℕ → Col → Col → α) (getPos : α → ℕ) (hget : ∀ p c1 c2, getPos (mk p c1 c2) = p)
    {s₁ s₂ : Shp} {od₁ od₂ : OracleData} {v : ℕ → Dig} {b₁ b₂ : ℕ}
    (hod₁ : OracleWell s₁ od₁ v b₁) (hod₂ : OracleWell s₂ od₂ v b₂)
    (pos : List ℕ) (hpos₁ : ∀ p ∈ pos, p < 2 ^ s₁.codeLog) (hpos₂ : ∀ p ∈ pos, p < 2 ^ s₂.codeLog) :
    ∃ cols : List α,
      (pos.mapM fun p => do
        let c₁ ← ProverCommit.opening od₁ p
        let c₂ ← ProverCommit.opening od₂ p
        some (mk p c₁ c₂)) = some cols ∧
      cols.length = pos.length ∧
      cols.map getPos = pos ∧
      ∀ o ∈ cols, ∃ p c₁ c₂, o = mk p c₁ c₂ ∧ p < 2 ^ s₁.codeLog ∧ p < 2 ^ s₂.codeLog ∧
        c₁.words.length = s₁.lanes ∧ c₁.path.length = s₁.codeLog ∧ (∀ w ∈ c₁.words, w.v < P64) ∧
        c₂.words.length = s₂.lanes ∧ c₂.path.length = s₂.codeLog ∧ (∀ w ∈ c₂.words, w.v < P64) := by
  induction pos with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    have hp₁ := hpos₁ p List.mem_cons_self
    have hp₂ := hpos₂ p List.mem_cons_self
    cases od₁ with | mk shp₁ rt₁ rs₁ sa₁ tr₁ =>
    cases od₂ with | mk shp₂ rt₂ rs₂ sa₂ tr₂ =>
    have hshp₁ : shp₁ = s₁ := hod₁.shape; have hrl₁ : rs₁.length = s₁.lanes := hod₁.rowsLen
    have htr₁ : tr₁ = merkleLevelsToArrays (levelsOfV v s₁.codeLog b₁) := hod₁.tree
    have hw₁ : ∀ row ∈ rs₁, ∀ j, (vget row j).v < P64 := hod₁.wordsLt
    have hshp₂ : shp₂ = s₂ := hod₂.shape; have hrl₂ : rs₂.length = s₂.lanes := hod₂.rowsLen
    have htr₂ : tr₂ = merkleLevelsToArrays (levelsOfV v s₂.codeLog b₂) := hod₂.tree
    have hw₂ : ∀ row ∈ rs₂, ∀ j, (vget row j).v < P64 := hod₂.wordsLt
    subst hshp₁; subst htr₁; subst hshp₂; subst htr₂
    obtain ⟨pa₁, hpl₁, hop₁⟩ := proverCommit_opening_levelsOfV shp₁ rt₁ rs₁ sa₁ v b₁ p hp₁
    obtain ⟨pa₂, hpl₂, hop₂⟩ := proverCommit_opening_levelsOfV shp₂ rt₂ rs₂ sa₂ v b₂ p hp₂
    obtain ⟨colsR, hrest, hrlen, hrmap, hrall⟩ := ih
      (fun q hq => hpos₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hpos₂ q (List.mem_cons_of_mem _ hq))
    refine ⟨mk p ⟨rs₁.map (fun r => vget r p), sa₁ p, pa₁⟩ ⟨rs₂.map (fun r => vget r p), sa₂ p, pa₂⟩ :: colsR,
      ?_, by simp [hrlen], by simp [hget, hrmap], ?_⟩
    · rw [List.mapM_cons, hrest]
      simp only [Bind.bind, hop₁, hop₂, Option.bind_some, Pure.pure]
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | hm
      · refine ⟨p, _, _, rfl, hp₁, hp₂, by rw [List.length_map, hrl₁], hpl₁, ?_, by rw [List.length_map, hrl₂], hpl₂, ?_⟩
        · intro w hw; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw; exact hw₁ r hr p
        · intro w hw; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw; exact hw₂ r hr p
      · exact hrall o hm

/-- Pure geometric admissibility of a tower switch `old → next` (decidable constant check). -/
def SwitchGeomOk (old next : Shp) : Prop :=
  old.rowVars ≠ 0 ∧ old.rows ≤ 2 ^ old.rowVars ∧
  carryLen old ≤ next.rows * next.width ∧ (next.rows - 1) * next.width < carryLen old ∧
  next.width ≥ 2 ∧ next.rows > 0 ∧ next.checks > 0 ∧ next.checks ≤ next.pads ∧
  next.pads ≤ next.width ∧ next.codeLog ≤ 32 ∧ next.width + next.pads + 2 ≤ next.domain ∧
  isPow2 next.width = true ∧ extRows next = true

theorem switchPack_ok_of_fold {old next : Shp} {fold : RoundState} {oldU : List Fp2} {coins : SwitchCoins}
    (hg : SwitchGeomOk old next)
    (hfd : fold.data.length = old.width) (hfp : fold.pads.length = old.pads)
    (hfdC : AllCanon fold.data) (hfpC : AllCanon fold.pads)
    (huL : oldU.length = old.maskWords + old.pads) (huC : AllCanon oldU)
    (hco : SwitchCoinsOk old next (if wantMask next then next.maskWords + next.pads else 0) coins) :
    ∃ nxtSrc : SourceRows,
      switchPack old next fold oldU coins = some nxtSrc ∧
      SourceWell next next.maskWords nxtSrc := by
  rcases hg with ⟨_, _, hcle, hclt, hw2, hr0, hc0, hcp, hpw, hcl32, hdom, hpow, hext⟩
  rcases hco with ⟨hunL, hfpL, hfuL, hunC, hfpC', hfuC⟩
  have hcarryLen : (fold.data ++ fold.pads ++ oldU).length = carryLen old := by
    unfold carryLen; simp only [List.length_append, hfd, hfp, huL]
  let row : SourceRows := ⟨(fold.data ++ fold.pads ++ oldU) ++ coins.unusedWords, coins.freshPads, coins.freshU⟩
  have hrowD : row.data.length = next.rows * next.width := by
    simp only [row, List.length_append, hcarryLen, hunL]
  have hcanAll : (row.data ++ row.pads ++ row.u).all canon = true := by
    apply List.all_eq_true.mpr
    intro x hx
    simp only [row, List.mem_append] at hx
    rcases hx with (((((h | h) | h) | h) | h) | h)
    · exact hfdC x h
    · exact hfpC x h
    · exact huC x h
    · exact hunC x h
    · exact hfpC' x h
    · exact hfuC x h
  have hok : sourceRowsOk next row = true := by
    unfold sourceRowsOk sourceRowsOkWith
    simp only [row, Bool.and_eq_true, decide_eq_true_eq, hext, Bool.true_or, hpow, hcanAll, hrowD, hfpL, hfuL,
      hw2, hr0, hc0, hcp, hpw, hcl32, hdom, and_self]
  refine ⟨row, ?_, sourceWell_of_ok hok⟩
  unfold switchPack
  simp only [Bind.bind, guard, hfd, hfp, huL, hcarryLen, hcle, hclt, hok, and_self, ↓reduceIte,
    Option.pure_def, Option.bind_some, row]

theorem fold_padded_lens {s : Shp} {src : SourceRows}
    (hd : src.data.length = s.rows * s.width) (hp : src.pads.length = s.rows * s.pads)
    (hle : s.rows ≤ 2 ^ s.rowVars) :
    (padded s src.data).length / 2 ^ s.rowVars = s.width ∧
    (src.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero).length / 2 ^ s.rowVars = s.pads := by
  have hpos : 0 < 2 ^ s.rowVars := Nat.two_pow_pos s.rowVars
  have h1 : (padded s src.data).length = 2 ^ s.rowVars * s.width := by
    unfold padded
    rw [List.length_append, List.length_replicate, hd]
    have : s.rows * s.width ≤ 2 ^ s.rowVars * s.width := Nat.mul_le_mul_right s.width hle
    omega
  have h2 : (src.pads ++ List.replicate ((2 ^ s.rowVars - s.rows) * s.pads) Fp2.zero).length = 2 ^ s.rowVars * s.pads := by
    rw [List.length_append, List.length_replicate, hp, Nat.sub_mul]
    have : s.rows * s.pads ≤ 2 ^ s.rowVars * s.pads := Nat.mul_le_mul_right s.pads hle
    omega
  rw [h1, h2, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
  exact ⟨rfl, rfl⟩

section TowerResProofs
variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Exact `.res` shape theorem for `laterRungFixedProg`. -/
theorem laterRungFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (T : Trans) (tidNxt : JTreeId)
    (hNxtD : T.nxt.codeLog = jTreeDepth tidNxt) (hSrc64 : T.src.codeLog ≤ 64)
    (hWM : wantMask T.src = true) (hG : SwitchGeomOk T.src T.nxt)
    (data : Committed) (hSrcW : SourceWell T.src T.src.maskWords data.source)
    (bSrc : ℕ) (batch : Batch) (coins : SwitchCoins)
    (hCo : SwitchCoinsOk T.src T.nxt (if wantMask T.nxt then T.nxt.maskWords + T.nxt.pads else 0) coins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hDataOd : OracleWell T.src data.oracle v bSrc) :
    let res := (laterRungFixedProg Lq hL20 cs tk nttLog T tidNxt data batch coins).res H v base
    LaterShape T.src res.1 ∧
    SourceWell T.nxt T.nxt.maskWords res.2.1.source ∧
    OracleWell T.nxt res.2.1.oracle v (base + laterRungTreeOff T) ∧
    res.2.2.tr.counter = batch.tr.counter + 1 + UInt64.ofNat T.src.rowVars +
      UInt64.ofNat ((T.src.checks + 3) / 4) + UInt64.ofNat (1 + 2 * T.src.checks) := by
  unfold laterRungFixedProg
  rw [PProg.res_andThen H v _ _ 5 base (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 tk H v batch.tr _ _ base]
  rw [PProg.res_andThen H v _ _ 1 (base + 5) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _)]
  rw [trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + 5)]
  rw [PProg.res_andThen H v _ _ (2 * T.src.rowVars) (base + 5 + 1) (foldRoundsFixedProg_ptLen Lq hL20 tk T.src.rowVars _ _ T.src.rowVars _)]
  rw [PProg.res_andThen H v _ _ (treePtLen tidNxt) (base + 5 + 1 + 2 * T.src.rowVars)
    (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidNxt T.nxt T.nxt.maskWords _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt)
    (trAbsorbKeyed_ptLen Lq hL20 tk.key _ _ _ _)]
  rw [trAbsorbKeyed_res Lq hL20 tk.key _ _ _ _ H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt)]
  rw [PProg.res_andThen H v _ _ ((T.src.checks + 3) / 4) (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1)
    (chIdxFixedProg_ptLen Lq (by omega) tk T.src.checks T.src.domain _)]
  rw [chIdxFixedProg_res Lq (by omega) tk T.src.checks T.src.domain _ H v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1)]
  rw [PProg.res_andThen H v _ _ (1 + 2 * T.src.checks)
    (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4)
    (trAbsOpsFixedProg_pad_ptLen hL20 tk (1 + 2 * T.src.checks) _ _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 tk H v _ _ _ _]
  rw [PProg.res_andThen H v _ _ (2 + 2 * T.src.checks)
    (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + (T.src.checks + 3) / 4 + (1 + 2 * T.src.checks))
    (drawsFixedProg_ptLen Lq hL20 tk T.src.checks _ _ _ _ _)]
  dsimp only [PProg.res]
  set stFold0 : RoundState :=
    ⟨[], (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)).add ((challengeFp2Of (v (base + 5))).mul batch.target),
      ⟨v (base + 5), (if laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)) = []
        then batch.tr else ⟨v (base + (laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords))).length - 1), batch.tr.counter, tk.key⟩).counter + 1, tk.key⟩,
      padded T.src batch.weights, padded T.src data.source.data,
      data.source.pads ++ List.replicate ((2 ^ T.src.rowVars - T.src.rows) * T.src.pads) Fp2.zero⟩
  have hFold := foldRoundsFixedProg_res_shape Lq hL20 tk T.src.rowVars (data.source.u.take T.src.maskWords)
    (challengeFp2Of (v (base + 5))) H v T.src.rowVars stFold0 (base + 5 + 1)
  have hpadL := fold_padded_lens hSrcW.dataLen hSrcW.padsLen hG.2.1
  have hfdLen : ((foldRoundsFixedProg Lq hL20 tk T.src.rowVars (data.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) T.src.rowVars stFold0).res H v (base + 5 + 1)).2.data.length = T.src.width := by
    rw [hFold.2.2.2.2.1]; exact hpadL.1
  have hfpLen : ((foldRoundsFixedProg Lq hL20 tk T.src.rowVars (data.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) T.src.rowVars stFold0).res H v (base + 5 + 1)).2.pads.length = T.src.pads := by
    rw [hFold.2.2.2.2.2.1]; exact hpadL.2
  have hCanF := hFold.2.2.2.2.2.2.2 hG.1
  have huL : data.source.u.length = T.src.maskWords + T.src.pads := by simpa [hWM] using hSrcW.uLen
  obtain ⟨nxtSrc, hswEq, hNxtW⟩ := switchPack_ok_of_fold hG hfdLen hfpLen hCanF.1 hCanF.2.1 huL hSrcW.uCan hCo
  have hOdNxt := commitTowerTreeFixedProg_res_well Lq hL20 cs tidNxt T.nxt hNxtD T.nxt.maskWords nxtSrc coins.salts H v
    (base + 5 + 1 + 2 * T.src.rowVars)
  set pos := decodeChIdx T.src.domain T.src.checks
    ((List.range ((T.src.checks + 3) / 4)).map fun k => v (base + 5 + 1 + 2 * T.src.rowVars + treePtLen tidNxt + 1 + k))
  have hposLen : pos.length = T.src.checks := decodeChIdx_length T.src.domain T.src.checks _ (by simp)
  have hposLt : ∀ p ∈ pos, p < 2 ^ T.src.codeLog := decodeChIdx_lt T.src.codeLog T.src.checks _
  obtain ⟨cols, hopenEq, hcolsLen, _, hcolsAll⟩ := openAt_levelsOfV (src := data.source) hDataOd pos hposLt
  have h64 : 2 ^ T.src.codeLog ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hSrc64
  rw [hswEq, hopenEq]
  simp only [Option.getD_some]
  refine ⟨⟨hFold.1, hcolsLen.trans hposLen, fun o ho =>
      ⟨lt_of_lt_of_le (hcolsAll o ho).1 h64, (hcolsAll o ho).2.1, (hcolsAll o ho).2.2.1⟩⟩,
    hNxtW, ?_, ?_⟩
  · simpa only [laterRungTreeOff, Nat.add_assoc] using hOdNxt
  · rw [drawsFixedProg_res_tr]
    have ht0Ne : laterT0Ops T data.oracle.root batch.target (maskCubeSum T.src.rowVars (data.source.u.take T.src.maskWords)) ≠ [] := by
      simp [laterT0Ops]
    have ht3Ne : ∀ a b, padAbsOps (1 + 2 * T.src.checks) (laterT3Ops a b) ≠ [] := fun _ _ h => by
      have := congrArg List.length h; simp only [padAbsOps_length, List.length_nil] at this; omega
    have hfc : ((foldRoundsFixedProg Lq hL20 tk T.src.rowVars (data.source.u.take T.src.maskWords) (challengeFp2Of (v (base + 5))) T.src.rowVars stFold0).res H v (base + 5 + 1)).2.tr.counter =
        batch.tr.counter + 1 + UInt64.ofNat T.src.rowVars := by
      rw [hFold.2.2.2.1, ite_eq_right hG.1]
      dsimp only [stFold0]
      rw [ite_eq_right ht0Ne]
    dsimp only
    rw [ite_eq_right (ht3Ne _ _)]
    dsimp only
    split_ifs with hm
    · dsimp only; rw [hfc, hm]; simp
    · dsimp only; rw [hfc]

/-- Exact `.res` shape theorem for `baseLineFixedProg`. -/
theorem baseLineFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (s : Shp) (tidMask : JTreeId)
    (hMaskD : s.codeLog = jTreeDepth tidMask) (hRows1 : s.rows = 1) (hRoleW4 : s.role = .w4) (hS64 : s.codeLog ≤ 64)
    (data : Committed) (hSrcW : SourceWell s s.maskWords data.source)
    (bSrc : ℕ) (batch : Batch) (coins : BaseCoins) (hCo : BaseCoinsOk s coins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hDataOd : OracleWell s data.oracle v bSrc) :
    let res := (baseLineFixedProg Lq hL20 cs tk s tidMask data batch coins).res H v base
    BaseShape s res.1 ∧
    res.2.counter = batch.tr.counter + 1 + UInt64.ofNat ((s.checks + 3) / 4) := by
  have hMaskLanes : (s.withRole .baseMask).lanes = s.lanes := by
    unfold Shp.withRole Shp.lanes; rw [hRoleW4]
  have hMaskCodeLog : (s.withRole .baseMask).codeLog = s.codeLog := rfl
  unfold baseLineFixedProg
  rw [PProg.res_andThen H v _ _ (treePtLen tidMask) base (commitTowerTreeFixedProg_ptLen Lq hL20 cs tidMask _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 4 (base + treePtLen tidMask) (trAbsOpsFixedProg_ptLen Lq hL20 tk batch.tr _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 tk H v batch.tr _ _ (base + treePtLen tidMask)]
  rw [PProg.res_andThen H v _ _ 1 (base + treePtLen tidMask + 4) (trChallengeFp2Keyed_ptLen Lq (by omega) tk.key _)]
  rw [trChallengeFp2Keyed_res Lq (by omega) tk.key _ H v (base + treePtLen tidMask + 4)]
  rw [PProg.res_andThen H v _ _ 2 (base + treePtLen tidMask + 4 + 1) (trAbsOpsFixedProg_ptLen Lq hL20 tk _ _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 tk H v _ _ _ (base + treePtLen tidMask + 4 + 1)]
  rw [PProg.res_andThen H v _ _ ((s.checks + 3) / 4) (base + treePtLen tidMask + 4 + 1 + 2)
    (chIdxFixedProg_ptLen Lq (by omega) tk s.checks s.domain _)]
  rw [chIdxFixedProg_res Lq (by omega) tk s.checks s.domain _ H v (base + treePtLen tidMask + 4 + 1 + 2)]
  dsimp only [PProg.res]
  have hOdM := commitTowerTreeFixedProg_res_well Lq hL20 cs tidMask (s.withRole .baseMask) (hMaskCodeLog.trans hMaskD)
    (s.withRole .baseMask).maskWords ⟨coins.message, coins.pads, []⟩ coins.salts H v base
  set pos := decodeChIdx s.domain s.checks
    ((List.range ((s.checks + 3) / 4)).map fun k => v (base + treePtLen tidMask + 4 + 1 + 2 + k))
  have hposLen : pos.length = s.checks := decodeChIdx_length s.domain s.checks _ (by simp)
  have hposLt : ∀ p ∈ pos, p < 2 ^ s.codeLog := decodeChIdx_lt s.codeLog s.checks _
  obtain ⟨cols, hcolsEq, hcolsLen, _, hcolsAll⟩ := pairOpen_levelsOfV BaseCol.mk BaseCol.pos (fun _ _ _ => rfl)
    hDataOd hOdM pos hposLt hposLt
  rw [hcolsEq]
  simp only [Option.getD_some]
  have h64 : 2 ^ s.codeLog ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hS64
  refine ⟨⟨?_, ?_, hcolsLen.trans hposLen, fun c hc => ?_⟩, ?_⟩
  · rw [List.length_zipWith, hSrcW.dataLen, hRows1, Nat.one_mul, hCo.1, min_self]
  · rw [List.length_zipWith, hSrcW.padsLen, hRows1, Nat.one_mul, hCo.2.1, min_self]
  · obtain ⟨p, c1, c2, rfl, hp1, _, hw1, hpth1, _, hw2, hpth2, _⟩ := hcolsAll c hc
    exact ⟨lt_of_lt_of_le hp1 h64, hw1, hpth1, hw2.trans hMaskLanes, hpth2⟩
  · have h1Ne : ∀ a b, baseHeadOps s data.oracle.root a batch.target b ≠ [] := fun _ _ => by simp [baseHeadOps]
    have h2Ne : ∀ a b, baseRespOps a b ≠ [] := fun _ _ => by simp [baseRespOps]
    simp only [h1Ne, h2Ne, ↓reduceIte]
    split_ifs with hm
    · rw [hm]; simp
    · rfl

/-- Exact `.res` shape theorem for `suffixFixedProg`. -/
theorem suffixFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tk : JTrTag) (nttLog : ℕ) (G : LaterGeo) (tidW3 tidW4 tidMask : JTreeId)
    (hD3 : G.w3.codeLog = jTreeDepth tidW3) (hD4 : G.w4.codeLog = jTreeDepth tidW4)
    (hDM : G.w4.codeLog = jTreeDepth tidMask)
    (hC2 : G.w2.codeLog ≤ 64) (hC3 : G.w3.codeLog ≤ 64) (hC4 : G.w4.codeLog ≤ 64)
    (hWM2 : wantMask G.w2 = true) (hWM3 : wantMask G.w3 = true)
    (hR4 : G.w4.rows = 1) (hRole4 : G.w4.role = .w4)
    (hG23 : SwitchGeomOk G.w2 G.w3) (hG34 : SwitchGeomOk G.w3 G.w4)
    (hWM4 : wantMask G.w4 = false)
    (w2 : Committed) (hW2Src : SourceWell G.w2 G.w2.maskWords w2.source)
    (bW2 : ℕ) (b2 : Batch) (coins : TowerCoins)
    (hCo2 : SwitchCoinsOk G.w2 G.w3 (G.w3.maskWords + G.w3.pads) coins.secondSwitch)
    (hCo3 : SwitchCoinsOk G.w3 G.w4 0 coins.thirdSwitch)
    (hCoB : BaseCoinsOk G.w4 coins.base)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hW2Od : OracleWell G.w2 w2.oracle v bW2) :
    let res := (suffixFixedProg Lq hL20 cs tk nttLog G tidW3 tidW4 tidMask w2 b2 coins).res H v base
    TailShape G res.1 := by
  unfold suffixFixedProg
  rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w2, G.w3⟩ tidW3) base
    (laterRungFixedProg_ptLen Lq hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2 b2 coins.secondSwitch)]
  rw [PProg.res_andThen H v _ _ (laterRungLen ⟨G.w3, G.w4⟩ tidW4) (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3)
    (laterRungFixedProg_ptLen Lq hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 _ _ coins.thirdSwitch)]
  rw [PProg.res_andThen H v _ _ (baseLineLen G.w4 tidMask)
    (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4)
    (baseLineFixedProg_ptLen Lq hL20 cs tk G.w4 tidMask _ _ coins.base)]
  dsimp only [PProg.res]
  set r2 := (laterRungFixedProg Lq hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 w2 b2 coins.secondSwitch).res H v base
  have h2 := laterRungFixedProg_res_shape hL20 cs tk nttLog ⟨G.w2, G.w3⟩ tidW3 hD3 hC2 hWM2 hG23
    w2 hW2Src bW2 b2 coins.secondSwitch (by simpa [hWM3] using hCo2) H v base hW2Od
  set r3 := (laterRungFixedProg Lq hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 r2.2.1 r2.2.2 coins.thirdSwitch).res H v
    (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3)
  have h3 := laterRungFixedProg_res_shape hL20 cs tk nttLog ⟨G.w3, G.w4⟩ tidW4 hD4 hC3 hWM3 hG34
    r2.2.1 h2.2.1 (base + laterRungTreeOff ⟨G.w2, G.w3⟩) r2.2.2 coins.thirdSwitch
    (by simpa [hWM4] using hCo3) H v (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3) h2.2.2.1
  have h4 := baseLineFixedProg_res_shape hL20 cs tk G.w4 tidMask hDM hR4 hRole4 hC4
    r3.2.1 h3.2.1 (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungTreeOff ⟨G.w3, G.w4⟩) r3.2.2 coins.base hCoB
    H v (base + laterRungLen ⟨G.w2, G.w3⟩ tidW3 + laterRungLen ⟨G.w3, G.w4⟩ tidW4) h3.2.2.1
  exact ⟨h2.1, h3.1, h4.1⟩

/-- Pure-`v` wire byte length of `firstEncodePure G p` at opened positions `pos`. -/
def firstWireLen (G : FirstGeo) (pos : List ℕ) : ℕ :=
  let sel := sortedUnique pos
  8 + 32 + (16 + 32 * G.k) +
    (8 * G.a.checks + sel.length * (8 * G.a.lanes + 32) + 32 * frontierCount G.a.codeLog sel) +
    (sel.length * (8 * G.h.lanes + 32) + 32 * frontierCount G.h.codeLog sel)

theorem firstEncodePure_ok_len (G : FirstGeo) (sizeA sizeH : ℕ)
    (hchk : G.a.checks = G.h.checks)
    (hlimA : jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog = .ok sizeA)
    (hlimH : jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog = .ok sizeH)
    (p : FirstRungP)
    (hcolsLen : p.cols.length = G.a.checks) (hfoldLen : p.fold.rounds.length = G.k)
    (hmaskC : canon p.fold.maskSum = true)
    (hrdsC : ∀ r ∈ p.fold.rounds, canon r.1 = true ∧ canon r.2 = true)
    (hwell : ∀ o ∈ p.cols, wellSized G.a o.pos o.a = true ∧ wellSized G.h o.pos o.h = true) :
    ∃ b : List UInt8,
      firstEncodePure G p = some b ∧
      b.length = firstWireLen G (p.cols.map OldCol.pos) := by
  have hwell_of : ∀ (s : Shp) (pos : ℕ) (c : Col), wellSized s pos c = true →
      pos < 2 ^ s.codeLog ∧ (c.words.flatMap Fp.toBytes ++ c.salt.toList).length = 8 * s.lanes + 32 ∧ c.path.length = s.codeLog := by
    intro s pos c hw
    unfold wellSized at hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨hw.1.1, by rw [List.length_append, flatMap_fp_toBytes_length, hw.1.2.1, c.salt.toList_length], hw.1.2.2⟩
  let itemsA := p.cols.map fun o => (o.pos, o.a.words.flatMap Fp.toBytes ++ o.a.salt.toList, o.a.path)
  let itemsH := p.cols.map fun o => (o.pos, o.h.words.flatMap Fp.toBytes ++ o.h.salt.toList, o.h.path)
  have hflatA : (p.cols.flatMap fun o => plainRecord o.pos o.a) = itemsA.flatMap encRec := by
    simp only [itemsA, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.a
  have hflatH : (p.cols.flatMap fun o => plainRecord o.pos o.h) = itemsH.flatMap encRec := by
    simp only [itemsH, List.flatMap_map]; exact List.flatMap_congr fun o _ => plainRecord_eq_encRec o.pos o.h
  have hposA : itemsA.map Prod.fst = p.cols.map OldCol.pos := by simp [itemsA, List.map_map, Function.comp_def]
  have hposH : itemsH.map Prod.fst = p.cols.map OldCol.pos := by simp [itemsH, List.map_map, Function.comp_def]
  obtain ⟨cA, fA, hclA, hcmA, _, hflA, hpkA⟩ := packCandidate_ok_of_items (geometry G.a) sizeA hlimA itemsA
    (by simp [itemsA, geometry, hcolsLen]) (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; exact hwell_of G.a o.pos o.a (hwell o ho).1)
  obtain ⟨cH, fH, hclH, hcmH, _, hflH, hpkH⟩ := packCandidate_ok_of_items (geometry G.h) sizeH hlimH itemsH
    (by simp [itemsH, geometry, ← hchk, hcolsLen]) (fun x hx => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx; exact hwell_of G.h o.pos o.h (hwell o ho).2)
  rw [← hflatA] at hpkA
  rw [← hflatH] at hpkH
  have hposBytesLen : ((p.cols.map OldCol.pos).flatMap (le64 ∘ UInt64.ofNat)).length = G.a.checks * 8 := by
    have hfl : ∀ xs : List ℕ, (xs.flatMap (le64 ∘ UInt64.ofNat)).length = xs.length * 8 := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ rest ih => simp [List.flatMap_cons, le64_length, ih]; omega
    rw [hfl, List.length_map, hcolsLen]
  have htakeA : ((itemsA.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cA.flatten ++ fA).take (G.a.checks * 8) =
      (p.cols.map OldCol.pos).flatMap (le64 ∘ UInt64.ofNat) := by
    rw [hposA, List.append_assoc, ← hposBytesLen, List.take_left]
  have htakeH : ((itemsH.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cH.flatten ++ fH).take (G.a.checks * 8) =
      (p.cols.map OldCol.pos).flatMap (le64 ∘ UInt64.ofNat) := by
    rw [hposH, List.append_assoc, ← hposBytesLen, List.take_left]
  have hdropH : ((itemsH.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cH.flatten ++ fH).drop (G.a.checks * 8) =
      cH.flatten ++ fH := by
    rw [hposH, List.append_assoc, ← hposBytesLen, List.drop_left]
  have hflLen : ∀ (n : ℕ) (cs : List (List UInt8)), (∀ c ∈ cs, c.length = n) → cs.flatten.length = cs.length * n := by
    intro n cs; induction cs with
    | nil => intro _; simp
    | cons c rs ih =>
      intro hc; rw [List.flatten_cons, List.length_append, hc c List.mem_cons_self,
        ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)), List.length_cons]; ring
  have hCanAll : (canon p.fold.maskSum && p.fold.rounds.all (fun (a, b) => canon a && canon b)) = true := by
    simp only [Bool.and_eq_true, hmaskC, true_and, List.all_eq_true]
    intro r hr; exact ⟨(hrdsC r hr).1, (hrdsC r hr).2⟩
  have hWellAll : p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h) = true := by
    apply List.all_eq_true.mpr; intro o ho; simp only [Bool.and_eq_true]; exact hwell o ho
  refine ⟨BlockFirstWire.magic ++ p.w2Root.toList ++ foldBytes p.fold ++
      ((itemsA.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cA.flatten ++ fA) ++
      (((itemsH.map Prod.fst).flatMap (le64 ∘ UInt64.ofNat) ++ cH.flatten ++ fH).drop (G.a.checks * 8)), ?_, ?_⟩
  · unfold firstEncodePure
    rw [hpkA, hpkH]
    simp only [Bind.bind, guard, hcolsLen, hfoldLen, hCanAll, hWellAll, Except.toOption, Option.pure_def, Option.bind_some]
    rw [htakeA, htakeH, hchk]
    simp only [and_self, ↓reduceIte, Option.bind_some]
  · rw [hdropH]
    simp only [List.length_append, hposA, hposBytesLen, hflLen _ cA hcmA, hflLen _ cH hcmH,
      hclA, hclH, hflA, hflH, hposH, p.w2Root.toList_length,
      ← encFold_eq_foldBytes, encFold_length G.k p.fold hfoldLen]
    have hmag : BlockFirstWire.magic.length = 8 := by decide +kernel
    rw [hmag]; unfold firstWireLen geometry; dsimp only; ring

/-- Pure-`v` wire byte length of `encodeSuffix` at any `LaterGeo`. -/
def suffixBytesLen (G : LaterGeo) : ℕ :=
  (32 + (16 + 32 * G.w2.rowVars) + G.w2.checks * (8 + (8 * G.w2.lanes + 32 + 32 * G.w2.codeLog))) +
  (32 + (16 + 32 * G.w3.rowVars) + G.w3.checks * (8 + (8 * G.w3.lanes + 32 + 32 * G.w3.codeLog))) +
  (32 + 16 + 16 * G.w4.width + 16 * G.w4.pads +
    G.w4.checks * (8 + 2 * (8 * G.w4.lanes + 32 + 32 * G.w4.codeLog)))

theorem encodeSuffix_length_of_tailShape (G : LaterGeo) {t : LaterTail} (h : TailShape G t) :
    (encodeSuffix t).length = suffixBytesLen G := by
  rw [encodeSuffix_length, encLater_length G.w2 t.second h.1, encLater_length G.w3 t.third h.2.1,
    encBase_length G.w4 t.base h.2.2]
  rfl

theorem encodeJointTower_length_of_shape (J : JointGeo) {f : LaterP} {t : LaterTail}
    (hf : LaterShape J.src f) (ht : TailShape J.later t) :
    (encodeJointTower f t).length = jointWireLen J := by
  unfold encodeJointTower jointWireLen
  rw [List.length_append, List.length_append, encLater_length J.src f hf, encodeSuffix_length_of_tailShape J.later ht]
  have hmag : jointMagic.length = 8 := by decide +kernel
  rw [hmag]
  unfold suffixBytesLen Shp.maskWords
  ring

private theorem blkG_geom_ok :
    let G := blockFirstGeometry jV1OpeningTranscript 21
    G.a.role = .a ∧ G.h.role = .h ∧ G.a.width = G.h.width ∧ G.a.pads = G.h.pads ∧
    G.a.checks = G.h.checks ∧ G.a.codeLog = G.h.codeLog ∧
    G.w2 = laterV2.w2 ∧ (unionShape G).maskWords = G.uWords ∧ (unionShape G).rowVars = G.k ∧
    SwitchGeomOk (unionShape G) laterV2.w2 ∧ SwitchGeomOk laterV2.w2 laterV2.w3 ∧
    SwitchGeomOk laterV2.w3 laterV2.w4 ∧
    wantMask laterV2.w2 = true ∧ wantMask laterV2.w3 = true ∧ wantMask laterV2.w4 = false ∧
    laterV2.w2.codeLog ≤ 64 ∧ laterV2.w3.codeLog ≤ 64 ∧ laterV2.w4.codeLog ≤ 64 ∧
    laterV2.w4.rows = 1 ∧ laterV2.w4.role = .w4 ∧
    (jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog).isOk = true ∧
    (jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog).isOk = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · unfold SwitchGeomOk carryLen; decide
  · unfold SwitchGeomOk carryLen; decide
  · unfold SwitchGeomOk carryLen; decide

private theorem jntG_geom_ok :
    let g := shield3bOutJointGeo
    wantMask g.src = true ∧ g.src.codeLog ≤ 64 ∧
    SwitchGeomOk g.src g.later.w2 ∧ SwitchGeomOk g.later.w2 g.later.w3 ∧
    SwitchGeomOk g.later.w3 g.later.w4 ∧
    wantMask g.later.w2 = true ∧ wantMask g.later.w3 = true ∧ wantMask g.later.w4 = false ∧
    g.later.w2.codeLog ≤ 64 ∧ g.later.w3.codeLog ≤ 64 ∧ g.later.w4.codeLog ≤ 64 ∧
    g.later.w4.rows = 1 ∧ g.later.w4.role = .w4 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
  · unfold SwitchGeomOk carryLen; decide
  · unfold SwitchGeomOk carryLen; decide
  · unfold SwitchGeomOk carryLen; decide

/-- Pure-`v` exact byte length of `blockTowerFixedProgGen` output at `(v, base, tid2)`. -/
def blkTowerBytesLen (v : ℕ → Dig) (base : ℕ) (tid2 : JTreeId) : ℕ :=
  let G := blockFirstGeometry jV1OpeningTranscript 21
  let bIdx := base + blkTowerW2Off + treePtLen tid2 + 1
  let pos := decodeChIdx G.a.domain G.a.checks ((List.range ((G.a.checks + 3) / 4)).map fun i => v (bIdx + i))
  8 + 4 + firstWireLen G pos + suffixBytesLen laterV2

/-- Exact `.res` shape theorem for `blockTowerFixedProgGen`: exact pure-`v` byte length, positive
length, and exact output transcript counter & key. -/
theorem blockTowerFixedProgGen_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId)
    (hD2 : laterV2.w2.codeLog = jTreeDepth tid2) (hD3 : laterV2.w3.codeLog = jTreeDepth tid3)
    (hD4 : laterV2.w4.codeLog = jTreeDepth tid4) (hDM : laterV2.w4.codeLog = jTreeDepth tidM)
    (a h : Committed) (bA bH : ℕ)
    (hSrcA : sourceRowsOk (blockFirstGeometry jV1OpeningTranscript 21).a a.source = true)
    (hSrcH : sourceRowsOkWith (blockFirstGeometry jV1OpeningTranscript 21).h
      (blockFirstGeometry jV1OpeningTranscript 21).uWords h.source = true)
    (claims : BlockSrc) (outer : Tr) (coins : TowerCoins)
    (hCo : TowerCoinsOk (unionShape (blockFirstGeometry jV1OpeningTranscript 21)) laterV2 coins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hOdA : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).a a.oracle v bA)
    (hOdH : OracleWell (blockFirstGeometry jV1OpeningTranscript 21).h h.oracle v bH) :
    let res := (blockTowerFixedProgGen Lq hL20 cs tid2 tid3 tid4 tidM a h claims outer coins).res H v base
    res.1.length = blkTowerBytesLen v base tid2 ∧
    0 < res.1.length ∧
    res.2.counter = outer.counter + UInt64.ofNat blkTowerClaims ∧
    res.2.key = JTrTag.stage.key := by
  set G := blockFirstGeometry jV1OpeningTranscript 21
  have hbg := blkG_geom_ok
  dsimp only at hbg
  change G.a.role = .a ∧ G.h.role = .h ∧ G.a.width = G.h.width ∧ G.a.pads = G.h.pads ∧
    G.a.checks = G.h.checks ∧ G.a.codeLog = G.h.codeLog ∧
    G.w2 = laterV2.w2 ∧ (unionShape G).maskWords = G.uWords ∧ (unionShape G).rowVars = G.k ∧
    SwitchGeomOk (unionShape G) laterV2.w2 ∧ SwitchGeomOk laterV2.w2 laterV2.w3 ∧
    SwitchGeomOk laterV2.w3 laterV2.w4 ∧
    wantMask laterV2.w2 = true ∧ wantMask laterV2.w3 = true ∧ wantMask laterV2.w4 = false ∧
    laterV2.w2.codeLog ≤ 64 ∧ laterV2.w3.codeLog ≤ 64 ∧ laterV2.w4.codeLog ≤ 64 ∧
    laterV2.w4.rows = 1 ∧ laterV2.w4.role = .w4 ∧
    (jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog).isOk = true ∧
    (jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog).isOk = true at hbg
  have hUnion : unionWitness G a.source h.source = some ⟨a.source.data ++ h.source.data, a.source.pads ++ h.source.pads, h.source.u⟩ := by
    unfold unionWitness
    simp only [Bind.bind, guard, hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, hbg.2.2.2.2.1, hbg.2.2.2.2.2.1,
      hSrcA, hSrcH, and_self, ↓reduceIte, Option.pure_def, Option.bind_some]
  have hAW := sourceWell_of_ok hSrcA
  have hHW := sourceWell_of_ok hSrcH
  have hwmH : wantMask G.h = true := by decide
  have hUData : (a.source.data ++ h.source.data).length = (unionShape G).rows * (unionShape G).width := by
    simp only [unionShape, List.length_append, hAW.dataLen, hHW.dataLen, hbg.2.2.1]; ring
  have hUPads : (a.source.pads ++ h.source.pads).length = (unionShape G).rows * (unionShape G).pads := by
    simp only [unionShape, List.length_append, hAW.padsLen, hHW.padsLen, hbg.2.2.2.1]; ring
  have hUU : h.source.u.length = (unionShape G).maskWords + (unionShape G).pads := by
    have h1 : h.source.u.length = G.uWords + G.h.pads := by simpa [hwmH] using hHW.uLen
    rw [h1, hbg.2.2.2.2.2.2.2.1, ← hbg.2.2.2.1]; rfl
  unfold blockTowerFixedProgGen
  rw [PProg.res_andThen H v _ _ (4 + blkTowerClaims) base (blockTowerBindProg_ptLen Lq hL20 _ _ _ _ outer)]
  rw [PProg.res_andThen H v _ _ (2 + 3 + 11 + 1) (base + (4 + blkTowerClaims)) (blockTowerPrepProg_ptLen Lq hL20 _ _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (2 * (unionShape G).rowVars + treePtLen tid2)
    (base + (4 + blkTowerClaims) + (2 + 3 + 11 + 1))
    (blockTowerFoldW2Prog_ptLen Lq hL20 cs tid2 _ _ _ _ _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks))
    (base + (4 + blkTowerClaims) + (2 + 3 + 11 + 1) + (2 * (unionShape G).rowVars + treePtLen tid2))
    (blockTowerIdxDrawProg_ptLen Lq hL20 _ a h _ _)]
  have hrWsCtr : ((blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H v base).2.counter =
      outer.counter + UInt64.ofNat blkTowerClaims := by
    unfold blockTowerBindProg
    rw [PProg.res_andThen H v _ _ 4 base (trAbsOpsFixedProg_ptLen Lq hL20 .stage outer _ _)]
    rw [trAbsOpsFixedProg_res Lq hL20 .stage H v outer _ _ base]
    rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v blkTowerClaims _ (base + 4)]
    have h1 : bindBlockOuterOps a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) ≠ [] := by
      simp [bindBlockOuterOps]
    have h2 : blkTowerClaims ≠ 0 := by decide
    simp [h1, h2]
  set bFold := base + (4 + blkTowerClaims) + (2 + 3 + 11 + 1)
  have hFoldOff : bFold + 2 * (unionShape G).rowVars = base + blkTowerW2Off := by
    rw [hbg.2.2.2.2.2.2.2.2.1]; unfold blkTowerW2Off; dsimp only [bFold, G]; omega
  set prep := blkPrepTuple G (unionShape G) a h claims
    ((blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H v base).1
  have hPrepSrc : prep.1 = ⟨a.source.data ++ h.source.data, a.source.pads ++ h.source.pads, h.source.u⟩ := by
    dsimp only [prep, blkPrepTuple]; rw [hUnion]; rfl
  have hPrepSumC : canon prep.2.2.2 = true := by
    dsimp only [prep, blkPrepTuple]; unfold maskCubeSum; exact fp2_add_canon _ _
  set rEps := (blockTowerPrepProg Lq hL20 G a.oracle.root h.oracle.root
    ((blockTowerBindProg Lq hL20 a.oracle.root h.oracle.root (claims.a.map Prod.snd) (claims.h.map Prod.snd) outer).res H v base).2
    prep.2.1.1 prep.2.2.2).res H v (base + (4 + blkTowerClaims))
  have hFW :
      let rFW := (blockTowerFoldW2Prog Lq hL20 cs tid2 G (unionShape G) prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 rEps.1 rEps.2 coins).res H v bFold
      rFW.1.1.length = G.k ∧
      (∀ r ∈ rFW.1.1, canon r.1 = true ∧ canon r.2 = true) ∧
      SourceWell laterV2.w2 laterV2.w2.maskWords rFW.2.1 ∧
      OracleWell laterV2.w2 rFW.2.2 v (base + blkTowerW2Off) := by
    dsimp only
    unfold blockTowerFoldW2Prog
    rw [PProg.res_andThen H v _ _ (2 * (unionShape G).rowVars) bFold
      (foldRoundsFixedProg_ptLen Lq hL20 .blkOpen (unionShape G).rowVars _ rEps.1 (unionShape G).rowVars _)]
    rw [PProg.res_andThen H v _ _ (treePtLen tid2) (bFold + 2 * (unionShape G).rowVars)
      (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid2 G.w2 G.w2.maskWords _ _)]
    dsimp only [PProg.res]
    set stFold0 : RoundState :=
      ⟨[], prep.2.2.2.add (rEps.1.mul prep.2.1.1), rEps.2, padded (unionShape G) prep.2.2.1, padded (unionShape G) prep.1.data,
        prep.1.pads ++ List.replicate ((2 ^ (unionShape G).rowVars - (unionShape G).rows) * (unionShape G).pads) Fp2.zero⟩
    have hF := foldRoundsFixedProg_res_shape Lq hL20 .blkOpen (unionShape G).rowVars (prep.1.u.take G.uWords) rEps.1
      H v (unionShape G).rowVars stFold0 bFold
    have hUData' : prep.1.data.length = (unionShape G).rows * (unionShape G).width := by
      rw [hPrepSrc]; exact hUData
    have hUPads' : prep.1.pads.length = (unionShape G).rows * (unionShape G).pads := by
      rw [hPrepSrc]; exact hUPads
    have hUU' : prep.1.u.length = (unionShape G).maskWords + (unionShape G).pads := by
      rw [hPrepSrc]; exact hUU
    have hUCan' : AllCanon prep.1.u := by
      rw [hPrepSrc]; exact hHW.uCan
    have hpadL := fold_padded_lens hUData' hUPads' hbg.2.2.2.2.2.2.2.2.2.1.2.1
    have hfdLen : ((foldRoundsFixedProg Lq hL20 .blkOpen (unionShape G).rowVars (prep.1.u.take G.uWords) rEps.1 (unionShape G).rowVars stFold0).res H v bFold).2.data.length =
        (unionShape G).width := by rw [hF.2.2.2.2.1]; exact hpadL.1
    have hfpLen : ((foldRoundsFixedProg Lq hL20 .blkOpen (unionShape G).rowVars (prep.1.u.take G.uWords) rEps.1 (unionShape G).rowVars stFold0).res H v bFold).2.pads.length =
        (unionShape G).pads := by rw [hF.2.2.2.2.2.1]; exact hpadL.2
    have hCanF := hF.2.2.2.2.2.2.2 hbg.2.2.2.2.2.2.2.2.2.1.1
    have hwmW2 : wantMask laterV2.w2 = true := hbg.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨w2Src, hswEq, hw2W⟩ := switchPack_ok_of_fold hbg.2.2.2.2.2.2.2.2.2.1 hfdLen hfpLen hCanF.1 hCanF.2.1
      hUU' hUCan' (by simpa [hwmW2] using hCo.1)
    rw [hbg.2.2.2.2.2.2.1, hswEq]
    simp only [Option.getD_some]
    have hOd := commitTowerTreeFixedProg_res_well Lq hL20 cs tid2 laterV2.w2 hD2 laterV2.w2.maskWords w2Src coins.firstSwitch.salts
      H v (bFold + 2 * (unionShape G).rowVars)
    refine ⟨hF.1.trans hbg.2.2.2.2.2.2.2.2.1, hF.2.1, hw2W, ?_⟩
    rw [← hFoldOff]
    exact hOd
  set bIdxStage := bFold + (2 * (unionShape G).rowVars + treePtLen tid2)
  have hIdxOff : bIdxStage + 1 = base + blkTowerW2Off + treePtLen tid2 + 1 := by
    dsimp only [bIdxStage]; omega
  set pos := decodeChIdx G.a.domain G.a.checks ((List.range ((G.a.checks + 3) / 4)).map fun i => v (base + blkTowerW2Off + treePtLen tid2 + 1 + i))
  have hID :
      let rFW := (blockTowerFoldW2Prog Lq hL20 cs tid2 G (unionShape G) prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 rEps.1 rEps.2 coins).res H v bFold
      let rID := (blockTowerIdxDrawProg Lq hL20 G a h rFW.1.2 rFW.2.2).res H v bIdxStage
      rID.1.length = G.a.checks ∧ rID.1.map OldCol.pos = pos ∧
      ∀ o ∈ rID.1, wellSized G.a o.pos o.a = true ∧ wellSized G.h o.pos o.h = true := by
    intro rFW rID
    dsimp only [rID]
    unfold blockTowerIdxDrawProg
    rw [PProg.res_andThen H v _ _ 1 bIdxStage (trAbsorbKeyed_ptLen Lq hL20 JTrTag.blkOpen.key rFW.1.2.tr _ _ _)]
    rw [trAbsorbKeyed_res Lq hL20 JTrTag.blkOpen.key rFW.1.2.tr _ _ _ H v bIdxStage]
    rw [PProg.res_andThen H v _ _ ((G.a.checks + 3) / 4) (bIdxStage + 1) (chIdxFixedProg_ptLen Lq (by omega) .blkOpen G.a.checks G.a.domain _)]
    rw [chIdxFixedProg_res Lq (by omega) .blkOpen G.a.checks G.a.domain _ H v (bIdxStage + 1)]
    rw [PProg.res_andThen H v _ _ (1 + 2 * G.a.checks) (bIdxStage + 1 + (G.a.checks + 3) / 4)
      (trAbsOpsFixedProg_pad_ptLen hL20 .blkOpen (1 + 2 * G.a.checks) _ _ _)]
    rw [PProg.res_andThen H v _ _ (2 + 2 * G.a.checks) (bIdxStage + 1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks))
      (drawsFixedProg_ptLen Lq hL20 .blkOpen G.a.checks _ _ _ _ _)]
    dsimp only [PProg.res]
    rw [hIdxOff]
    have hposLen : pos.length = G.a.checks := decodeChIdx_length G.a.domain G.a.checks _ (by simp)
    have hposLtA : ∀ p ∈ pos, p < 2 ^ G.a.codeLog := decodeChIdx_lt G.a.codeLog G.a.checks _
    have hposLtH : ∀ p ∈ pos, p < 2 ^ G.h.codeLog := hbg.2.2.2.2.2.1 ▸ hposLtA
    obtain ⟨cols, hcolsEq, hcolsLen, hcolsMap, hcolsAll⟩ := pairOpen_levelsOfV OldCol.mk OldCol.pos (fun _ _ _ => rfl)
      hOdA hOdH pos hposLtA hposLtH
    rw [hcolsEq]; simp only [Option.getD_some]
    refine ⟨hcolsLen.trans hposLen, hcolsMap, fun o ho => ?_⟩
    obtain ⟨p, cA, cH, rfl, hpA, hpH, hwA, hpthA, hcanA, hwH, hpthH, hcanH⟩ := hcolsAll o ho
    constructor <;> unfold wellSized <;> simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    · exact ⟨⟨hpA, hwA, hpthA⟩, hcanA⟩
    · exact ⟨⟨hpH, hwH, hpthH⟩, hcanH⟩
  unfold blockTowerEndProg
  set bEnd := bIdxStage + (1 + (G.a.checks + 3) / 4 + (1 + 2 * G.a.checks) + (2 + 2 * G.a.checks))
  rw [PProg.res_andThen H v _ _ (suffixLen laterV2 tid3 tid4 tidM) bEnd
    (suffixFixedProg_ptLen Lq hL20 cs .blkOpen 21 laterV2 tid3 tid4 tidM _ _ coins)]
  rw [PProg.res_andThen H v _ _ 2 (bEnd + suffixLen laterV2 tid3 tid4 tidM)
    (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 .stage H v _ _ _ (bEnd + suffixLen laterV2 tid3 tid4 tidM)]
  dsimp only [PProg.res]
  set rFWV := (blockTowerFoldW2Prog Lq hL20 cs tid2 G (unionShape G) prep.1 prep.2.2.1 prep.2.1.1 prep.2.2.2 rEps.1 rEps.2 coins).res H v bFold
  set rIDV := (blockTowerIdxDrawProg Lq hL20 G a h rFWV.1.2 rFWV.2.2).res H v bIdxStage
  have hSuf := suffixFixedProg_res_shape hL20 cs .blkOpen 21 laterV2 tid3 tid4 tidM hD3 hD4 hDM
    hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hbg.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hbg.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.1 hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ⟨rFWV.2.1, rFWV.2.2⟩ hFW.2.2.1 (base + blkTowerW2Off)
    (blkMakeB2 G prep.2.1.2 rFWV.1.2.point rEps.1 rIDV.2) coins hCo.2.1 hCo.2.2.1 hCo.2.2.2 H v bEnd hFW.2.2.2
  have hlimA : ∃ sA, jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog = .ok sA := by
    have h := hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases h0 : jOutColumnsLimit G.a.checks G.a.lanes G.a.codeLog with
    | error _ => rw [h0] at h; cases h
    | ok x => exact ⟨x, rfl⟩
  have hlimH : ∃ sH, jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog = .ok sH := by
    have h := hbg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    cases h0 : jOutColumnsLimit G.h.checks G.h.lanes G.h.codeLog with
    | error _ => rw [h0] at h; cases h
    | ok x => exact ⟨x, rfl⟩
  obtain ⟨sA, hsA⟩ := hlimA
  obtain ⟨sH, hsH⟩ := hlimH
  obtain ⟨bEnc, hbEncEq, hbEncLen⟩ := firstEncodePure_ok_len G sA sH hbg.2.2.2.2.1 hsA hsH
    ⟨rFWV.2.2.root, ⟨prep.2.2.2, rFWV.1.1⟩, rIDV.1⟩
    hID.1 hFW.1 hPrepSumC hFW.2.1 hID.2.2
  rw [hbEncEq]; simp only [Option.getD_some]
  have htmLen : towerMagic.length = 8 := by decide +kernel
  have h4Len : (leBytes 4 bEnc.length).length = 4 := by simp [leBytes]
  have hATne : ∀ d, absorbTermOps d ≠ [] := fun _ => by simp [absorbTermOps]
  have hlenEq : (towerMagic ++ leBytes 4 bEnc.length ++ bEnc ++
      encodeSuffix ((suffixFixedProg Lq hL20 cs .blkOpen 21 laterV2 tid3 tid4 tidM ⟨rFWV.2.1, rFWV.2.2⟩
        (blkMakeB2 G prep.2.1.2 rFWV.1.2.point rEps.1 rIDV.2) coins).res H v bEnd).1).length =
      blkTowerBytesLen v base tid2 := by
    rw [List.length_append, List.length_append, List.length_append, htmLen, h4Len, hbEncLen, hID.2.1,
      encodeSuffix_length_of_tailShape laterV2 hSuf]
    unfold blkTowerBytesLen; dsimp only [G, pos]
  refine ⟨hlenEq, by rw [hlenEq]; unfold blkTowerBytesLen; dsimp only; omega, ?_, ?_⟩
  · simp only [hATne, ↓reduceIte]; exact hrWsCtr
  · simp only [hATne, ↓reduceIte]

/-- Exact `.res` shape theorem for `jointTowerFixedProgGen`: exact constant byte length
`jointWireLen shield3bOutJointGeo` and exact output transcript counter & key. -/
theorem jointTowerFixedProgGen_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tid2 tid3 tid4 tidM : JTreeId)
    (hD2 : shield3bOutJointGeo.later.w2.codeLog = jTreeDepth tid2)
    (hD3 : shield3bOutJointGeo.later.w3.codeLog = jTreeDepth tid3)
    (hD4 : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tid4)
    (hDM : shield3bOutJointGeo.later.w4.codeLog = jTreeDepth tidM)
    (source : Committed) (bSrc : ℕ)
    (hSrcW : SourceWell shield3bOutJointGeo.src shield3bOutJointGeo.src.maskWords source.source)
    (claims : List SiteJ) (outer : Tr) (coins : TowerCoins)
    (hCo : TowerCoinsOk shield3bOutJointGeo.src shield3bOutJointGeo.later coins)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ)
    (hOdSrc : OracleWell shield3bOutJointGeo.src source.oracle v bSrc) :
    let res := (jointTowerFixedProgGen Lq hL20 cs tid2 tid3 tid4 tidM source claims outer coins).res H v base
    res.1.length = jointWireLen shield3bOutJointGeo ∧
    res.2.counter = outer.counter + UInt64.ofNat sites ∧
    res.2.key = JTrTag.stage.key := by
  let g := shield3bOutJointGeo
  have hjg := jntG_geom_ok
  dsimp only at hjg
  unfold jointTowerFixedProgGen
  rw [PProg.res_andThen H v _ _ (jointOuterAbsLen + sites) base (jointTowerBindProg_ptLen Lq hL20 _ claims outer)]
  rw [PProg.res_andThen H v _ _ (9 + 1) (base + (jointOuterAbsLen + sites)) (jointTowerPrepProg_ptLen Lq hL20 g _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars + treePtLen tid2) (base + (jointOuterAbsLen + sites) + (9 + 1))
    (jointTowerFoldW2Prog_ptLen Lq hL20 cs tid2 g source _ _ _ _ _ _ coins)]
  rw [PProg.res_andThen H v _ _ (jointTowerIdxDrawLen g.src.checks)
    (base + (jointOuterAbsLen + sites) + (9 + 1) + (2 * g.src.rowVars + treePtLen tid2))
    (jointTowerIdxDrawProg_ptLen Lq hL20 g source _ _)]
  have hrWsCtr : ((jointTowerBindProg Lq hL20 source.oracle.root claims outer).res H v base).2.counter =
      outer.counter + UInt64.ofNat sites := by
    unfold jointTowerBindProg
    rw [PProg.res_andThen H v _ _ jointOuterAbsLen base (trAbsOpsFixedProg_pad_ptLen hL20 .stage jointOuterAbsLen outer _ _)]
    rw [trAbsOpsFixedProg_res Lq hL20 .stage H v outer _ _ base]
    rw [trChallengeFp2VecKeyed_res Lq (by omega) JTrTag.stage.key H v sites _ (base + jointOuterAbsLen)]
    have h1 : padAbsOps jointOuterAbsLen (bindJointOuterOps source.oracle.root claims) ≠ [] := by
      intro h; have := congrArg List.length h; rw [padAbsOps_length] at this
      have hne : jointOuterAbsLen ≠ 0 := by decide
      exact hne this
    have h2 : sites ≠ 0 := by decide
    simp [h1, h2]
  set bFold := base + (jointOuterAbsLen + sites) + (9 + 1)
  have hFW :
      let rWs := (jointTowerBindProg Lq hL20 source.oracle.root claims outer).res H v base
      let prep := jntPrepTuple g source claims rWs.1
      let rEps := (jointTowerPrepProg Lq hL20 g source.oracle.root rWs.2 prep.1.1 prep.2.2.2).res H v (base + (jointOuterAbsLen + sites))
      let rFW := (jointTowerFoldW2Prog Lq hL20 cs tid2 g source prep.2.1 prep.2.2.1 prep.1.1 prep.2.2.2 rEps.1 rEps.2 coins).res H v bFold
      rFW.1.1.length = g.src.rowVars ∧
      SourceWell g.later.w2 g.later.w2.maskWords rFW.2.1 ∧
      OracleWell g.later.w2 rFW.2.2 v (bFold + 2 * g.src.rowVars) := by
    intro rWs prep rEps rFW
    dsimp only [rFW]
    unfold jointTowerFoldW2Prog
    rw [PProg.res_andThen H v _ _ (2 * g.src.rowVars) bFold
      (foldRoundsFixedProg_ptLen Lq hL20 .jointOpen g.src.rowVars prep.2.2.1 rEps.1 g.src.rowVars _)]
    rw [PProg.res_andThen H v _ _ (treePtLen tid2) (bFold + 2 * g.src.rowVars)
      (commitTowerTreeFixedProg_ptLen Lq hL20 cs tid2 g.later.w2 g.later.w2.maskWords _ _)]
    dsimp only [PProg.res]
    set stFold0 : RoundState :=
      ⟨[], prep.2.2.2.add (rEps.1.mul prep.1.1), rEps.2, padded g.src prep.2.1, padded g.src source.source.data,
        source.source.pads ++ List.replicate ((2 ^ g.src.rowVars - g.src.rows) * g.src.pads) Fp2.zero⟩
    have hF := foldRoundsFixedProg_res_shape Lq hL20 .jointOpen g.src.rowVars prep.2.2.1 rEps.1 H v g.src.rowVars stFold0 bFold
    have hpadL := fold_padded_lens hSrcW.dataLen hSrcW.padsLen hjg.2.2.1.2.1
    have hfdLen : ((foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars prep.2.2.1 rEps.1 g.src.rowVars stFold0).res H v bFold).2.data.length =
        g.src.width := by rw [hF.2.2.2.2.1]; exact hpadL.1
    have hfpLen : ((foldRoundsFixedProg Lq hL20 .jointOpen g.src.rowVars prep.2.2.1 rEps.1 g.src.rowVars stFold0).res H v bFold).2.pads.length =
        g.src.pads := by rw [hF.2.2.2.2.2.1]; exact hpadL.2
    have hCanF := hF.2.2.2.2.2.2.2 hjg.2.2.1.1
    have huL : source.source.u.length = g.src.maskWords + g.src.pads := by simpa [hjg.1] using hSrcW.uLen
    obtain ⟨w2Src, hswEq, hw2W⟩ := switchPack_ok_of_fold hjg.2.2.1 hfdLen hfpLen hCanF.1 hCanF.2.1 huL hSrcW.uCan
      (by simpa [hjg.2.2.2.2.2.1] using hCo.1)
    rw [hswEq]; simp only [Option.getD_some]
    exact ⟨hF.1, hw2W, commitTowerTreeFixedProg_res_well Lq hL20 cs tid2 g.later.w2 hD2 g.later.w2.maskWords w2Src coins.firstSwitch.salts H v _⟩
  set bIdxStage := bFold + (2 * g.src.rowVars + treePtLen tid2)
  have hID :
      let rWs := (jointTowerBindProg Lq hL20 source.oracle.root claims outer).res H v base
      let prep := jntPrepTuple g source claims rWs.1
      let rEps := (jointTowerPrepProg Lq hL20 g source.oracle.root rWs.2 prep.1.1 prep.2.2.2).res H v (base + (jointOuterAbsLen + sites))
      let rFW := (jointTowerFoldW2Prog Lq hL20 cs tid2 g source prep.2.1 prep.2.2.1 prep.1.1 prep.2.2.2 rEps.1 rEps.2 coins).res H v bFold
      let rID := (jointTowerIdxDrawProg Lq hL20 g source rFW.1.2 rFW.2.2).res H v bIdxStage
      rID.1.length = g.src.checks ∧
      ∀ o ∈ rID.1, o.pos < 2 ^ 64 ∧ o.col.words.length = g.src.lanes ∧ o.col.path.length = g.src.codeLog := by
    intro rWs prep rEps rFW rID
    dsimp only [rID]
    unfold jointTowerIdxDrawProg
    rw [PProg.res_andThen H v _ _ 1 bIdxStage (trAbsorbKeyed_ptLen Lq hL20 JTrTag.jointOpen.key rFW.1.2.tr _ _ _)]
    rw [trAbsorbKeyed_res Lq hL20 JTrTag.jointOpen.key rFW.1.2.tr _ _ _ H v bIdxStage]
    rw [PProg.res_andThen H v _ _ ((g.src.checks + 3) / 4) (bIdxStage + 1) (chIdxFixedProg_ptLen Lq (by omega) .jointOpen g.src.checks g.src.domain _)]
    rw [chIdxFixedProg_res Lq (by omega) .jointOpen g.src.checks g.src.domain _ H v (bIdxStage + 1)]
    rw [PProg.res_andThen H v _ _ (1 + 2 * g.src.checks) (bIdxStage + 1 + (g.src.checks + 3) / 4)
      (trAbsOpsFixedProg_pad_ptLen hL20 .jointOpen (1 + 2 * g.src.checks) _ _ _)]
    rw [PProg.res_andThen H v _ _ (2 + 2 * g.src.checks) (bIdxStage + 1 + (g.src.checks + 3) / 4 + (1 + 2 * g.src.checks))
      (drawsFixedProg_ptLen Lq hL20 .jointOpen g.src.checks _ _ _ _ _)]
    dsimp only [PProg.res]
    set pos := decodeChIdx g.src.domain g.src.checks ((List.range ((g.src.checks + 3) / 4)).map fun k => v (bIdxStage + 1 + k))
    have hposLen : pos.length = g.src.checks := decodeChIdx_length g.src.domain g.src.checks _ (by simp)
    have hposLt : ∀ p ∈ pos, p < 2 ^ g.src.codeLog := decodeChIdx_lt g.src.codeLog g.src.checks _
    obtain ⟨cols, hopenEq, hcolsLen, _, hcolsAll⟩ := openAt_levelsOfV hOdSrc pos hposLt
    rw [hopenEq]; simp only [Option.getD_some]
    have h64 : 2 ^ g.src.codeLog ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hjg.2.1
    exact ⟨hcolsLen.trans hposLen, fun o ho =>
      ⟨lt_of_lt_of_le (hcolsAll o ho).1 h64, (hcolsAll o ho).2.1, (hcolsAll o ho).2.2.1⟩⟩
  unfold jointTowerEndProg
  set bEnd := bIdxStage + jointTowerIdxDrawLen g.src.checks
  rw [PProg.res_andThen H v _ _ (suffixLen g.later tid3 tid4 tidM) bEnd
    (suffixFixedProg_ptLen Lq hL20 cs .jointOpen 21 g.later tid3 tid4 tidM _ _ coins)]
  rw [PProg.res_andThen H v _ _ 2 (bEnd + suffixLen g.later tid3 tid4 tidM)
    (trAbsOpsFixedProg_ptLen Lq hL20 .stage _ _ _)]
  rw [trAbsOpsFixedProg_res Lq hL20 .stage H v _ _ _ (bEnd + suffixLen g.later tid3 tid4 tidM)]
  dsimp only [PProg.res]
  set rWsV := (jointTowerBindProg Lq hL20 source.oracle.root claims outer).res H v base
  set prepV := jntPrepTuple g source claims rWsV.1
  set rEpsV := (jointTowerPrepProg Lq hL20 g source.oracle.root rWsV.2 prepV.1.1 prepV.2.2.2).res H v (base + (jointOuterAbsLen + sites))
  set rFWV := (jointTowerFoldW2Prog Lq hL20 cs tid2 g source prepV.2.1 prepV.2.2.1 prepV.1.1 prepV.2.2.2 rEpsV.1 rEpsV.2 coins).res H v bFold
  set rIDV := (jointTowerIdxDrawProg Lq hL20 g source rFWV.1.2 rFWV.2.2).res H v bIdxStage
  have hSuf := suffixFixedProg_res_shape hL20 cs .jointOpen 21 g.later tid3 tid4 tidM hD3 hD4 hDM
    hjg.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.1
    hjg.2.2.2.2.2.1 hjg.2.2.2.2.2.2.1
    hjg.2.2.2.2.2.2.2.2.2.2.2.1 hjg.2.2.2.2.2.2.2.2.2.2.2.2
    hjg.2.2.2.1 hjg.2.2.2.2.1 hjg.2.2.2.2.2.2.2.1
    ⟨rFWV.2.1, rFWV.2.2⟩ hFW.2.1 (bFold + 2 * g.src.rowVars)
    (jntMakeB2 g prepV.1.2 rFWV.1.2.point rEpsV.1 rIDV.2) coins hCo.2.1 hCo.2.2.1 hCo.2.2.2 H v bEnd hFW.2.2
  have hFirstShape : LaterShape g.src ⟨rFWV.2.2.root, ⟨prepV.2.2.2, rFWV.1.1⟩, rIDV.1⟩ := ⟨hFW.1, hID.1, hID.2⟩
  have hATne : ∀ d, absorbTermOps d ≠ [] := fun _ => by simp [absorbTermOps]
  refine ⟨encodeJointTower_length_of_shape g hFirstShape hSuf, ?_, ?_⟩
  · simp only [hATne, ↓reduceIte]; exact hrWsCtr
  · simp only [hATne, ↓reduceIte]

end TowerResProofs

end TowerRes

/-! ## 3. Owned Non-Vacuity Fixture & Discriminating Failure Control -/

section NonVac

private def nvShp : Shp := ⟨.a, 1, 2, 1, 2, 3⟩
private def nvFirstGeo : FirstGeo := ⟨nvShp, nvShp, nvShp⟩

theorem b1TowerShape_fixture :
    0 < suffixBytesLen laterV2 ∧
    suffixBytesLen laterV2 ≠ suffixBytesLen shield3bOutJointGeo.later ∧
    firstWireLen nvFirstGeo [0, 2] ≠ firstWireLen nvFirstGeo [0, 0] ∧
    (physicalRows nvShp 0 ⟨[], [], []⟩).length = nvShp.lanes ∧
    (vget (encodeCoeffRow nvShp [Fp.new 3, Fp.new 5] [Fp.new 7]) 0).v < P64 := by
  refine ⟨by decide, by decide, by decide, physicalRows_length nvShp 0 ⟨[], [], []⟩,
    vget_encodeCoeffRow_lt nvShp [Fp.new 3, Fp.new 5] [Fp.new 7] 0⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = suffixBytesLen laterV2
  honestAccepts n :=
    0 < n ∧
    n ≠ suffixBytesLen shield3bOutJointGeo.later ∧
    firstWireLen nvFirstGeo [0, 2] ≠ firstWireLen nvFirstGeo [0, 0] ∧
    (physicalRows nvShp 0 ⟨[], [], []⟩).length = nvShp.lanes

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨suffixBytesLen laterV2, rfl, b1TowerShape_fixture.1, b1TowerShape_fixture.2.1,
    b1TowerShape_fixture.2.2.1, b1TowerShape_fixture.2.2.2.1⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1TowerShape
