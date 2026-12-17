/-
Exact original tower coin fields under canonical parameter type transport.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerProg

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins

open ZK60 ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.ProtocolClassify ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverFold (maskCubeSum)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View
  (JEndpointPcsSpec JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JHonest.ProverTower (TowerCoins)
open ZK60.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge (idealExtWords idealSwitchCoins headLaterCoins)
open private flat_pads_len flat_pads_canon from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
open private idealExtWords_canon idealExtWords_len from ZK60Formal.Lib.SegmentRun.JPrivacy.IdealL1DrawsBridge
open ZK60.Lib.SegmentRun.JPrivacy.IdealFullTowerDrawsBridge
  (idealTowerCoins idealBaseSwitchCoins idealBaseMaskCoins tailW2Fill tailW3Coins tailW3Fill tailBaseCoins)

/-- Exact dependent filler readback from a fixed-shape first-rung coin tuple. -/
theorem towerCoins_cast_fill {A F F' T T' : Type} (hF : F = F') (hT : T = T')
    (h : ((A × F) × T) = ((A × F') × T')) (z : (A × F) × T) :
    (Equiv.cast h z).1.2 = Equiv.cast hF z.1.2 := by
  cases hF
  cases hT
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  rfl

/-- Exact dependent tail readback from the SAME fixed-shape coin tuple. -/
theorem towerCoins_cast_tail {A F F' T T' : Type} (hF : F = F') (hT : T = T')
    (h : ((A × F) × T) = ((A × F') × T')) (z : (A × F) × T) :
    (Equiv.cast h z).2 = Equiv.cast hT z.2 := by
  cases hF
  cases hT
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  rfl

/-- A serialized ideal filler preserves every native word under an exact dimension cast. -/
theorem towerCoins_words_cast {n m : ℕ} (h : n = m) (f : Fin n → shdP_K) :
    idealExtWords (Equiv.cast (congrArg (fun t => Fin t → shdP_K) h) f) = idealExtWords f := by
  cases h
  rfl

/-- The original installer written only in terms of its four already-existing coin slices. -/
noncomputable def towerCoinsImage {a b : FoldShape} {c : BaseShape} {f1 f2 f3 : ℕ}
    (orig : TowerCoins) (first : Fin f1 → shdP_K)
    (z : (LaterCoins shdP_K a.r a.Q a.k × (Fin f2 → shdP_K)) ×
      (LaterCoins shdP_K b.r b.Q b.k × (Fin f3 → shdP_K)) × BaseCoins shdP_K c.n c.Q) : TowerCoins :=
  ⟨idealSwitchCoins first z.1.1 orig.firstSwitch.salts,
    idealSwitchCoins z.1.2 z.2.1.1 orig.secondSwitch.salts,
    idealBaseSwitchCoins z.2.1.2 z.2.2 orig.thirdSwitch.salts,
    idealBaseMaskCoins z.2.2 orig.base.salts⟩

/-- Exact tuple transport changes no native switch or BASE-mask field, including salts. -/
theorem towerCoins_image_cast {a b : FoldShape} {c : BaseShape}
    {f1 f1' f2 f2' f3 f3' : ℕ} (h1 : f1 = f1') (h2 : f2 = f2') (h3 : f3 = f3')
    (h : ((LaterCoins shdP_K a.r a.Q a.k × (Fin f2 → shdP_K)) ×
      (LaterCoins shdP_K b.r b.Q b.k × (Fin f3 → shdP_K)) × BaseCoins shdP_K c.n c.Q) =
      ((LaterCoins shdP_K a.r a.Q a.k × (Fin f2' → shdP_K)) ×
      (LaterCoins shdP_K b.r b.Q b.k × (Fin f3' → shdP_K)) × BaseCoins shdP_K c.n c.Q))
    (orig : TowerCoins) (first : Fin f1 → shdP_K)
    (z : (LaterCoins shdP_K a.r a.Q a.k × (Fin f2 → shdP_K)) ×
      (LaterCoins shdP_K b.r b.Q b.k × (Fin f3 → shdP_K)) × BaseCoins shdP_K c.n c.Q) :
    towerCoinsImage (a:=a) (b:=b) (c:=c) orig
      (Equiv.cast (congrArg (fun t => Fin t → shdP_K) h1) first) (Equiv.cast h z) =
      towerCoinsImage (a:=a) (b:=b) (c:=c) orig first z := by
  cases h1
  cases h2
  cases h3
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  rfl

/-- Normalize the ORIGINAL two-mid-rung installer before instantiating parameter records. -/
theorem towerCoins_image_native {a b : FoldShape} {c : BaseShape} {f1 : ℕ}
    (r2 : RungAt shdP_K a (NextIdx [b] c)) (r3 : RungAt shdP_K b (NextIdx [] c))
    (base : BaseAt shdP_K c) (orig : TowerCoins) (first : Fin f1 → shdP_K)
    (z : (ChainAt.cons r2 (ChainAt.cons r3 (.base base))).Coins) :
    idealTowerCoins orig first (ChainAt.cons r2 (ChainAt.cons r3 (.base base))) z =
      towerCoinsImage (a:=a) (b:=b) (c:=c) orig first z := rfl

/-- FULL original TowerCoins is invariant under canonical first-fill and two-rung-tail TYPE transport. -/
theorem towerCoins_ideal_cast {a b : FoldShape} {c : BaseShape} {f1 f1' : ℕ}
    (h1 : f1 = f1') (t t' : ChainAt shdP_K [a,b] c) (h : t.Coins = t'.Coins)
    (orig : TowerCoins) (first : Fin f1 → shdP_K) (z : t.Coins) :
    idealTowerCoins orig (Equiv.cast (congrArg (fun n => Fin n → shdP_K) h1) first) t' (Equiv.cast h z) =
      idealTowerCoins orig first t z := by
  cases t with
  | cons r2 rest =>
    cases rest with
    | cons r3 last =>
      cases last with
      | base base =>
        cases t' with
        | cons r2' rest' =>
          cases rest' with
          | cons r3' last' =>
            cases last' with
            | base base' =>
              let : Fintype (NextIdx [b] c) := by dsimp only [NextIdx]; infer_instance
              let : Fintype (NextIdx [] c) := by dsimp only [NextIdx]; infer_instance
              have h2 := AstParams.rung_fill_eq r2 r2'
              have h3 := AstParams.rung_fill_eq r3 r3'
              rw [towerCoins_image_native,towerCoins_image_native]
              exact towerCoins_image_cast h1 h2 h3 h orig first z

/-- The complete native installer depends only on the SAME first-plus-tail coin sample,
with all dependent filler and tail casts explicitly justified. -/
theorem towerCoins_cons_cast {a b d : FoldShape} {c : BaseShape}
    (r : RungAt shdP_K a (NextIdx [b,d] c)) (r' : RungAt shdP_K a (NextIdx [b,d] c))
    (t t' : ChainAt shdP_K [b,d] c)
    (h : (ChainAt.cons r t).Coins = (ChainAt.cons r' t').Coins)
    (orig : TowerCoins) (z : (ChainAt.cons r t).Coins) :
    idealTowerCoins orig (Equiv.cast h z).1.2 t' (Equiv.cast h z).2 =
      idealTowerCoins orig z.1.2 t z.2 := by
  let : Fintype (NextIdx [b,d] c) := by dsimp only [NextIdx]; infer_instance
  have hf := AstParams.rung_fill_eq r r'
  have ht := AstParams.chain_coins_eq t t'
  erw [towerCoins_cast_fill (congrArg (fun n => Fin n → shdP_K) hf) ht h z,
    towerCoins_cast_tail (congrArg (fun n => Fin n → shdP_K) hf) ht h z]
  exact towerCoins_ideal_cast hf t t' ht orig z.1.2 z.2

/-- EXACT joint native TowerCoins reconstructed at the transported Level-1 sample. -/
theorem towerCoins_l1_joint_cast {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin ZK60.J.blocks → JBlkFirstRung} {tB tB' : Fin ZK60.J.blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) (orig : TowerCoins) :
    idealTowerCoins orig (jL1CoinsEquiv hJ hB cs).2.1.2.2.1.2 tJ' (jL1CoinsEquiv hJ hB cs).2.1.2.2.2 =
      idealTowerCoins orig cs.2.1.2.2.1.2 tJ cs.2.1.2.2.2 := by
  change idealTowerCoins orig (Equiv.cast hJ cs.2.1.2.2).1.2 tJ' (Equiv.cast hJ cs.2.1.2.2).2 = _
  exact towerCoins_cons_cast rJ rJ' tJ tJ' hJ orig cs.2.1.2.2

/-- EVERY block's complete native TowerCoins is preserved by the SAME canonical transport. -/
theorem towerCoins_l1_block_cast {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin ZK60.J.blocks → JBlkFirstRung} {tB tB' : Fin ZK60.J.blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) (k : Fin ZK60.J.blocks) (orig : TowerCoins) :
    idealTowerCoins orig ((jL1CoinsEquiv hJ hB cs).2.2 k).2.2.1.2 (tB' k) ((jL1CoinsEquiv hJ hB cs).2.2 k).2.2.2 =
      idealTowerCoins orig (cs.2.2 k).2.2.1.2 (tB k) (cs.2.2 k).2.2.2 := by
  change idealTowerCoins orig (Equiv.cast (hB k) (cs.2.2 k).2.2).1.2 (tB' k)
    (Equiv.cast (hB k) (cs.2.2 k).2.2).2 = _
  exact towerCoins_cons_cast (rB k) (rB' k) (tB k) (tB' k) (hB k) orig (cs.2.2 k).2.2

/-- The original source U prefix discards ONLY its following U-pad words. -/
theorem towerCoins_u_prefix {k Q : ℕ} (U : Fin (2 * k + 1) → shdP_K) (UP : Fin Q → shdP_K) :
    (idealExtWords U ++ idealExtWords UP).take (2 * k + 1) = idealExtWords U := by
  exact List.take_left' (SolB1DTowerBase.towerBaseWords_length U)

/-- Original salted-v2 joint source U and ALL switch/BASE coins, before any type transport. -/
theorem towerCoins_inst_joint (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((DeployedV2.jInstallFullSaltedDrawsS d cs).joint.sourceU,
      (DeployedV2.jInstallFullSaltedDrawsS d cs).joint.switch) =
    (idealExtWords cs.1.1.2.1.2.2.1.1.2.1 ++ idealExtWords cs.1.1.2.1.2.2.1.1.2.2,
      idealTowerCoins (jInstallTowerSalts d cs.2).joint.switch cs.1.1.2.1.2.2.1.2 tJ cs.1.1.2.1.2.2.2) := by
  unfold DeployedV2.jInstallFullSaltedDrawsS DeployedV2.jInstallSourcePads
    FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
  dsimp only [IdealFullTowerDrawsBridge.jInstallFullL1Draws,CompleteNativeCoinsBridge.jInstallEpAndL2Draws]

/-- Original salted-v2 block source U and ALL switch/BASE coins at every block. -/
theorem towerCoins_inst_block (d : ShieldSample.Draws)
    {rJ : JJointFirstRung} {tJ : JJointTailChain}
    {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}
    (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    (((DeployedV2.jInstallFullSaltedDrawsS d cs).compact k).firstU,
      ((DeployedV2.jInstallFullSaltedDrawsS d cs).compact k).tower) =
    (idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.1 ++ idealExtWords (cs.1.1.2.2 k).2.2.1.1.2.2,
      idealTowerCoins ((jInstallTowerSalts d cs.2).compact k).tower (cs.1.1.2.2 k).2.2.1.2 (tB k) (cs.1.1.2.2 k).2.2.2) := by
  unfold DeployedV2.jInstallFullSaltedDrawsS DeployedV2.jInstallSourcePads
    FullSaltedCoinsCountBridge.jInstallFullSaltedDraws CompleteNativeCoinsBridge.jInstallCompleteDraws
  dsimp only [IdealFullTowerDrawsBridge.jInstallFullL1Draws,CompleteNativeCoinsBridge.jInstallEpAndL2Draws]

/-- The original fresh extension pads are the EXACT row matrix of the next retained rung. -/
theorem towerCoins_pad_matrix {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    SolB1DTowerRows.towerRowsMatrix r Q (List.ofFn (fun i => idealExtWords (p i))).flatten = p := by
  funext i j
  change (((List.ofFn fun a : Fin r => List.ofFn fun b : Fin Q => ofK shdP_U shdP_hbij (p a b)).flatten).getD (i.val * Q + j.val) Fp2.zero).toK shdP_U = _
  rw [SolB1DTowerSource.towerSource_flat_getD Fp2.zero Q r]
  exact toK_ofK shdP_U shdP_hbij _

/-- The original ideal switch's fresh pads and U prefix are the SAME existing retained coin slice. -/
theorem towerCoins_switch_view {r Q k fl : ℕ} (fill : Fin fl → shdP_K)
    (z : LaterCoins shdP_K r Q k) (salts : ℕ → Dig) :
    SolB1DTowerRows.towerRowsMatrix r Q (idealSwitchCoins fill z salts).freshPads = z.1 ∧
    (idealSwitchCoins fill z salts).freshU.take (2 * k + 1) = idealExtWords z.2.1 :=
  ⟨towerCoins_pad_matrix z.1,towerCoins_u_prefix _ _⟩

/-- Native switch array sizes and canonical words follow from the exact original finite coin types. -/
theorem towerCoins_switch_facts {r Q k fl : ℕ} (fill : Fin fl → shdP_K)
    (z : LaterCoins shdP_K r Q k) (salts : ℕ → Dig) :
    (idealSwitchCoins fill z salts).unusedWords.length = fl ∧
    (idealSwitchCoins fill z salts).freshPads.length = r * Q ∧
    (idealSwitchCoins fill z salts).freshU.length = (2 * k + 1) + Q ∧
    ((idealSwitchCoins fill z salts).unusedWords ++
      (idealSwitchCoins fill z salts).freshPads ++ (idealSwitchCoins fill z salts).freshU).all canon = true := by
  refine ⟨idealExtWords_len fill,flat_pads_len z.1,?_,?_⟩
  · change (idealExtWords z.2.1 ++ idealExtWords z.2.2).length = _
    rw [List.length_append,idealExtWords_len,idealExtWords_len]
  · change (idealExtWords fill ++ (List.ofFn (fun i => idealExtWords (z.1 i))).flatten ++
      (idealExtWords z.2.1 ++ idealExtWords z.2.2)).all canon = true
    simp only [List.all_append,idealExtWords_canon,flat_pads_canon,Bool.and_self]

/-- The original single BASE source-pad vector has the same retained row, including an empty pad vector. -/
theorem towerCoins_base_matrix {Q : ℕ} (p : Fin Q → shdP_K) :
    SolB1DTowerRows.towerRowsMatrix 1 Q (idealExtWords p) = fun _ => p := by
  funext i j
  have hi : i.val = 0 := by omega
  change ((idealExtWords p).getD (i.val * Q + j.val) Fp2.zero).toK shdP_U = _
  rw [hi,Nat.zero_mul,Nat.zero_add,SolB1DTowerBase.towerBaseWords_getD p j.val j.isLt,toK_ofK]

/-- Both later fresh-pad matrices and U prefixes are EXACT existing retained tail-coin fields;
BASE source pads and its independent mask message/pads remain separate original slices. -/
theorem towerCoins_tail_views {a b : FoldShape} {c : BaseShape} {fl : ℕ}
    (orig : TowerCoins) (first : Fin fl → shdP_K) (t : ChainAt shdP_K [a,b] c) (z : t.Coins) :
    let coins := idealTowerCoins orig first t z
    (SolB1DTowerRows.towerRowsMatrix a.r a.Q coins.firstSwitch.freshPads = (headLaterCoins t z).1 ∧
      coins.firstSwitch.freshU.take (2 * a.k + 1) = idealExtWords (headLaterCoins t z).2.1) ∧
    (SolB1DTowerRows.towerRowsMatrix b.r b.Q coins.secondSwitch.freshPads = (tailW3Coins t z).1 ∧
      coins.secondSwitch.freshU.take (2 * b.k + 1) = idealExtWords (tailW3Coins t z).2.1) ∧
    SolB1DTowerRows.towerRowsMatrix 1 c.Q coins.thirdSwitch.freshPads = (fun _ => (tailBaseCoins t z).2.2) ∧
    coins.thirdSwitch.freshU = [] ∧
    coins.base.message = idealExtWords (tailBaseCoins t z).1 ∧
    coins.base.pads = idealExtWords (tailBaseCoins t z).2.1 := by
  intro coins
  exact ⟨towerCoins_switch_view _ _ _,towerCoins_switch_view _ _ _,towerCoins_base_matrix _,rfl,rfl,rfl⟩

/-- The unchanged original U coefficient words followed by the U-pad words. -/
noncomputable def towerCoinsU {r Q k : ℕ} (c : LaterCoins shdP_K r Q k) : List Fp2 :=
  idealExtWords c.2.1 ++ idealExtWords c.2.2

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- The actual ORIGINAL joint sample contains exactly the salted installer's U and complete tower coins. -/
theorem towerCoins_sample_joint (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceU,
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch) =
    (towerCoinsU cs.1.1.2.1.2.2.1.1,
      idealTowerCoins (jInstallTowerSalts dBase cs.2).joint.switch cs.1.1.2.1.2.2.1.2 tJ cs.1.1.2.1.2.2.2) := by
  unfold dSampleStatic
  dsimp only [ShieldSample.fromAdmissible]
  exact towerCoins_inst_joint dBase cs

/-- Every ORIGINAL block sample contains its exact salted U and complete tower coins. -/
theorem towerCoins_sample_block (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    (((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).firstU,
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower) =
    (towerCoinsU (cs.1.1.2.2 k).2.2.1.1,
      idealTowerCoins ((jInstallTowerSalts dBase cs.2).compact k).tower (cs.1.1.2.2 k).2.2.1.2 (tB k) (cs.1.1.2.2 k).2.2.2) := by
  unfold dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_middle]
  dsimp only [NativeWiring.blockOfWitness]
  exact towerCoins_inst_block dBase cs k

variable (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- The ORIGINAL joint U and ALL switch/BASE coin fields reconstructed at ACTUAL DPartA proofCoins.
The native sample and the transported retained view use the same original full cs. -/
theorem towerCoins_joint_installed (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceU,
      (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.switch) =
    (towerCoinsU (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1,
      idealTowerCoins (jInstallTowerSalts dBase cs.2).joint.switch
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2
        (AstParams.astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2) := by
  have hn := towerCoins_sample_joint (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs
  refine hn.trans (Prod.ext ?_ ?_)
  · exact (congrArg towerCoinsU (SolB1DTowerSource.towerSource_joint_head B hdom hsh hx0 W v cs)).symm
  · have hc : idealTowerCoins (jInstallTowerSalts dBase cs.2).joint.switch
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.2
        (AstParams.astJointTail ((towSideAt B hdom hsh hx0).jdOf W v))
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.2 =
        idealTowerCoins (jInstallTowerSalts dBase cs.2).joint.switch cs.1.1.2.1.2.2.1.2 tJ cs.1.1.2.1.2.2.2 := by
      unfold proofCoins
      exact towerCoins_l1_joint_cast _ _ cs.1.1 _
    exact hc.symm

/-- ALL26 ORIGINAL block U and complete switch/BASE records at the SAME canonical proofCoins. -/
theorem towerCoins_block_installed (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    (((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).firstU,
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).tower) =
    (towerCoinsU ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1,
      idealTowerCoins ((jInstallTowerSalts dBase cs.2).compact k).tower
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2
        (AstParams.astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2) := by
  have hn := towerCoins_sample_block (hR:=hR) (hW:=hW) (hIn:=hIn) (hOut:=hOut) (cfg:=cfg) (dBase:=dBase) x cs k
  refine hn.trans (Prod.ext ?_ ?_)
  · exact (congrArg towerCoinsU (SolB1DTowerSource.towerSource_block_head B hdom hsh hx0 W v cs k)).symm
  · have hc : idealTowerCoins ((jInstallTowerSalts dBase cs.2).compact k).tower
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.2
        (AstParams.astBlkTail ((towSideAt B hdom hsh hx0).bdOf W v k))
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.2 =
        idealTowerCoins ((jInstallTowerSalts dBase cs.2).compact k).tower
          (cs.1.1.2.2 k).2.2.1.2 (tB k) (cs.1.1.2.2 k).2.2.2 := by
      unfold proofCoins
      exact towerCoins_l1_block_cast _ _ cs.1.1 k _
    exact hc.symm

/-- The actual original source-prefix counts agree with the retained first-rung U dimensions. -/
theorem towerCoins_u_counts :
    IdealL1DrawsBridge.jJointSrcShp.maskWords = 2 * ZK60.J.sourceRung.foldShape.k + 1 ∧
    ZkSDRead.gB.uWords = 2 * firstRungV2.foldShape.k + 1 := by
  decide +kernel

/-- The original joint fold reads EXACTLY its existing retained U vector at canonical proofCoins. -/
theorem towerCoins_joint_prefix (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceU.take IdealL1DrawsBridge.jJointSrcShp.maskWords =
      idealExtWords (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.2.1 := by
  have hu := congrArg Prod.fst (towerCoins_joint_installed B hdom hsh hx0 W v x cs)
  dsimp only at hu
  erw [hu,towerCoins_u_counts.1]
  exact towerCoins_u_prefix _ _

/-- Every original block fold reads the SAME existing retained U vector, with no caller prefix equality. -/
theorem towerCoins_block_prefix (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    (((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).firstU).take ZkSDRead.gB.uWords =
      idealExtWords ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.2.1 := by
  have hu := congrArg Prod.fst (towerCoins_block_installed B hdom hsh hx0 W v x cs k)
  dsimp only at hu
  erw [hu,towerCoins_u_counts.2]
  exact towerCoins_u_prefix _ _

/-- Actual native first-fold variable counts equal the retained first-rung counts. -/
theorem towerCoins_row_counts :
    IdealL1DrawsBridge.jJointSrcShp.rowVars = ZK60.J.sourceRung.foldShape.k ∧
    ZkSDRead.gB.k = firstRungV2.foldShape.k := by
  decide +kernel

/-- The ORIGINAL joint maskCubeSum is the existing retained uTotal at the SAME canonical coins. -/
theorem towerCoins_joint_scalar (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    maskCubeSum IdealL1DrawsBridge.jJointSrcShp.rowVars
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourceU.take IdealL1DrawsBridge.jJointSrcShp.maskWords) =
      ofK shdP_U shdP_hbij (ZK60.B6b.uTotal ZK60.J.sourceRung.foldShape.k
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.2.1) := by
  erw [towerCoins_joint_prefix B hdom hsh hx0 W v x cs,towerCoins_row_counts.1]
  exact SolB1DTowerFold.towerFold_mask_total _ _ (by decide +kernel)

/-- ALL26 ORIGINAL block first-fold mask scalars equal the SAME retained uTotal values. -/
theorem towerCoins_block_scalar (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin ZK60.J.blocks) :
    maskCubeSum ZkSDRead.gB.k
      ((((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).firstU).take ZkSDRead.gB.uWords) =
      ofK shdP_U shdP_hbij (ZK60.B6b.uTotal firstRungV2.foldShape.k
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.2.1) := by
  erw [towerCoins_block_prefix B hdom hsh hx0 W v x cs k,towerCoins_row_counts.2]
  exact SolB1DTowerFold.towerFold_mask_total _ _ (by decide +kernel)

/-- Component native switch fixture with distinct nonzero pad rows and a nonzero U-pad word. -/
noncomputable def towerCoinsFixtureLater : LaterCoins shdP_K 2 1 1 :=
  (fun i _ => if i.val = 0 then shdP_U else 1,
    (fun i => if i.val = 0 then 1 else 0),fun _ => shdP_U)

/-- Change ONLY the last fresh filler; pads, U and salts stay fixed. -/
noncomputable def towerCoinsFixtureFill (changed : Bool) : Fin 2 → shdP_K :=
  fun i => if changed && (i.val == 1) then 0 else 1

noncomputable def towerCoinsFixture (changed : Bool) : ProverCommit.SwitchCoins :=
  idealSwitchCoins (towerCoinsFixtureFill changed) towerCoinsFixtureLater (fun _ => SolB1DFixedDraws.fixtureOne)

/-- Component witness uses the ORIGINAL native SwitchCoins fields: a nonzero filler,
ordered extension-pad rows, exact U prefix/length, and its original salt function. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ :=
    ((towerCoinsFixture false).unusedWords.getD 1 Fp2.zero).toK shdP_U = 1 ∧
    SolB1DTowerRows.towerRowsMatrix 2 1 (towerCoinsFixture false).freshPads = towerCoinsFixtureLater.1 ∧
    (towerCoinsFixture false).freshU.take 3 = idealExtWords towerCoinsFixtureLater.2.1 ∧
    (towerCoinsFixture false).freshU.length = 4 ∧
    (towerCoinsFixture false).salts 17 = SolB1DFixedDraws.fixtureOne

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(),trivial,?_,?_,?_,?_,?_⟩
  · change ((idealExtWords (fun _ : Fin 2 => (1 : shdP_K))).getD 1 Fp2.zero).toK shdP_U = 1
    rw [SolB1DTowerBase.towerBaseWords_getD _ 1 (by decide),toK_ofK]
  · exact (towerCoins_switch_view (towerCoinsFixtureFill false) towerCoinsFixtureLater (fun _ => SolB1DFixedDraws.fixtureOne)).1
  · exact (towerCoins_switch_view (towerCoinsFixtureFill false) towerCoinsFixtureLater (fun _ => SolB1DFixedDraws.fixtureOne)).2
  · exact (towerCoins_switch_facts (towerCoinsFixtureFill false) towerCoinsFixtureLater (fun _ => SolB1DFixedDraws.fixtureOne)).2.2.1
  · rfl

/-- Changing ONLY the last filler really changes the ORIGINAL native unused-word list. -/
theorem nonVacuity_discriminates :
    (towerCoinsFixture true).unusedWords ≠ (towerCoinsFixture false).unusedWords := by
  intro h
  have he := congrArg (fun w : List Fp2 => (w.getD 1 Fp2.zero).toK shdP_U) h
  change ((idealExtWords (towerCoinsFixtureFill true)).getD 1 Fp2.zero).toK shdP_U =
    ((idealExtWords (towerCoinsFixtureFill false)).getD 1 Fp2.zero).toK shdP_U at he
  rw [SolB1DTowerBase.towerBaseWords_getD _ 1 (by decide),toK_ofK,
    SolB1DTowerBase.towerBaseWords_getD _ 1 (by decide),toK_ofK] at he
  change (0 : shdP_K) = 1 at he
  exact zero_ne_one he

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerCoins
