/-
Original installed source matrices at the actual retained tower data builders.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DEndPayloads
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTowerRows
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSDWords

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerSource

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.HonestClassify ZK60.ProtocolClassify
open ZK60.J ZK60.J.Run ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins JNativeL1View)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.AstParams (astJointRung astJointTail astBlkRung astBlkTail astKs astQs astHostCoeffs)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jAccepts)
open ZK60.Lib.SegmentRun.JHonest.SampleSJ (JConfigPinsS)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSAInst (BPartA)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSDTowAt (towSideAt vJ)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Asm (d2At d2At_pos inpAt inpCast incInp outInp blkInp hdOfAt pubOfV goodAt l2Fix)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Rd (segCs segRhos segBlk)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2TIn (epTot epRdOf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2OutF (outFL1)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DProofValues (viewSlotProof programSlotProof program_proof_segment_view)

open ZK60.B6b
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsSpec JEndpointPcsOpenK JEndpointPcsData)
open ZK60.HonestOpen (liftRow liftRow_getD)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedSaltDagWitness (jL1CoinsEquiv)
open ZK60.Lib.SegmentRun.JPrivacy.B1L1Base (liftB JJointBaseData JBlkBaseData)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DViewProofs (proofCoins)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (asAdm)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dSampleStatic)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerRows (towerRowsMatrix)

/-- Transport changes only tower coin types; joint filler is the original GF function. -/
theorem towerSource_l1_joint_fill {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) :
    (jL1CoinsEquiv hJ hB cs).2.1.1 = cs.2.1.1 := rfl

/-- The joint mask-pair function is unchanged by the exact tower transport. -/
theorem towerSource_l1_joint_pairs {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) :
    (jL1CoinsEquiv hJ hB cs).2.1.2.1 = cs.2.1.2.1 := rfl

/-- Every block retains BOTH original GF fillers. -/
theorem towerSource_l1_block_fill {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) (k : Fin blocks) :
    ((jL1CoinsEquiv hJ hB cs).2.2 k).1 = (cs.2.2 k).1 := rfl

/-- Every block retains the original mask-pair function. -/
theorem towerSource_l1_block_pairs {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) (k : Fin blocks) :
    ((jL1CoinsEquiv hJ hB cs).2.2 k).2.1 = (cs.2.2 k).2.1 := rfl

/-- A cast of the two dependent tail types preserves the entire fixed first-rung coin record. -/
theorem towerSource_cast_head {A C C' T T' : Type} (hC : C = C') (hT : T = T')
    (h : ((A × C) × T) = ((A × C') × T')) (z : (A × C) × T) :
    (Equiv.cast h z).1.1 = z.1.1 := by
  cases hC
  cases hT
  have hh : h = rfl := Subsingleton.elim _ _
  rw [hh]
  rfl

/-- Joint source row pads and both U vectors survive the actual coin TYPE cast. -/
theorem towerSource_l1_joint_head {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) :
    (jL1CoinsEquiv hJ hB cs).2.1.2.2.1.1 = cs.2.1.2.2.1.1 := by
  change (Equiv.cast hJ cs.2.1.2.2).1.1 = _
  let : Fintype (NextIdx (List.map Rung.foldShape [ZK60.J.w2,ZK60.J.w3]) ZK60.J.tower.base.baseShape) := by
    dsimp only [List.map,NextIdx]
    infer_instance
  exact towerSource_cast_head (congrArg (fun n => Fin n → shdP_K) (AstParams.rung_fill_eq rJ rJ'))
    (AstParams.chain_coins_eq tJ tJ') hJ cs.2.1.2.2

/-- Every block's first-rung row pads and both U vectors survive the same TYPE cast. -/
theorem towerSource_l1_block_head {E : JEndpointPcsSpec}
    {rJ rJ' : JJointFirstRung} {tJ tJ' : JJointTailChain}
    {rB rB' : Fin blocks → JBlkFirstRung} {tB tB' : Fin blocks → JBlkTailChain}
    (hJ : (ChainAt.cons rJ tJ).Coins = (ChainAt.cons rJ' tJ').Coins)
    (hB : ∀ k, (ChainAt.cons (rB k) (tB k)).Coins = (ChainAt.cons (rB' k) (tB' k)).Coins)
    (cs : JNativeL1Coins E rJ tJ rB tB) (k : Fin blocks) :
    ((jL1CoinsEquiv hJ hB cs).2.2 k).2.2.1.1 = (cs.2.2 k).2.2.1.1 := by
  change (Equiv.cast (hB k) (cs.2.2 k).2.2).1.1 = _
  let : Fintype (NextIdx (List.map Rung.foldShape [w2V2,w3V2]) baseV2.baseShape) := by
    dsimp only [List.map,NextIdx]
    infer_instance
  exact towerSource_cast_head (congrArg (fun n => Fin n → shdP_K) (AstParams.rung_fill_eq (rB k) (rB' k)))
    (AstParams.chain_coins_eq (tB k) (tB' k)) (hB k) (cs.2.2 k).2.2

/-- Exact row-major lookup in an arbitrary rectangular native word array. -/
theorem towerSource_flat_getD {A : Type} (dflt : A) (Q : ℕ) :
    ∀ (r : ℕ) (f : Fin r → Fin Q → A) (i : Fin r) (j : Fin Q),
      ((List.ofFn fun a => List.ofFn (f a)).flatten).getD (i.val * Q + j.val) dflt = f i j
  | 0, _, i, _ => Fin.elim0 i
  | r + 1, f, i, j => by
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      rw [List.getD_append _ _ dflt j.val (by rw [List.length_ofFn]; exact j.isLt),
        List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    · rw [List.getD_append_right _ _ dflt (a.succ.val * Q + j.val)
        (by rw [List.length_ofFn]; simp only [Fin.val_succ,Nat.add_mul,Nat.one_mul]; omega),List.length_ofFn]
      have hn : a.succ.val * Q + j.val - Q = a.val * Q + j.val := by
        simp only [Fin.val_succ,Nat.add_mul,Nat.one_mul]
        omega
      rw [hn,towerSource_flat_getD dflt Q r]

/-- Installed base pad words are the base-coordinate projection used by the existing retained view. -/
theorem towerSource_pad_word (z : shdP_K) :
    algebraMap GF shdP_K ((ofK shdP_U shdP_hbij z).c0.toGF) = B1Shear.basePad z := by
  have hs : Function.surjInv shdP_hbij.2 z = (Equiv.ofBijective _ shdP_hbij).symm z := by
    apply (Equiv.ofBijective _ shdP_hbij).injective
    rw [Equiv.apply_symm_apply]
    exact Function.surjInv_eq shdP_hbij.2 z
  simp only [ofK,Fp.toGF_ofGF,B1Shear.basePad,hs]

/-- Native base-word row order is precisely the GF-to-extension lift used by D1. -/
theorem towerSource_base_matrix (r n : ℕ) (src : List Fp) :
    towerRowsMatrix r n (src.map Fp2.fromBase) =
      fun i j => algebraMap GF shdP_K ((src.getD (i.val * n + j.val) Fp.zero).toGF) := by
  funext i j
  change ((liftRow src).getD _ Fp2.zero).toK shdP_U = _
  rw [liftRow_getD,Fp2.toK_fromBase]

/-- ALL source-pad rows use the exact basePad matrix in padsCoinsVia. -/
theorem towerSource_pad_matrix {r Q : ℕ} (p : Fin r → Fin Q → shdP_K) :
    towerRowsMatrix r Q ((DeployedV2.idealBaseWords p).map Fp2.fromBase) =
      fun i j => B1Shear.basePad (p i j) := by
  rw [towerSource_base_matrix]
  funext i j
  unfold DeployedV2.idealBaseWords
  rw [towerSource_flat_getD Fp.zero Q r]
  exact towerSource_pad_word (p i j)

/-- The original prepared source read as its base-field matrix. -/
def towerSource_joint_base (prep : PreparedPairSource) (fill : Fin pairFillerCount → Fp) : JJointBaseData :=
  fun i j => ((prep.filled fill).getD (i.val * width + j.val) Fp.zero).toGF

/-- Normalize the census builder before transporting the original source fields. -/
theorem towerSource_buildOf (msg : List Fp) (hm : msg.length = planes * width)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF) :
    ZkSDJCen.buildOf msg hm m f = towerSource_joint_base (ZkSDJCen.prepOf msg hm m) (Fp.ofGF ∘ f) := rfl

/-- The joint census builder is read one field at a time, before instantiating large native arrays. -/
theorem towerSource_joint_field {Dt : Type} (u : ℕ → Dig) (b : ℕ)
    (Sel : Fin sites → ZkSDJCen.SiteSel) (hsel : ∀ i, ZkSDJCen.SelOk (Sel i))
    (msg : Dt → List Fp) (hmsg : ∀ d, (msg d).length = planes * width)
    (y : Dt) (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF) :
    (ZkSDJCen.jointCensusOf u b Sel hsel msg hmsg).buildJ y m f =
      ZkSDJCen.buildOf (msg y) (hmsg y) m f := rfl

/-- Endpoint attachment preserves the source builder of the same joint census. -/
theorem towerSource_D1_joint {Vs : Unit → Type} {Dts : ℕ → Type}
    {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : ZkSDAsm.TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (vd : ℕ) → JEndpointPcsData (Dts vd) E ks)
    (W : Unit) (v : Vs W) (vd : ℕ) (y : Dts vd)
    (m : Fin sites → GF × GF) (f : Fin pairFillerCount → GF) :
    (S.D1 ep W v vd).buildJ y m f = (S.J W v vd).buildJ y m f := rfl

/-- Endpoint attachment preserves every original block census source builder. -/
theorem towerSource_D1_block {Vs : Unit → Type} {Dts : ℕ → Type}
    {E : JEndpointPcsSpec} {ks : JEndpointPcsOpenK} (S : ZkSDAsm.TowSide Vs Dts)
    (ep : (W : Unit) → Vs W → (vd : ℕ) → JEndpointPcsData (Dts vd) E ks)
    (W : Unit) (v : Vs W) (vd : ℕ) (k : Fin blocks) (y : Dts vd)
    (m : Fin TowerView.blkTowerSites → GF × GF) (f : NativeSourceAndTrace.OneBlkSourceFill) :
    (S.D1 ep W v vd).buildB k y m f = (S.Bk W v vd k).build y m f := rfl

variable {Hdr PB Theta : Type} {L : ℕ} {hL : 2 ^ 20 ≤ L}
  {R : ClassifyRunPublicP shieldS0} {hR : ShieldU1Run R} {hW : ∀ b ∈ R.blks, b.pub.Valid}
  {hIn : R.inp.Valid} {hOut : R.out.Valid} {cfg : JDeployedConfigS Hdr PB Theta R} {dBase : ShieldSample.Draws}
  {rJ : JJointFirstRung} {tJ : JJointTailChain} {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}
  (B : BPartA (Hdr:=Hdr) (PB:=PB) (Θ:=Theta) L hL R hR hW hIn hOut cfg dBase rJ tJ rB tB)
  (hdom : (startMsg cfg.domain).length ≤ L)
  (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L) (hx0 : Nonempty (JAdmInput R))
  (hPins : JConfigPinsS R cfg) (W : Unit) (v : Fin (B.FM W).k → Dig)

/-- The exact DPartA transport retains the joint filler and mask pairs together. -/
theorem towerSource_joint_coins (cs : JFullSaltedCoins rJ tJ rB tB) :
    (proofCoins B hdom hsh hx0 W v cs).2.1.1 = cs.1.1.2.1.1 ∧
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.1 = cs.1.1.2.1.2.1 :=
  ⟨towerSource_l1_joint_fill _ _ _,towerSource_l1_joint_pairs _ _ _⟩

/-- Both block fillers and the pair function survive the SAME canonical transport. -/
theorem towerSource_block_coins (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1 = (cs.1.1.2.2 k).1 ∧
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1 = (cs.1.1.2.2 k).2.1 :=
  ⟨towerSource_l1_block_fill _ _ _ k,towerSource_l1_block_pairs _ _ _ k⟩

/-- The actual DPartA transport preserves joint row pads and U vectors. -/
theorem towerSource_joint_head (cs : JFullSaltedCoins rJ tJ rB tB) :
    (proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1 = cs.1.1.2.1.2.2.1.1 :=
  towerSource_l1_joint_head _ _ _

/-- The actual DPartA transport preserves every block's row pads and U vectors. -/
theorem towerSource_block_head (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1 = (cs.1.1.2.2 k).2.2.1.1 :=
  towerSource_l1_block_head _ _ _ k

/-- Original joint sample pads come from the original full coins. -/
theorem towerSource_joint_pads_native (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourcePads =
      DeployedV2.idealBaseWords cs.1.1.2.1.2.2.1.1.1 := by
  unfold dSampleStatic
  dsimp only [ShieldSample.fromAdmissible]
  exact DeployedV2.jInstallFullSaltedDrawsS_jointPads dBase cs

/-- Original block A/H pad lists are the two consecutive slices of one source-pad array. -/
theorem towerSource_block_pads_native (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).aPads ++
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).hPads =
      DeployedV2.idealBaseWords (cs.1.1.2.2 k).2.2.1.1.1 := by
  unfold dSampleStatic
  dsimp only
  rw [ZkSDBRaw.fromAdm_middle]
  dsimp only [NativeWiring.blockOfWitness,DeployedV2.jInstallFullSaltedDrawsS,DeployedV2.jInstallSourcePads]
  exact List.take_append_drop _ _

/-- The original joint pad matrix IS the first-row matrix of padsCoinsVia basePad
at the exact transported coins, with no caller pad-equality premise. -/
theorem towerSource_joint_pads (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) :
    towerRowsMatrix sourceRung.foldShape.r sourceRung.foldShape.Q
      ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).joint.sourcePads.map Fp2.fromBase) =
      fun i j => B1Shear.basePad ((proofCoins B hdom hsh hx0 W v cs).2.1.2.2.1.1.1 i j) := by
  rw [towerSource_joint_pads_native]
  have hh := congrArg Prod.fst (towerSource_joint_head B hdom hsh hx0 W v cs)
  rw [hh]
  exact towerSource_pad_matrix _

/-- ALL block source-pad matrices agree with the first-row matrix of padsCoinsVia basePad. -/
theorem towerSource_block_pads (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    towerRowsMatrix firstRungV2.foldShape.r firstRungV2.foldShape.Q
      ((((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).aPads ++
        ((dSampleStatic R hR hW hIn hOut cfg dBase x cs).middle k).hPads).map Fp2.fromBase) =
      fun i j => B1Shear.basePad (((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.2.1.1.1 i j) := by
  rw [towerSource_block_pads_native]
  have hh := congrArg Prod.fst (towerSource_block_head B hdom hsh hx0 W v cs k)
  rw [hh]
  exact towerSource_pad_matrix _

/-- Read the message FUNCTION before applying it to the native trajectory. -/
theorem towerSource_readers_message :
    (ZkSDTowAt.jReadersAt B hdom hsh hx0).msg = ZkSDMsg.jointMsgOf R hR hW hIn := by
  unfold ZkSDTowAt.jReadersAt
  with_reducible rfl

variable (vd : ℕ) (ha : goodAt B hdom hsh hx0 W v) (y : AdmissibleFor R vd)

include ha in
/-- At the original full coins, the actual D1 joint source is the original prepared source.
No source or message equality is requested from the caller. -/
theorem towerSource_joint_build (cs : JFullSaltedCoins rJ tJ rB tB) :
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
      (proofCoins B hdom hsh hx0 W v cs).2.1.2.1
      (proofCoins B hdom hsh hx0 W v cs).2.1.1 =
    fun i j =>
      (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared.filled
        (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).unusedJoint)
        |>.getD (i.val * width + j.val) Fp.zero).toGF := by
  rw [towerSource_D1_joint,ZkSDTowAt.towSideAt_J_pos B hdom hsh hx0 W v vd ha]
  rw [towerSource_joint_field]
  obtain ⟨hf,hp⟩ := towerSource_joint_coins B hdom hsh hx0 W v cs
  rw [hf,hp]
  have hprep := ZkSDWords.dss_prepared R hR hW hIn hOut cfg dBase vd y cs
  have hfill := ZkSDWords.dss_unusedJoint R hR hW hIn hOut cfg dBase (asAdm y) cs
  change (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared = _ at hprep
  rw [towerSource_buildOf]
  change _ = towerSource_joint_base
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared
    (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).unusedJoint
  apply congrArg₂ towerSource_joint_base
  · apply ZkSDWords.prep_ext
    · rw [ZkSDWords.prepOf_message]
      have hm := congrArg PreparedPairSource.message hprep
      rw [ZkSDWords.prepOf_message] at hm
      exact (congrFun (congrFun (towerSource_readers_message B hdom hsh hx0) vd) y).trans hm.symm
    · have hp0 := congrArg PreparedPairSource.pairs hprep.symm
      simpa only [ZkSDWords.prepOf_pairs] using hp0
  · exact hfill.symm

include ha in
/-- All logical joint rows and columns match the existing retained lifted builder. -/
theorem towerSource_joint_matrix (cs : JFullSaltedCoins rJ tJ rB tB) :
    towerRowsMatrix sourceRung.foldShape.r sourceRung.foldShape.n
      (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared.filled
        (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).unusedJoint).map Fp2.fromBase) =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.1
        (proofCoins B hdom hsh hx0 W v cs).2.1.1) := by
  rw [towerSource_joint_build B hdom hsh hx0 hPins W v vd ha y cs]
  exact towerSource_base_matrix _ _ _

include ha in
/-- The original A/H packed union is the actual D1 block builder at its public H draws. -/
theorem towerSource_block_build (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    ((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
      ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1
      ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1 =
    ZkSDBCen.buildU ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).a
      (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).h
        (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k)) := by
  rw [towerSource_D1_block,ZkSDTowAt.towSideAt_Bk_pos B hdom hsh hx0 W v vd k ha]
  obtain ⟨hf,hp⟩ := towerSource_block_coins B hdom hsh hx0 W v cs k
  simp only [ZkSDBCen.blkCensusOf]
  rw [hf,hp]
  exact ZkSDWords.blk_build R hR hW hIn hOut cfg dBase rJ tJ rB tB hx0 (vJ B W v) k vd y cs
    (ZkSDBSel.blkSelOf_ok L hL R hR hW hIn hOut cfg hdom hsh dBase hx0 (vJ B W v) ha k) _

include ha in
/-- Every original A/H union matrix has the exact retained base lift, including all fillers. -/
theorem towerSource_block_matrix (cs : JFullSaltedCoins rJ tJ rB tB) (k : Fin blocks) :
    towerRowsMatrix firstRungV2.foldShape.r firstRungV2.foldShape.n
      ((ZkSDBCen.unionW ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).a
        (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).h
          (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))).map Fp2.fromBase) =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1) := by
  rw [towerSource_block_build B hdom hsh hx0 hPins W v vd ha y cs k]
  exact towerSource_base_matrix _ _ _

include ha in
/-- Joint and ALL26 block source matrices hold at one original coin tuple and answer vector. -/
theorem towerSource_all (cs : JFullSaltedCoins rJ tJ rB tB) :
    towerRowsMatrix sourceRung.foldShape.r sourceRung.foldShape.n
      (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).prepared.filled
        (dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).unusedJoint).map Fp2.fromBase) =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildJ y
        (proofCoins B hdom hsh hx0 W v cs).2.1.2.1
        (proofCoins B hdom hsh hx0 W v cs).2.1.1) ∧
    ∀ k : Fin blocks, towerRowsMatrix firstRungV2.foldShape.r firstRungV2.foldShape.n
      ((ZkSDBCen.unionW ((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).a
        (((dSampleStatic R hR hW hIn hOut cfg dBase (asAdm y) cs).middle k).h
          (ZkSDBDat.blkBgaAt (extend (vJ B W v)) k))).map Fp2.fromBase) =
      liftB (((towSideAt B hdom hsh hx0).D1 (epTot B hdom hsh hPins) W v vd).buildB k y
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).2.1
        ((proofCoins B hdom hsh hx0 W v cs).2.2 k).1) :=
  ⟨towerSource_joint_matrix B hdom hsh hx0 hPins W v vd ha y cs,
    fun k => towerSource_block_matrix B hdom hsh hx0 hPins W v vd ha y cs k⟩

/-- Component fixture: a visible nonzero source word and a genuinely nonzero extension pad
whose installed base-coordinate word is zero. Final honest-S non-vacuity is reused elsewhere. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Fp2
  premises words := words = [Fp.zero,Fp.one].map Fp2.fromBase
  honestAccepts words :=
    towerRowsMatrix 1 2 words ⟨0,by decide⟩ ⟨1,by decide⟩ = 1 ∧
    towerRowsMatrix 1 1 ((DeployedV2.idealBaseWords (fun _ : Fin 1 => fun _ : Fin 1 => shdP_U)).map Fp2.fromBase) =
      (fun _ _ => 0) ∧ shdP_U ≠ 0

/-- The component retains actual source data and applies precisely the deployed pad projection. -/
theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨[Fp.zero,Fp.one].map Fp2.fromBase,rfl,?_,?_,B1Shear.shdP_U_ne_zero⟩
  · norm_num [towerRowsMatrix,Fp2.toK_fromBase,Fp.one,Fp.toGF]
  · rw [towerSource_pad_matrix]
    simp only [B1Shear.basePad_U]

/-- Altering a native source word changes this reader; the law does not erase source data. -/
theorem nonVacuity_discriminates :
    towerRowsMatrix 1 1 ([Fp.zero].map Fp2.fromBase) ≠
      towerRowsMatrix 1 1 ([Fp.one].map Fp2.fromBase) := by
  intro h
  have hx := congrFun (congrFun h ⟨0,by decide⟩) ⟨0,by decide⟩
  simp only [towerRowsMatrix,List.map_cons,List.map_nil,List.getD_cons_zero,
    Nat.zero_mul,Nat.zero_add,Fp2.toK_fromBase] at hx
  norm_num [Fp.zero,Fp.one,Fp.toGF] at hx

/-- Replacing the installed base projection by the extension coin itself is observably false. -/
theorem nonVacuity_pad_discriminates :
    towerRowsMatrix 1 1 ((DeployedV2.idealBaseWords (fun _ : Fin 1 => fun _ : Fin 1 => shdP_U)).map Fp2.fromBase) ≠
      (fun _ _ => shdP_U) := by
  intro h
  rw [towerSource_pad_matrix] at h
  have hh := congrFun (congrFun h ⟨0,by decide⟩) ⟨0,by decide⟩
  exact B1Shear.shdP_U_ne_zero ((B1Shear.basePad_U.symm).trans hh).symm

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTowerSource
