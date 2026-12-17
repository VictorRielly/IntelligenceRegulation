/-
Route (b1), D110, piece [D], `D2`: the block segments' SELECTED slots (`21` on lane `.input`, `22` on lane `.output`)
and the block segments' `hf` / `hstd` fields at every admissible input and every Level-1 coin.

At a selected slot J's installed slot polynomial reads the selected table from the plane the stage's lane site holds
(the honest trajectory state of the input, `planeIsOut_site`) with the Level-1 pair coin at that site as its own-round
mask word. `BlkIoJ.io_poly_eq` (the plane bridge, through `PlaneTermJ`) makes it the legacy W16R2 slot polynomial at
endpoint rows `32` on a ghost boundary table whose mask rows hold the pair's limbs; the legacy lemmas then give the
individual degree and the vanishing cube sum (the selected slots are standalone). The pair is canonical at EVERY
Level-1 coin (`pairAt_canon`), and the plane holds the block's input / output state at every input, so no coin or
input is excluded.

* `blk_io21_facts`, `blk_io22_facts` (generic, at the normal form `pJV`); **`jBlk_io_facts`** (J's own block
  parameters and log);
* `pairAt_canon`, `blkPlane_in`, `blkPlane_out`; **`blkPolyL1_io`** (slots `21`, `22` of `blkPolyL1` at every input
  and Level-1 coin, from `define` success);
* `indDeg_castN`, `kind_sa`; **`blkFL1_facts`**: the `hf` and `hstd` fields of every block segment.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): slots `21`, `22` are standalone and selected at block `0`; failure
control (`nonVacuity_discriminates`): slot `20` is not selected.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2BlkH
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoWireJ

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J
open ZK60.J.Run hiding jBlkLen
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TA blkU1TH blkU1Cs shdU1_layer shdU1_blkPub shdU1_blkState
  shdU1_blkState_i16 shdU1_bndTable_spec blkU1_slot_indDeg blkU1_slot21_cubeSum blkU1_slot22_cubeSum)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.Block (BlockPublic i16)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (ShieldInstance CompactBlockCoins)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (PlaneIsOut)
open ZK60.Lib.SegmentRun.JHonest.BlkIoJ (ghostBndU1 ghostTBU1 io_poly_eq io_define32 cs_io21 cs_io22)
open ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ (planeIsOut_site blk_site_in blk_site_out blk_sel21 blk_sel22)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.NativeSourceAndTrace (JNativeL1Coins)
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jInstalledEpSpec)
open ZK60.Lib.SegmentRun.JPrivacy.TerminalBridge (pairToFp2_canon)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (dInstStatic)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRunC (shieldBad)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (DefOk loopDf_spec)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2InC (withV slotPolynomial_withV)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2IncF (incCfg dInst_stmt pairsL1 srcL1 incTraj)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkF (pJV blk_lt jMid_withV jMid_endpointLogN)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkG (blkSeg segOf_ns blkBgaU blkB0 blkHistU blkDfU blkPolyL1 blkN_eq blkD_eq
  pairAt blkW blkPlaneL1 blkPolyL1_unsel)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkH (blkFL1 selected_none)

/-! ## 1. The selected slots at the normal form (generic) -/

section Generic

variable (tag : MTag) (ioIn ioOut : ℕ)
  (co : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
  (mv : (HIn → Dig) → Dig → List Block.MaskFunctional → Block.MaskOpening → Tr → Except String Tr)
  (pv : (HIn → Dig) → Cm → Dig → List Block.ZClaim → Block.OpeningZk → Tr → Except String Tr)

/-- **Slot `21` (selected, lane `.input`) at the normal form**: individual degree and a vanishing cube sum, at a plane
holding the block's input state and any canonical pair. -/
theorem blk_io21_facts (hxIn : ∀ p, i16 (xIn p)) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14).define 21 hist dr = .ok df)
    (plane : Lane → List Fp) (hfit : 2 ^ 19 ≤ (plane .input).length) (hPl : PlaneIsOut xIn (plane .input))
    (pair : Fp2) (hpair : pair.Canon) :
    IndDegLE (slotD (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 21)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14)
          (blkRdJ w rnd c hist) (some .input) plane pair 21 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
        (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14) (blkRdJ w rnd c hist) (some .input) plane pair 21
        df) = 0 := by
  have hdf' : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define 21 hist dr = .ok df := hdf
  have hd32 := io_define32 tag ioIn ioOut co 21 hist dr df hdf'
  rw [slotPolynomial_withV, io_poly_eq tag ioIn ioOut co w rnd c 21 (Or.inl rfl) .input rfl hist xIn pair hpair
    (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
      (ghostTBU1 xIn pair) tbE) (fun _ => rfl) (cs_io21 _ _ _ _) plane hfit hPl dr df hdf']
  exact ⟨blkU1_slot_indDeg tag 32 32 co w (ghostTBU1 xIn pair) tbE (ghostBlkRnd rnd c) _ 21 (by norm_num) hist dr _
    hd32, blkU1_slot21_cubeSum tag 32 32 co w (ghostTBU1 xIn pair) tbE (ghostBlkRnd rnd c) _
    (shdU1_bndTable_spec xIn (ghostBndU1 pair)) hxIn hist dr _ hd32⟩

/-- **Slot `22` (selected, lane `.output`) at the normal form**: individual degree and a vanishing cube sum, at a
plane holding the block's output state and any canonical pair. -/
theorem blk_io22_facts (hxOut : ∀ p, i16 (xOut p)) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14).define 22 hist dr = .ok df)
    (plane : Lane → List Fp) (hfit : 2 ^ 19 ≤ (plane .output).length) (hPl : PlaneIsOut xOut (plane .output))
    (pair : Fp2) (hpair : pair.Canon) :
    IndDegLE (slotD (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 22)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14)
          (blkRdJ w rnd c hist) (some .output) plane pair 22 df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
        (atLog (pJV tag ioIn ioOut co (Ly := Ly) (Pb := Pb) mv pv) 14) (blkRdJ w rnd c hist) (some .output) plane pair
        22 df) = 0 := by
  have hdf' : (shdU1_blkParams tag ioIn ioOut co Ly Pb).define 22 hist dr = .ok df := hdf
  have hd32 := io_define32 tag ioIn ioOut co 22 hist dr df hdf'
  rw [slotPolynomial_withV, io_poly_eq tag ioIn ioOut co w rnd c 22 (Or.inr rfl) .output rfl hist xOut pair hpair
    (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
      tbE (ghostTBU1 xOut pair)) (fun _ => rfl) (cs_io22 _ _ _ _) plane hfit hPl dr df hdf']
  exact ⟨blkU1_slot_indDeg tag 32 32 co w tbE (ghostTBU1 xOut pair) (ghostBlkRnd rnd c) _ 22 (by norm_num) hist dr _
    hd32, blkU1_slot22_cubeSum tag 32 32 co w tbE (ghostTBU1 xOut pair) (ghostBlkRnd rnd c) _
    (shdU1_bndTable_spec xOut (ghostBndU1 pair)) hxOut hist dr _ hd32⟩

end Generic

/-! ## 2. At J's own block parameters -/

/-- **The selected block slots at J's own block parameters and log**: individual degree and a vanishing cube sum. -/
theorem jBlk_io_facts (P : ShieldInstance) {R : ClassifyRunPublicP shieldS0} (hS : P.statement = R)
    (hR : ShieldU1Run R) (k : Fin blocks) {xIn xOut : shieldS0.Pos → ℤ}
    (w : BlkU1Witness (shdU1_layer k.val (blk_lt k)) (shdU1_blkPub R hR k.val (blk_lt k)) xIn xOut)
    (hxIn : ∀ p, i16 (xIn p)) (hxOut : ∀ p, i16 (xOut p))
    (rnd : BlkU1Rand) (c : CompactBlockCoins) (s : ℕ) (hs : s = 21 ∨ s = 22) (hist : Hist) (dr : List Fp2)
    (df : SlotDef)
    (hdf : (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN).define s hist dr =
      .ok df)
    (plane : Lane → List Fp) (hfitI : 2 ^ 19 ≤ (plane .input).length) (hPlI : PlaneIsOut xIn (plane .input))
    (hfitO : 2 ^ 19 ≤ (plane .output).length) (hPlO : PlaneIsOut xOut (plane .output))
    (pair : Fp2) (hpair : pair.Canon) :
    IndDegLE (slotD ((shieldConfigR lrV2 P).middle k) s)
        (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
          (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
          (blkRdJ w rnd c hist) (ZK60.J.Blk.selected k.val s) plane pair s df) ∧
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij
        (atLog ((shieldConfigR lrV2 P).middle k) ((shieldConfigR lrV2 P).middle k).endpointLogN)
        (blkRdJ w rnd c hist) (ZK60.J.Blk.selected k.val s) plane pair s df) = 0 := by
  rw [jMid_endpointLogN P k] at hdf ⊢
  rw [jMid_withV P hS hR k] at hdf ⊢
  rcases hs with rfl | rfl
  · rw [blk_sel21 k]
    exact blk_io21_facts _ _ _ _ w rnd c _ _ hxIn hist dr df hdf plane hfitI hPlI pair hpair
  · rw [blk_sel22 k]
    exact blk_io22_facts _ _ _ _ w rnd c _ _ hxOut hist dr df hdf plane hfitO hPlO pair hpair

/-! ## 3. Slots `21`, `22` of `blkPolyL1` -/

section Objects

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The pair at any stage lane is canonical at every Level-1 coin. -/
theorem pairAt_canon (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (st : Stage) (ln : Option Lane) :
    (pairAt ω₁ st ln).Canon := by
  unfold pairAt
  rcases ln with _ | l
  · exact Fp2.canon_zero
  · dsimp only
    rcases st.site l with _ | i
    · exact Fp2.canon_zero
    · dsimp only
      split_ifs
      · exact pairToFp2_canon _
      · exact Fp2.canon_zero

end Objects

section Blocks

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- Block `k`'s input lane plane holds the block's input state and fits. -/
theorem blkPlane_in (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (k : Fin blocks) :
    PlaneIsOut (shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ ⟨k.val, by have := blk_lt k; omega⟩)
        (blkPlaneL1 hR hWeights hIn vd e ω₁ k .input) ∧
      2 ^ 19 ≤ (blkPlaneL1 hR hWeights hIn vd e ω₁ k .input).length := by
  have hb := blk_lt k
  have hpl := planeIsOut_site (shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ ⟨k.val, by omega⟩)
    (incTraj hR hWeights hIn vd e) (pairsL1 ω₁) (2 * k.val + 1)
    (by show (2 * k.val + 1) / 2 < planes; unfold planes blocks; omega)
    (fun p => congrArg (fun i => shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ i p)
      (Fin.ext (by show (2 * k.val + 1) / 2 = k.val; omega)))
  have hplane : blkPlaneL1 hR hWeights hIn vd e ω₁ k .input =
      OwnedSlot.sourcePlane (srcL1 (incTraj hR hWeights hIn vd e) ω₁) (2 * k.val + 1) := by
    unfold blkPlaneL1 ConcreteSlots.scheduledPlane
    rw [blk_site_in k]
  rw [hplane]
  exact hpl

/-- Block `k`'s output lane plane holds the block's output state and fits. -/
theorem blkPlane_out (vd : ℕ) (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB)
    (k : Fin blocks) :
    PlaneIsOut (shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ ⟨k.val + 1, by have := blk_lt k; omega⟩)
        (blkPlaneL1 hR hWeights hIn vd e ω₁ k .output) ∧
      2 ^ 19 ≤ (blkPlaneL1 hR hWeights hIn vd e ω₁ k .output).length := by
  have hb := blk_lt k
  have hpl := planeIsOut_site (shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ ⟨k.val + 1, by omega⟩)
    (incTraj hR hWeights hIn vd e) (pairsL1 ω₁) (2 * (k.val + 1))
    (by show (2 * (k.val + 1)) / 2 < planes; unfold planes blocks; omega)
    (fun p => congrArg (fun i => shdU1_blkState R hR hWeights hIn e.1 ⟨vd, e.2⟩ i p)
      (Fin.ext (by show (2 * (k.val + 1)) / 2 = k.val + 1; omega)))
  have hplane : blkPlaneL1 hR hWeights hIn vd e ω₁ k .output =
      OwnedSlot.sourcePlane (srcL1 (incTraj hR hWeights hIn vd e) ω₁) (2 * (k.val + 1)) := by
    unfold blkPlaneL1 ConcreteSlots.scheduledPlane
    rw [blk_site_out k]
  rw [hplane]
  exact hpl

/-- **Slots `21`, `22` of J's installed block slot polynomial at every input and Level-1 coin**: individual degree and
a vanishing cube sum, from `define` success. -/
theorem blkPolyL1_io (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : ℕ) (ht : t = 21 ∨ t = 22) :
    IndDegLE (slotD ((incCfg cfg vd).middle k) t) (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t) ∧
      cubeSum (blkPolyL1 hR hWeights hIn cfg dBase l2₀ vd e ω₁ u k t) = 0 := by
  have hd := loopDf_spec (hdef t (by omega))
  rw [Nat.zero_add] at hd
  have hx : (classifyModelP R).admissible e.1 := ⟨vd, e.2⟩
  have hi16 := shdU1_blkState_i16 R hR hWeights hIn e.1 hx
  obtain ⟨hPlI, hfitI⟩ := blkPlane_in hR hWeights hIn vd e ω₁ k
  obtain ⟨hPlO, hfitO⟩ := blkPlane_out hR hWeights hIn vd e ω₁ k
  unfold blkPolyL1
  exact jBlk_io_facts (dInstStatic cfg vd) (dInst_stmt cfg vd) hR k (blkW hR hWeights hIn vd e k) (hi16 _) (hi16 _)
    ((ZkSD2BlkG.drL1 dBase l2₀ ω₁).block k) ((ZkSD2BlkG.drL1 dBase l2₀ ω₁).compact k) t ht (blkHistU cfg vd u k t) _
    (blkDfU cfg vd u k t) hd (blkPlaneL1 hR hWeights hIn vd e ω₁ k) hfitI hPlI hfitO hPlO
    (pairAt ω₁ (.block k.val) (ZK60.J.Blk.selected k.val t)) (pairAt_canon _ _ _)

end Blocks

/-! ## 4. The block segments' `hf` and `hstd` -/

theorem indDeg_castN {n m : ℕ} (h : n = m) (d : ℕ) (Q : (Fin n → shdP_K) → shdP_K) (hQ : IndDegLE d Q) :
    IndDegLE d (fun z : Fin m → shdP_K => Q (fun i => z (Fin.cast h i))) := by
  subst h
  exact hQ

/-- A standalone block segment slot is `3`, `19`, `20`, `21` or `22`. -/
theorem kind_sa (k : Fin blocks) (t : Fin (shdSegNS (blkSeg k))) (h : shdSegKind (blkSeg k) t = .standalone) :
    t.val = 3 ∨ t.val = 19 ∨ t.val = 20 ∨ t.val = 21 ∨ t.val = 22 := by
  have ht : t.val < 23 := by
    have h1 := t.isLt
    have h2 := segOf_ns k
    omega
  have hb := blk_lt k
  have h' : ZK60.Exec.Slot.W16R2.kindOf t.val = .standalone := by
    unfold shdSegKind at h
    rw [dite_eq_right (by simp [blkSeg]), dite_eq_right (by simp [blkSeg]; omega)] at h
    exact h
  have hall : ∀ t : Fin 23, ZK60.Exec.Slot.W16R2.kindOf t.val = .standalone →
      t.val = 3 ∨ t.val = 19 ∨ t.val = 20 ∨ t.val = 21 ∨ t.val = 22 := by decide
  exact hall ⟨t.val, ht⟩ h'

section Seg

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (hR : ShieldU1Run R)
  (hWeights : ∀ b ∈ R.blks, b.pub.Valid) (hIn : R.inp.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
  (dBase : ShieldSample.Draws) (l2₀ : ShdL2Coins GF shdP_K shdP_L2Spec)
  {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- **`hf` and `hstd` of block `k`'s segment** at every input, Level-1 coin and slot, from the code's block guard and
`define` success. -/
theorem blkFL1_facts (vd : ℕ) (u : ℕ → Dig) (k : Fin blocks)
    (hbad : shieldBad (dInstStatic cfg vd) k (blkBgaU u k) = false)
    (hdef : ∀ j, j < 23 → DefOk ((incCfg cfg vd).middle k) (fun _ => ((incCfg cfg vd).middle k).endpointLogN) u
      (blkBgaU u k).1 (blkBgaU u k).2.1 (blkBgaU u k).2.2 [] (blkB0 k) 0 j)
    (e : AdmissibleFor R vd) (ω₁ : JNativeL1Coins jInstalledEpSpec rJ tJ rB tB) (t : Fin (shdSegNS (blkSeg k))) :
    IndDegLE ((shdP_L2Spec (blkSeg k)).d t) (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k t) ∧
      (shdSegKind (blkSeg k) t = .standalone → cubeSum (blkFL1 hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k t) = 0) := by
  have ht : t.val < 23 := by
    have h1 := t.isLt
    have h2 := segOf_ns k
    omega
  have hD := blkD_eq (dInstStatic cfg vd) k t
  have hcs := ZkSD2BlkH.blkFL1_cubeSum hR hWeights hIn cfg dBase l2₀ vd u e ω₁ k t
  by_cases hio : t.val = 21 ∨ t.val = 22
  · obtain ⟨h1, h2⟩ := blkPolyL1_io hR hWeights hIn cfg dBase l2₀ vd u k hdef e ω₁ t.val hio
    rw [hD] at h1
    refine ⟨?_, fun _ => by rw [hcs]; exact h2⟩
    unfold blkFL1
    exact indDeg_castN _ _ _ h1
  · have hsel := selected_none k.val t.val (fun h => hio (Or.inl h)) (fun h => hio (Or.inr h))
    obtain ⟨h1, h2⟩ := blkPolyL1_unsel hR hWeights hIn cfg dBase l2₀ vd u k hbad hdef e ω₁ t.val ht hsel
    rw [hD] at h1
    refine ⟨?_, fun hk => ?_⟩
    · unfold blkFL1
      exact indDeg_castN _ _ _ h1
    · rw [hcs]
      rcases kind_sa k t hk with h | h | h | h | h
      · exact h2 (Or.inl h)
      · exact h2 (Or.inr (Or.inl h))
      · exact h2 (Or.inr (Or.inr h))
      · exact absurd (Or.inl h) hio
      · exact absurd (Or.inr h) hio

end Seg

/-! ## 5. Non-vacuity -/

/-- Premise: the slot is `21` or `22`. Honest: it is standalone and selected at block `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ULift ℕ
  premises s := s.down = 21 ∨ s.down = 22
  honestAccepts s := ZK60.Exec.Slot.W16R2.kindOf s.down = .standalone ∧ (ZK60.J.Blk.selected 0 s.down).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨21⟩, Or.inl rfl, by decide, ?_⟩
  rw [blk_sel21 ⟨0, by decide⟩]
  rfl

/-- **Failure control**: slot `20` is not selected. -/
theorem nonVacuity_discriminates : ZK60.J.Blk.selected 0 20 = none :=
  selected_none 0 20 (by decide) (by decide)

end ZK60.Lib.SegmentRun.JPrivacy.ZkSD2BlkS
