/-
Block slots at J's installed slot data, the unselected non-host slots (blocks, item 1 of the J8 lane record,
session 15): `MaskTrueJ.SlotMaskArith` at the private slots (`0, 1, 4`-`13`) and the standalone slots `3`, `19`, `20`
of `atLog (jNoLeg (shdU1_blkParams ..)) 14`, on J's block reader of the sampled compact source, from the legacy per-slot
lemmas at the GHOST randomness (`BlkGhostJ.ghostBlkRnd`) with empty boundary tables (`BlkGhostJ.tbE`).

* `csG`, `blkRdJ`: the legacy reader of the ghost tables and J's block reader.
* **`blk_poly_eq`**: J's slot polynomial at an unselected slot IS `blkU1SlotPolyK` of the ghost reader
  (`BlkGhostJ.readBlock_built` + `BlkGhostJ.slotPolynomial_blk`).
* **`blk_priv_maskArith`** (from `blkU1_slot_indDeg`, `shdU1_blk_hosted_spec`, `defineS_polyC`); `blk_priv_scalar`
  (J's private scalar is the ghost legacy polynomial's cube sum plus `c·G`, what the host slots read).
* **`blk_sa_maskArith`** (slots `3`, `19`, `20`, from `blkU1_slot3/19/20_cubeSum`, under the block `α` guard
  `blkU1AlphaBad = false`).

Non-vacuity: the private / standalone slot sets are nonempty and disjoint (`shdP_slotKind` at `0` and `3`); failure
control: slot `2` is neither.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkGhostJ
import ZK60Formal.Lib.SegmentRun.JHonest.SlotKindsJ
import ZK60Formal.HonestShieldU1BlockArith

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TA blkU1TH blkU1Cs blkU1SlotPolyK blkU1AlphaBad
  blkU1_slot_indDeg shdU1_blk_hosted_spec shdU1_blk_slot_bounds blkU1_slot3_cubeSum blkU1_slot19_cubeSum
  blkU1_slot20_cubeSum)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.SlotKindsJ
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE readBlock_built slotPolynomial_blk)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins blockOfWitness)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

section Slots

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
  (sel : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (a : Fin 23 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- The legacy reader of the ghost tables at `bga`, empty boundary tables. -/
noncomputable abbrev csG (bga : Fp2 × Fp2 × Fp2) : Cm → Block.ZClaim → shdP_K :=
  blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) bga) tbE tbE

/-- J's block reader at the sampled compact source. -/
noncomputable abbrev blkRdJ : Hist → Cm → Block.ZClaim → shdP_K := readBlock shdP_U (blockOfWitness w rnd c)

/-- J's block slot parameters at the legacy instance. -/
abbrev pJ : BlockParams := atLog (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) 14

/-- **J's slot polynomial at an unselected block slot** IS the ghost legacy polynomial. -/
theorem blk_poly_eq (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb))
        (blkRdJ w rnd c hist) none plane pair s df =
      blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
        (csG w rnd c (hist.beta, hist.gamma, hist.alpha)) s df :=
  slotPolynomial_blk _ 14 (fun cm => by cases cm <;> rfl) s _ _ plane pair df
    (fun q hq rho es hrc => readBlock_built w rnd c (pJ tag ioIn ioOut checkOpening) rfl Ly.cnA Ly.cnM ioIn ioOut _ rfl
      s hist dr df hdf q hq rho es hrc)

/-- **A private block slot's `SlotMaskArith`.** -/
theorem blk_priv_maskArith (s : ℕ) (hs : s < 23) (hsel : sel s = none)
    (hk : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s = .priv) (hist : Hist) (acc : Acc)
    (dr : List Fp2) (df : SlotDef) (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df)
    (cc : Fp2) :
    SlotMaskArith (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
      uIm salts s hist acc df cc := by
  obtain ⟨-, -, hd1, -, -⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb s hs
  refine priv_maskArith _ (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe uIm salts s hist acc df cc hk hd1 ?_
    ((shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb s hs hist dr df hdf).2.1 (by rw [hk]; decide))
    (defineS_polyC _ _ _ rfl s hist dr df hdf)
  rw [hsel, blk_poly_eq tag ioIn ioOut checkOpening w rnd c plane pair s hist dr df hdf]
  exact blkU1_slot_indDeg tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha)
    s hs hist dr df hdf

/-- **J's scalar at a private block slot** is the ghost legacy polynomial's cube sum plus `c·G`. -/
theorem blk_priv_scalar (s : ℕ) (hsel : sel s = none)
    (hk : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s = .priv) (hist : Hist) (acc : Acc)
    (dr : List Fp2) (df : SlotDef) (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df)
    (cc : Fp2) :
    ((sdJ (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe uIm
      salts).scalar s hist acc df cc).toK shdP_U =
      cubeSum (blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
        (csG w rnd c (hist.beta, hist.gamma, hist.alpha)) s df) +
        cc.toK shdP_U * gJ (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) 23 a bRe bIm uRe uIm salts s := by
  rw [scalar_priv_toK (pJ tag ioIn ioOut checkOpening) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe uIm salts s hist
    acc df cc hk, hsel,
    blk_poly_eq tag ioIn ioOut checkOpening w rnd c plane pair s hist dr df hdf]
  rfl

/-- **The standalone block slots `3`, `19`, `20`**: `SlotMaskArith` under the block `α` guard. -/
theorem blk_sa_maskArith (s : ℕ) (hs : s = 3 ∨ s = 19 ∨ s = 20) (hsel : sel s = none) (hist : Hist)
    (hα : hist.alpha.Canon) (hbad : blkU1AlphaBad Ly Pb (hist.beta, hist.gamma, hist.alpha) = false) (acc : Acc)
    (dr : List Fp2) (df : SlotDef) (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df)
    (cc : Fp2) :
    SlotMaskArith (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
      uIm salts s hist acc df cc := by
  have hs23 : s < 23 := by omega
  obtain ⟨-, -, hd1, -, -⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb s hs23
  have hk : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s = .standalone := by
    rcases hs with rfl | rfl | rfl <;> rfl
  have hpe := blk_poly_eq tag ioIn ioOut checkOpening w rnd c plane pair s hist dr df hdf
  rw [← hsel] at hpe
  have hz : cubeSum (blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
      (csG w rnd c (hist.beta, hist.gamma, hist.alpha)) s df) = 0 := by
    rcases hs with rfl | rfl | rfl
    · exact blkU1_slot3_cubeSum tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) _ hα hbad hist rfl dr df hdf
    · exact blkU1_slot19_cubeSum tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) _ hα hbad hist rfl dr df hdf
    · exact blkU1_slot20_cubeSum tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) _ hist dr df hdf
  exact SelectedRetargetJ.standalone_maskArith_of_fun _ (fun _ => 14) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
    uIm salts s hist acc df cc _ hk hd1 hpe
    ⟨blkU1_slot_indDeg tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) _ s hs23 hist dr df hdf, hz,
      (shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb s hs23 hist dr df hdf).2.1 (by rw [hk]; decide),
      defineS_polyC _ _ _ rfl s hist dr df hdf⟩

end Slots

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises s := s = 0
  honestAccepts s := shdP_slotKind s = .priv ∧ shdP_slotKind 3 = .standalone ∧ shdP_slotKind 2 ≠ .priv ∧
    shdP_slotKind 2 ≠ .standalone

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, ?_⟩
  show shdP_slotKind 0 = .priv ∧ shdP_slotKind 3 = .standalone ∧ shdP_slotKind 2 ≠ .priv ∧
    shdP_slotKind 2 ≠ .standalone
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ
