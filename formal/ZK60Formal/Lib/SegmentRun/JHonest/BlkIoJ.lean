/-
Block IO slots `21` (`SC_IOIN`, lane `.input`) and `22` (`SC_IOOUT`, lane `.output`), SELECTED at every J block
(item 2 of the J8 lane record, session 16): `MaskTrueJ.SlotMaskArith` at J's slot data, at ANY endpoint rows, from the
legacy `blkU1_slot21_cubeSum` / `blkU1_slot22_cubeSum` at endpoint rows `32` on a GHOST boundary table. The route is
OUT-C slot `0`'s (`OutcSlot0J`).

J's slot polynomial never reads the selected table's mask row (`SelectedRetargetJ`), and J's reader agrees with the
ghost legacy reader on the built claims of the other private table (`BlkGhostJ.readBlock_built`), so J's polynomial IS
the legacy `blkSlotPolyK` at the definition with the endpoint rows moved to `32` (`BlkIoProgJ.defineS_re`) on the
ghost boundary table: the honest W16R2 constructor `shdU1_bndTable` at the state, mask rows `32`, `33` constant at the
consumed pair's limbs (`ghostBndU1`). It meets `FullBndTableSpecU1` (`shdU1_bndTable_spec`), which the legacy slot
lemma reads.

* `ghostBndU1`, `ghostTBU1`, `bYu_data`, `bYu_plane`, `bYu_mask0`, `bYu_mask1`: the ghost matrix.
* `privateWords_retarget_b`: `SelectedRetargetJ.privateWords_retarget` with agreement on built claims only.
* `io_tabs`: the definition of slot `21` / `22` (two tables, then the selected one).
* **`io_poly_eq`**, **`io_maskArith`**: J's IO-slot polynomial is the ghost legacy one; `SlotMaskArith`.

Non-vacuity: at the pair `(0, 1)` the ghost mask rows read the real and the imaginary limb; failure control: those
limbs differ.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSlotsJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoProgJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSlot0J

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkIoJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand BndRandU1 blkU1TA blkU1TH blkU1Cs blkU1SlotPolyK shdU1_bndTable
  shdU1_bndTable_spec FullBndTableSpecU1 blkU1_slot_indDeg blkU1_slot21_cubeSum blkU1_slot22_cubeSum
  shdU1_blk_slot_bounds shdU1_blk_hosted_spec)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 progW16_slot)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.Block (BlockPublic i16)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ
open ZK60.Lib.SegmentRun.JHonest.PlaneTermJ (terminal_claimSem)
open ZK60.Lib.SegmentRun.JHonest.IncSlot1J (bY fp2GetD_canon)
open ZK60.Lib.SegmentRun.JHonest.OutcSlot0J (PlaneIsOut)
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE readBlock_built stgPrivVals_built priv_tabCanon
  claimPoint_canon)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (blkRdJ pJ)
open ZK60.Lib.SegmentRun.JHonest.BlkIoProgJ (reTab reRow defineS_re)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins)

/-! ## 1. The ghost boundary table -/

section Ghost

variable (y : shieldS0.Pos → ℤ) (pair : Fp2)

/-- **The ghost W16R2 boundary randomness**: mask rows `32`, `33` constant at the pair's limbs (the rest zero). -/
noncomputable def ghostBndU1 : BndRandU1 where
  bMask := fun j _ => if (j : ℕ) = 0 then pair.c0.toGF else pair.c1.toGF
  bProx := fun _ _ => 0
  bPads := fun _ _ => Fp.zero
  bSalts := fun _ => List.Vector.replicate 32 0

/-- The ghost boundary table: the honest W16R2 constructor at `y` and `ghostBndU1`. -/
noncomputable abbrev ghostTBU1 : Table := shdU1_bndTable y (ghostBndU1 pair)

theorem bYu_data (r t : ℕ) (hr : r < 38) (ht : t < 16384) :
    bY (ghostTBU1 y pair) r t =
      algebraMap GF shdP_K (shdP_outcBndData y (ghostBndU1 pair).toR13 ⟨r, hr⟩ ⟨t, ht⟩).toGF := by
  unfold bY
  change algebraMap GF shdP_K (((ZK60.HonestShield.mkRows 38 16384 280 (shdP_outcBndData y (ghostBndU1 pair).toR13)
    (ghostBndU1 pair).bPads).getD (⟨r, hr⟩ : Fin 38).val []).getD (⟨t, ht⟩ : Fin 16384).val Fp.zero).toGF = _
  rw [mkRows_data_getD 38 16384 280 _ _ ⟨r, hr⟩ ⟨t, ht⟩]

theorem bYu_plane (plane : List Fp) (hPl : PlaneIsOut y plane) :
    ∀ r < 2 ^ 5, ∀ t < 2 ^ 14, bY (ghostTBU1 y pair) r t =
      algebraMap GF shdP_K (plane.getD (r * 2 ^ 14 + t) Fp.zero).toGF := by
  intro r hr t ht
  have hr32 : r < 32 := hr
  have ht' : t < 16384 := ht
  rw [bYu_data y pair r t (by omega) ht', show (2 : ℕ) ^ 14 = 16384 by norm_num, hPl (r * 16384 + t) (by omega)]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_left hr32]

theorem bYu_mask0 : ∀ t < 2 ^ 14, bY (ghostTBU1 y pair) 32 t = algebraMap GF shdP_K pair.c0.toGF := by
  intro t ht
  rw [bYu_data y pair 32 t (by omega) ht]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [ghostBndU1, BndRandU1.toR13, Fp.toGF_ofGF]

theorem bYu_mask1 : ∀ t < 2 ^ 14, bY (ghostTBU1 y pair) 33 t = algebraMap GF shdP_K pair.c1.toGF := by
  intro t ht
  rw [bYu_data y pair 33 t (by omega) ht]
  unfold shdP_outcBndData
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp [ghostBndU1, BndRandU1.toR13, Fp.toGF_ofGF]

end Ghost

/-! ## 2. The retarget bridge on built claims -/

/-- **`SelectedRetargetJ.privateWords_retarget` with the readers agreeing on the other tables' built claims only.** -/
theorem privateWords_retarget_b (Pj Pl : BlockParams) (hrow : ∀ c, rowLog Pj c = rowLog Pl c)
    (assign cs : Cm → Block.ZClaim → shdP_K) (lane : Lane) (plane : Lane → List Fp) (pair : Fp2)
    (l : List Tab) (p : Priv) (m : ℕ) (df : SlotDef) (rho es : List Fp2) (T : SelectedTerminal)
    (htabs : df.tabs = l ++ [.priv p]) (hp : Blk.ioLane p.cm = some lane)
    (hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane)
    (hag : ∀ q, Tab.priv q ∈ l →
      assign q.cm (buildClaim Pj q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero) =
        cs q.cm (buildClaim Pj q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero))
    (hT : OwnedSlot.terminalFor (plane lane) p rho es = some T)
    (hval : ofK shdP_U shdP_hbij (cs p.cm (buildClaim Pl (withRow p m) (claimPoint p rho) (oneMinusProd es)
      (maskCoef es p.extRound) Fp2.zero)) = T.value pair) :
    ConcreteSlots.privateWords shdP_U shdP_hbij Pj assign (some lane) plane pair df rho es =
      stgPrivVals shdP_U shdP_hbij Pl cs rho es (l ++ [.priv (withRow p m)]) := by
  unfold ConcreteSlots.privateWords ConcreteSlots.patchSelected
  rw [htabs]
  dsimp only
  rw [selectedPrivate_append_last lane p hp l 0 hl]
  dsimp only
  rw [hT]
  dsimp only
  rw [stgPrivVals_append, stgPrivVals_append, Nat.zero_add, ← stgPrivVals_len_count Pj assign rho es l]
  have hl1 : stgPrivVals shdP_U shdP_hbij Pj assign rho es [.priv p] =
      [ofK shdP_U shdP_hbij (assign p.cm (buildClaim Pj p (claimPoint p rho) (oneMinusProd es)
        (maskCoef es p.extRound) Fp2.zero))] := rfl
  have hl2 : stgPrivVals shdP_U shdP_hbij Pl cs rho es [.priv (withRow p m)] =
      [ofK shdP_U shdP_hbij (cs p.cm (buildClaim Pl (withRow p m) (claimPoint p rho) (oneMinusProd es)
        (maskCoef es p.extRound) Fp2.zero))] := rfl
  rw [hl1, hl2, set_append_last, hval, stgPrivVals_built Pj Pl hrow assign cs rho es l hag]

/-! ## 3. The IO slots' definitions -/

section Io

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}

/-- The IO slot data: slot, lane, commitment. -/
def ioCm (s : ℕ) : Cm := if s = 21 then .inp else .out

/-- **The definition of IO slot `s`** at J's rows: two tables (no endpoint table among them), then the selected one,
a single slice of log `19` at the endpoint row; the rows moved to `32` give the same two tables and the moved one. -/
theorem io_tabs (s : ℕ) (hs : s = 21 ∨ s = 22) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    ∃ l p, df.tabs = l ++ [.priv p] ∧ p.cm = ioCm s ∧ p.slices = [(0, Fp2.one)] ∧ p.log = 19 ∧
      p.extRound = 0 ∧ p.coords.length = 19 ∧ (∀ q, Tab.priv q ∈ l → q.cm = .a) ∧ l.map (reTab 32 32) = l ∧
      reTab 32 32 (.priv p) = .priv (withRow p 32) := by
  obtain ⟨-, hdfEq⟩ := defineS_ok hdf
  obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut s (by omega)
  rw [hslot] at hdfEq
  subst hdfEq
  rcases hs with rfl | rfl
  · rw [rawSlot21_u1]
    refine ⟨[_, _], _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · cases hq
    · simp only [TabS.eval, Tab.priv.injEq] at hq
      subst hq
      rfl
  · rw [rawSlot22_u1]
    refine ⟨[_, _], _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · cases hq
    · simp only [TabS.eval, Tab.priv.injEq] at hq
      subst hq
      rfl

end Io

/-! ## 4. J's IO-slot polynomial is the ghost legacy one -/

section Poly

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)

theorem io_shape (s : ℕ) (hs : s = 21 ∨ s = 22) :
    slotShape (shdU1_blkParams tag 32 32 checkOpening Ly Pb) s = (19, 1, 2) := by
  show Exec.Block.W16R2.shieldSlots.getD s (0, 0, 0) = _
  rcases hs with rfl | rfl <;> decide

/-- **J's polynomial at IO slot `s`** IS the legacy `blkSlotPolyK` at the endpoint rows `32`, on any reader that
agrees with the ghost legacy reader on `A` and reads the endpoint table from the ghost boundary matrix of `y`. -/
theorem io_poly_eq (s : ℕ) (hs : s = 21 ∨ s = 22) (lane : Lane) (hlane : Blk.ioLane (ioCm s) = some lane)
    (hist : Hist) (y : shieldS0.Pos → ℤ) (pair : Fp2) (hpair : pair.Canon) (cs : Cm → Block.ZClaim → shdP_K)
    (hcsA : ∀ z, cs .a z = blkU1Cs (blkU1TA w (ghostBlkRnd rnd c))
      (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha)) tbE tbE .a z)
    (hcsIo : ∀ z, cs (ioCm s) z = Link.claimSem shdP_U 38 14 0 (tabMat 38 14 (ghostTBU1 y pair).rows) z)
    (plane : Lane → List Fp) (hfit : 2 ^ 19 ≤ (plane lane).length) (hPl : PlaneIsOut y (plane lane))
    (dr : List Fp2) (df : SlotDef) (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb))
        (blkRdJ w rnd c hist) (some lane) plane pair s df =
      blkU1SlotPolyK (shdU1_blkParams tag 32 32 checkOpening Ly Pb) cs s ⟨df.tabs.map (reTab 32 32), df.poly, df.hosted⟩ := by
  obtain ⟨l, p, ht, hpc, hsl, hlog, hext, hco, hla, hlr, hpr⟩ := io_tabs tag ioIn ioOut checkOpening s hs hist dr df hdf
  have ht' : df.tabs.map (reTab 32 32) = l ++ [.priv (withRow p 32)] := by
    rw [ht, List.map_append, hlr, List.map_cons, List.map_nil, hpr]
  have hpm : Tab.priv p ∈ df.tabs := by rw [ht]; exact List.mem_append_right _ List.mem_cons_self
  have hlp : ∀ q, Tab.priv q ∈ l → Tab.priv q ∈ df.tabs := fun q hq => by rw [ht]; exact List.mem_append_left _ hq
  have hrow : ∀ cm, rowLog (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) cm =
      rowLog (shdU1_blkParams tag 32 32 checkOpening Ly Pb) cm := fun cm => by cases cm <;> rfl
  have hsh := io_shape tag checkOpening (Ly := Ly) (Pb := Pb) s hs
  funext x
  unfold ConcreteSlots.slotPolynomial blkU1SlotPolyK blkSlotPolyK
  dsimp only
  have hwc := stgWords_canon shdP_U shdP_hbij x
  have hwl := stgWords_length shdP_U shdP_hbij x
  have hes : ∀ e ∈ (stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1,
      e.Canon := fun e he => hwc e (List.mem_of_mem_drop he)
  have hrc : ∀ a ∈ (stgWords shdP_U shdP_hbij x).take (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1,
      a.Canon := fun a ha => hwc a (List.mem_of_mem_take ha)
  have hext' : (withRow p 32).extRound <
      ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1).length := by
    rw [List.length_drop, hwl]
    show p.extRound < (slotShape (shdU1_blkParams tag 32 32 checkOpening Ly Pb) s).1 +
      (slotShape (shdU1_blkParams tag 32 32 checkOpening Ly Pb) s).2.1 -
      (slotShape (shdU1_blkParams tag 32 32 checkOpening Ly Pb) s).1
    rw [hsh, hext]
    norm_num
  have hpl : (claimPoint (withRow p 32) ((stgWords shdP_U shdP_hbij x).take
      (slotShape (shdU1_blkParams tag 32 32 checkOpening Ly Pb) s).1)).length = 5 + 14 := by
    unfold claimPoint
    rw [List.length_map]
    exact hco
  have hpcan := claimPoint_canon p _ hrc (priv_tabCanon hdf p hpm)
  obtain ⟨T, hT, hTc, hcl⟩ := terminal_claimSem shdP_U shdP_hU 38 5 14 32 (bY (ghostTBU1 y pair))
    (shdU1_blkParams tag 32 32 checkOpening Ly Pb) (withRow p 32) hsl (by rw [show (withRow p 32).log = p.log from rfl,
      hlog]) (by show rowLog _ p.cm = 14; rw [hpc]; unfold ioCm; split <;> rfl) rfl (by norm_num) (by norm_num)
    (by norm_num) (plane lane) (by norm_num; exact hfit) pair hpair _ _ hes hext' hpl hpcan
    (bYu_plane y pair (plane lane) hPl) (bYu_mask0 y pair) (bYu_mask1 y pair)
  have hval : ofK shdP_U shdP_hbij (cs p.cm
      (buildClaim (shdU1_blkParams tag 32 32 checkOpening Ly Pb) (withRow p 32)
        (claimPoint p ((stgWords shdP_U shdP_hbij x).take (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (oneMinusProd ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (maskCoef ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1)
          p.extRound) Fp2.zero)) =
      T.value pair := by
    refine Fp2.toK_injective shdP_U shdP_hU (ofK_canon shdP_U shdP_hbij _) hTc ?_
    rw [toK_ofK, hpc, hcsIo]
    exact hcl
  have hag : ∀ q, Tab.priv q ∈ l →
      blkRdJ w rnd c hist q.cm (buildClaim (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) q
        (claimPoint q ((stgWords shdP_U shdP_hbij x).take (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (oneMinusProd ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (maskCoef ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1)
          q.extRound) Fp2.zero) =
      cs q.cm (buildClaim (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) q
        (claimPoint q ((stgWords shdP_U shdP_hbij x).take (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (oneMinusProd ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1))
        (maskCoef ((stgWords shdP_U shdP_hbij x).drop (slotShape (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) s).1)
          q.extRound) Fp2.zero) := by
    intro q hq
    refine (readBlock_built w rnd c (pJ tag ioIn ioOut checkOpening) rfl Ly.cnA Ly.cnM ioIn ioOut _ rfl s hist dr df hdf
      q (hlp q hq) _ _ hrc).trans ?_
    rw [hla q hq, hcsA]
  have hl : ∀ q, Tab.priv q ∈ l → Blk.ioLane q.cm ≠ some lane := by
    intro q hq h
    rw [hla q hq] at h
    cases h
  rw [privateWords_retarget_b _ (shdU1_blkParams tag 32 32 checkOpening Ly Pb) hrow (blkRdJ w rnd c hist) cs lane plane
      pair l p 32 df _ _ T ht (by rw [hpc]; exact hlane) hl hag (by rw [terminalFor_withRow] at hT; exact hT) hval,
    ht', ht, tabVals_last_priv _ _ _ p (withRow p 32) l 0]
  rfl

theorem cs_io21 (TA TH TB TB' : Table) (z : Block.ZClaim) :
    blkU1Cs TA TH TB TB' (ioCm 21) z = Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB.rows) z := by
  show blkU1Cs TA TH TB TB' .inp z = _
  rfl

theorem cs_io22 (TA TH TB TB' : Table) (z : Block.ZClaim) :
    blkU1Cs TA TH TB TB' (ioCm 22) z = Link.claimSem shdP_U 38 14 0 (tabMat 38 14 TB'.rows) z := by
  show blkU1Cs TA TH TB TB' .out z = _
  rfl

/-- The definition at the endpoint rows `32`. -/
theorem io_define32 (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    (shdU1_blkParams tag 32 32 checkOpening Ly Pb).define s hist dr = .ok ⟨df.tabs.map (reTab 32 32), df.poly, df.hosted⟩ :=
  defineS_re _ 32 32 ioIn ioOut _ s hist dr df hdf

variable (sel : ℕ → Option Lane) (a : Fin 23 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **IO slot `21`'s `SlotMaskArith`** at J's data: selected on lane `.input`, any canonical pair, a plane holding the
block's input state. -/
theorem io21_maskArith (hxIn : ∀ p, i16 (xIn p)) (hsel : sel 21 = some .input) (plane : Lane → List Fp)
    (hfit : 2 ^ 19 ≤ (plane .input).length) (hPl : PlaneIsOut xIn (plane .input)) (pair : Fp2) (hpair : pair.Canon)
    (hist : Hist) (acc : Acc) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define 21 hist dr = .ok df) (cc : Fp2) :
    SlotMaskArith (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
      uIm salts 21 hist acc df cc := by
  have hd32 := io_define32 tag ioIn ioOut checkOpening 21 hist dr df hdf
  obtain ⟨-, -, hd1, -, -⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb 21 (by norm_num)
  have hh : df.hosted = [] :=
    (shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb 21 (by norm_num) hist dr df hdf).2.1
      (by show shdP_slotKind 21 ≠ .host; decide)
  refine SelectedRetargetJ.standalone_maskArith_of_fun _ (fun _ => 14) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
    uIm salts 21 hist acc df cc
    (blkU1SlotPolyK (shdU1_blkParams tag 32 32 checkOpening Ly Pb)
      (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
        (ghostTBU1 xIn pair) tbE) 21 ⟨df.tabs.map (reTab 32 32), df.poly, df.hosted⟩) rfl hd1 ?_ ⟨?_, ?_, hh,
    defineS_polyC _ _ _ rfl 21 hist dr df hdf⟩
  · rw [hsel]
    exact io_poly_eq tag ioIn ioOut checkOpening w rnd c 21 (Or.inl rfl) .input rfl hist xIn pair hpair
      (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
        (ghostTBU1 xIn pair) tbE) (fun _ => rfl) (cs_io21 _ _ _ _) plane hfit hPl dr df hdf
  · exact blkU1_slot_indDeg tag 32 32 checkOpening w (ghostTBU1 xIn pair) tbE (ghostBlkRnd rnd c) _ 21 (by norm_num)
      hist dr _ hd32
  · exact blkU1_slot21_cubeSum tag 32 32 checkOpening w (ghostTBU1 xIn pair) tbE (ghostBlkRnd rnd c) _
      (shdU1_bndTable_spec xIn (ghostBndU1 pair)) hxIn hist dr _ hd32

/-- **IO slot `22`'s `SlotMaskArith`** at J's data: selected on lane `.output`, any canonical pair, a plane holding
the block's output state. -/
theorem io22_maskArith (hxOut : ∀ p, i16 (xOut p)) (hsel : sel 22 = some .output) (plane : Lane → List Fp)
    (hfit : 2 ^ 19 ≤ (plane .output).length) (hPl : PlaneIsOut xOut (plane .output)) (pair : Fp2) (hpair : pair.Canon)
    (hist : Hist) (acc : Acc) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define 22 hist dr = .ok df) (cc : Fp2) :
    SlotMaskArith (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
      uIm salts 22 hist acc df cc := by
  have hd32 := io_define32 tag ioIn ioOut checkOpening 22 hist dr df hdf
  obtain ⟨-, -, hd1, -, -⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb 22 (by norm_num)
  have hh : df.hosted = [] :=
    (shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb 22 (by norm_num) hist dr df hdf).2.1
      (by show shdP_slotKind 22 ≠ .host; decide)
  refine SelectedRetargetJ.standalone_maskArith_of_fun _ (fun _ => 14) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
    uIm salts 22 hist acc df cc
    (blkU1SlotPolyK (shdU1_blkParams tag 32 32 checkOpening Ly Pb)
      (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
        tbE (ghostTBU1 xOut pair)) 22 ⟨df.tabs.map (reTab 32 32), df.poly, df.hosted⟩) rfl hd1 ?_ ⟨?_, ?_, hh,
    defineS_polyC _ _ _ rfl 22 hist dr df hdf⟩
  · rw [hsel]
    exact io_poly_eq tag ioIn ioOut checkOpening w rnd c 22 (Or.inr rfl) .output rfl hist xOut pair hpair
      (blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha))
        tbE (ghostTBU1 xOut pair)) (fun _ => rfl) (cs_io22 _ _ _ _) plane hfit hPl dr df hdf
  · exact blkU1_slot_indDeg tag 32 32 checkOpening w tbE (ghostTBU1 xOut pair) (ghostBlkRnd rnd c) _ 22 (by norm_num)
      hist dr _ hd32
  · exact blkU1_slot22_cubeSum tag 32 32 checkOpening w tbE (ghostTBU1 xOut pair) (ghostBlkRnd rnd c) _
      (shdU1_bndTable_spec xOut (ghostBndU1 pair)) hxOut hist dr _ hd32

end Poly

/-! ## Non-vacuity -/

/-- Witness: at the pair `(0, 1)` the ghost mask rows read the real and the imaginary limb; failure control: those
limbs differ. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fp2
  premises q := q = ⟨Fp.zero, Fp.one⟩
  honestAccepts q := (ghostBndU1 q).bMask 0 0 = q.c0.toGF ∧ (ghostBndU1 q).bMask 1 0 = q.c1.toGF ∧ q.c1 ≠ q.c0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨⟨Fp.zero, Fp.one⟩, rfl, ?_, ?_, ?_⟩
  · simp [ghostBndU1]
  · simp [ghostBndU1]
  · decide

end ZK60.Lib.SegmentRun.JHonest.BlkIoJ
