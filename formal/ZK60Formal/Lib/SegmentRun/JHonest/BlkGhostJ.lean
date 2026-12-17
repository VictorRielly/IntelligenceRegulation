/-
The block reader bridge at J's installed block sample (blocks, item 1 of the J8 lane record, session 15): a GHOST
legacy `BlkU1Rand` whose `A` / `H` mask rows hold the compact pairs' limbs (row `2j`: pair `j`'s real limb, row
`2j + 1`: its imaginary limb; every other field the sampled one) makes the legacy matrices `blkU1TA` / `blkU1TH` hold,
at every flat word below the reserved rows' end, the word of J's uncommitted legacy view (`BlockSources.legacyWord`) of
the sampled compact source (`NativeWiring.blockOfWitness`). With `BlkRangeJ` (the claims' layout at J's program) and
`BlkReadJ` (the generic bridge), J's block reader IS the legacy reader `blkU1Cs` of the ghost tables on every claim
J's slots build.

* `flatten_ofFn_nat`, `flatten_ofFn_fin`: an index of a flattened table of rows.
* `limbOf`, **`ghostBlkRnd`**; `taData_data`, `taData_mask`, `hValK_ghost`, `thData_data`, `thData_mask`: the ghost's data
  rows are the sampled ones (`blkU1HValK` reads `hURaw` only, never `hMask`), its mask rows the pairs' limbs.
* `yA`, `yH`, `yA_at`, `yH_at`; **`wordsA`**, **`wordsH`**: the legacy view's word at every index below `2502·2^14`
  (`H`: `2604·2^14`) is the ghost matrix's entry.
* `tbE`, `blkU1Cs_io_tbE`: the empty boundary table (the legacy reader reads `.inp` / `.out` from it as `0`, as J does).
* **`readBlock_built`**: J's block reader IS the legacy reader of the ghost tables (any `TB` for `.a` / `.h`, the empty
  table for `.inp` / `.out`) on the claim of every private table of an accepted definition at J's program.
* `stgPrivVals_built`, **`slotPolynomial_blk`**: J's slot polynomial at an unselected block slot IS the legacy
  `blkSlotPolyK` of any reader agreeing with J's on the slot's built claims at canonical challenges.

Non-vacuity: `limbOf` reads the real limb at an even row, the imaginary one at an odd row; failure control: the two
differ on a pair with distinct limbs.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkReadJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkRangeJ
import ZK60Formal.Lib.SegmentRun.JHonest.MaskTrueStagesJ
import ZK60Formal.Lib.SegmentRun.JHonest.SelectedRetargetJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkGhostJ

open ZK60 ZK60.Exec ZK60.Exec.Block
open ZK60.Exec.Block.DefW16 (progW16 cfgShieldU1)
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table)
open ZK60.HonestShield (tabMat)
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TAData blkU1THData blkU1TA blkU1TH blkU1HValK blkU1Cs
  tabMat_blkU1TA tabMat_blkU1TH)
open ZK60.ProtocolClassify (shdP_U shdP_hU shdP_K)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout SourceWords legacyWord readLogical shieldA shieldH)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins blockOfWitness readBlockFp)
open private readBlock from ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring

/-! ## 1. Flattened rows -/

theorem flatten_ofFn_nat {α : Type} (W : ℕ) : ∀ (R : ℕ) (g : ℕ → ℕ → α) (m : ℕ), m < R * W →
    (List.ofFn fun r : Fin R => List.ofFn fun i : Fin W => g r i).flatten[m]? = some (g (m / W) (m % W))
  | 0, g, m, h => by simp at h
  | R + 1, g, m, h => by
    have hW : 0 < W := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at h
    rw [List.ofFn_succ, List.flatten_cons]
    by_cases hm : m < W
    · rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hm), List.getElem?_ofFn]
      simp [hm, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]
    · rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn]
      have ih := flatten_ofFn_nat W R (fun r i => g (r + 1) i) (m - W) (by rw [Nat.succ_mul] at h; omega)
      simp only [Fin.val_succ]
      rw [ih]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
      rw [Nat.add_sub_cancel_left, Nat.add_comm W e, Nat.add_div_right e hW, Nat.add_mod_right]

theorem flatten_ofFn_fin {α : Type} (R W : ℕ) (f : Fin R → Fin W → α) (m : ℕ) (hm : m < R * W)
    (h1 : m / W < R) (h2 : m % W < W) :
    (List.ofFn fun r : Fin R => List.ofFn fun i : Fin W => f r i).flatten[m]? = some (f ⟨m / W, h1⟩ ⟨m % W, h2⟩) := by
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
  have hW : 0 < W := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
  let g : ℕ → ℕ → α := fun r i => if h : r < R ∧ i < W then f ⟨r, h.1⟩ ⟨i, h.2⟩ else f ⟨0, hR⟩ ⟨0, hW⟩
  have e : (List.ofFn fun r : Fin R => List.ofFn fun i : Fin W => f r i) =
      List.ofFn fun r : Fin R => List.ofFn fun i : Fin W => g r i := by
    congr 1
    funext r
    congr 1
    funext i
    simp only [g]
    rw [dite_eq_left ⟨r.isLt, i.isLt⟩]
  rw [e, flatten_ofFn_nat W R g m hm]
  simp only [g]
  rw [dite_eq_left ⟨h1, h2⟩]

/-! ## 2. The ghost randomness -/

/-- A pair's limb at a mask row: the real limb at an even row, the imaginary one at an odd row. -/
def limbOf (p : Fp2) (r : ℕ) : GF := if r % 2 = 0 then p.c0.toGF else p.c1.toGF

/-- **The ghost legacy randomness**: the sampled one with its `A` / `H` mask rows holding the compact pairs' limbs. -/
def ghostBlkRnd (rnd : BlkU1Rand) (c : CompactBlockCoins) : BlkU1Rand :=
  { rnd with
    aMask := fun r _ => limbOf (c.aPairs ⟨r.val / 2, by have := r.isLt; omega⟩) r.val
    hMask := fun r _ => limbOf (c.hPairs ⟨r.val / 2, by have := r.isLt; omega⟩) r.val }

section Tables

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)

theorem taData_data (r : Fin 2504) (col : Fin 16384) (h : r.val < 2280) :
    blkU1TAData w (ghostBlkRnd rnd c) r col = blkU1TAData w rnd r col := by
  unfold blkU1TAData
  rw [dif_pos h, dif_pos h]

theorem taData_mask (rnd' : BlkU1Rand) (r : Fin 2504) (col : Fin 16384) (h1 : 2280 ≤ r.val) (h2 : r.val < 2502) :
    blkU1TAData w rnd' r col = Fp.ofGF (rnd'.aMask ⟨r.val - 2280, by omega⟩ col) := by
  unfold blkU1TAData
  rw [if_neg (show ¬ (r.val = 0) by omega), if_neg (show ¬ (r.val = 1) by omega), if_neg (show ¬ (r.val = 2) by omega), if_neg (show ¬ (r.val = 3) by omega), if_neg (show ¬ (r.val = 4) by omega), if_neg (show ¬ (r.val = 5) by omega), if_neg (show ¬ (r.val = 6) by omega), if_neg (show ¬ (r.val = 7) by omega), if_neg (show ¬ (r.val < 616) by omega), if_neg (show ¬ (r.val < 808) by omega), if_neg (show ¬ (r.val < 856) by omega), if_neg (show ¬ (r.val < 1112) by omega), if_neg (show ¬ (r.val < 2264) by omega),
    dif_neg (show ¬ (r.val < 2280) by omega), dif_pos h2]

/-- `blkU1HValK` reads `hURaw` only: the ghost's is the sampled one. -/
theorem hValK_ghost : blkU1HValK w (ghostBlkRnd rnd c) = blkU1HValK w rnd := rfl

theorem thData_data (bga : Fp2 × Fp2 × Fp2) (r : Fin 2606) (col : Fin 16384) (h : r.val < 2516) :
    blkU1THData w (ghostBlkRnd rnd c) bga r col = blkU1THData w rnd bga r col := by
  unfold blkU1THData
  rw [if_pos h, if_pos h, hValK_ghost]

theorem thData_mask (rnd' : BlkU1Rand) (bga : Fp2 × Fp2 × Fp2) (r : Fin 2606) (col : Fin 16384)
    (h1 : 2516 ≤ r.val) (h2 : r.val < 2604) :
    blkU1THData w rnd' bga r col = Fp.ofGF (rnd'.hMask ⟨r.val - 2516, by omega⟩ col) := by
  unfold blkU1THData
  rw [if_neg (show ¬ (r.val < 2516) by omega), dif_pos h2]

/-- The ghost `A` matrix, as a function of a row and a column. -/
noncomputable def yA (i t : ℕ) : shdP_K :=
  algebraMap GF shdP_K ((((blkU1TA w (ghostBlkRnd rnd c)).rows.getD i []).getD t Fp.zero).toGF)

/-- The ghost `H` matrix at draws `bga`. -/
noncomputable def yH (bga : Fp2 × Fp2 × Fp2) (i t : ℕ) : shdP_K :=
  algebraMap GF shdP_K ((((blkU1TH w (ghostBlkRnd rnd c) bga).rows.getD i []).getD t Fp.zero).toGF)

theorem yA_at (i t : ℕ) (hi : i < 2504) (ht : t < 16384) :
    yA w rnd c i t = algebraMap GF shdP_K (blkU1TAData w (ghostBlkRnd rnd c) ⟨i, hi⟩ ⟨t, ht⟩).toGF :=
  tabMat_blkU1TA w (ghostBlkRnd rnd c) ⟨i, hi⟩ ⟨t, by show t < 16384 + 0; omega⟩

theorem yH_at (bga : Fp2 × Fp2 × Fp2) (i t : ℕ) (hi : i < 2606) (ht : t < 16384) :
    yH w rnd c bga i t = algebraMap GF shdP_K (blkU1THData w (ghostBlkRnd rnd c) bga ⟨i, hi⟩ ⟨t, ht⟩).toGF :=
  tabMat_blkU1TH w (ghostBlkRnd rnd c) bga ⟨i, hi⟩ ⟨t, by show t < 16384 + 0; omega⟩

/-- A virtual mask word of a compact source is its pair's limb. -/
theorem legacyWord_mask (g : SourceLayout) (v : SourceWords) (m : ℕ) (hm : g.messageWords ≤ m)
    (hp : (m - g.messageWords) / g.legacyWidth / 2 < v.pairs.length) :
    legacyWord g v m = some (if (m - g.messageWords) / g.legacyWidth % 2 = 0
      then (v.pairs[(m - g.messageWords) / g.legacyWidth / 2]'hp).c0
      else (v.pairs[(m - g.messageWords) / g.legacyWidth / 2]'hp).c1) := by
  unfold legacyWord
  rw [if_neg (by omega)]
  dsimp only
  rw [List.getElem?_eq_getElem hp]
  rfl

theorem limb_congr {n : ℕ} (f : Fin n → Fp2) (a b : ℕ) (ha : a / 2 < n) (hb : b / 2 < n) (h : a = b) :
    limbOf (f ⟨a / 2, ha⟩) a = limbOf (f ⟨b / 2, hb⟩) b := by
  subst h
  rfl

/-- A data word of the sampled `A` source. -/
theorem blk_a_word (m : ℕ) (hd : m < 2280 * 16384) (ht : m % 16384 < 16384) :
    (blockOfWitness w rnd c).a.data[m]? = some (blkU1TAData w rnd ⟨m / 16384, by omega⟩ ⟨m % 16384, ht⟩) := by
  unfold blockOfWitness
  dsimp only
  exact flatten_ofFn_fin 2280 16384 _ m hd (by omega) ht

/-- A data word of the sampled `H` source at draws `bga`. -/
theorem blk_h_word (bga : Fp2 × Fp2 × Fp2) (m : ℕ) (hd : m < 2516 * 16384) (ht : m % 16384 < 16384) :
    ((blockOfWitness w rnd c).h bga).data[m]? =
      some (blkU1THData w rnd bga ⟨m / 16384, by omega⟩ ⟨m % 16384, ht⟩) := by
  unfold blockOfWitness
  dsimp only
  exact flatten_ofFn_fin 2516 16384 _ m hd (by omega) ht

theorem blk_a_pairs : (blockOfWitness w rnd c).a.pairs = List.ofFn c.aPairs := by
  unfold blockOfWitness
  rfl

theorem blk_h_pairs (bga : Fp2 × Fp2 × Fp2) : ((blockOfWitness w rnd c).h bga).pairs = List.ofFn c.hPairs := by
  unfold blockOfWitness
  rfl

theorem blk_a_pair (j : ℕ) (h : j < (blockOfWitness w rnd c).a.pairs.length) (h' : j < 111) :
    (blockOfWitness w rnd c).a.pairs[j]'h = c.aPairs ⟨j, h'⟩ := by
  simp only [blk_a_pairs w rnd c, List.getElem_ofFn]

theorem blk_h_pair (bga : Fp2 × Fp2 × Fp2) (j : ℕ) (h : j < ((blockOfWitness w rnd c).h bga).pairs.length)
    (h' : j < 44) : ((blockOfWitness w rnd c).h bga).pairs[j]'h = c.hPairs ⟨j, h'⟩ := by
  simp only [blk_h_pairs w rnd c bga, List.getElem_ofFn]

theorem ghost_aMask (j : Fin 222) (col : Fin 16384) :
    (ghostBlkRnd rnd c).aMask j col = limbOf (c.aPairs ⟨j.val / 2, by have := j.isLt; omega⟩) j.val := rfl

theorem ghost_hMask (j : Fin 88) (col : Fin 16384) :
    (ghostBlkRnd rnd c).hMask j col = limbOf (c.hPairs ⟨j.val / 2, by have := j.isLt; omega⟩) j.val := rfl

theorem limb_toGF (p : Fp2) (r : ℕ) :
    (if r % 2 = 0 then p.c0 else p.c1).toGF = limbOf p r := by
  unfold limbOf
  split_ifs <;> rfl

/-- **`A`'s words**: below the reserved rows' end, J's legacy view of the sampled source reads the ghost matrix. -/
theorem wordsA (m : ℕ) (hm : m < 2502 * 2 ^ 14) :
    ∃ wd, legacyWord shieldA (blockOfWitness w rnd c).a m = some wd ∧
      algebraMap GF shdP_K wd.toGF = yA w rnd c (m / 2 ^ 14) (m % 2 ^ 14) := by
  rw [show (2 : ℕ) ^ 14 = 16384 from rfl] at hm ⊢
  have hi : m / 16384 < 2504 := by omega
  have ht : m % 16384 < 16384 := Nat.mod_lt _ (by norm_num)
  rw [yA_at w rnd c _ _ hi ht]
  by_cases hd : m < 2280 * 16384
  · refine ⟨blkU1TAData w rnd ⟨m / 16384, by omega⟩ ⟨m % 16384, ht⟩, ?_, ?_⟩
    · unfold legacyWord
      rw [ite_eq_left (show m < shieldA.messageWords from hd)]
      exact blk_a_word w rnd c m hd ht
    · rw [taData_data w rnd c _ _ (by show m / 16384 < 2280; omega)]
  · have hlen : (blockOfWitness w rnd c).a.pairs.length = 111 := List.length_ofFn
    have hp : (m - shieldA.messageWords) / shieldA.legacyWidth / 2 < (blockOfWitness w rnd c).a.pairs.length := by
      rw [hlen]
      show (m - 2280 * 16384) / 16384 / 2 < 111
      omega
    refine ⟨_, legacyWord_mask shieldA _ m (by show 2280 * 16384 ≤ m; omega) hp, ?_⟩
    rw [taData_mask w (ghostBlkRnd rnd c) _ _ (by show 2280 ≤ m / 16384; omega) (by show m / 16384 < 2502; omega),
      Fp.toGF_ofGF]
    have hrow : m / 16384 - 2280 = (m - shieldA.messageWords) / shieldA.legacyWidth := by
      show m / 16384 - 2280 = (m - 2280 * 16384) / 16384
      omega
    refine congrArg (algebraMap GF shdP_K) ?_
    rw [limb_toGF]
    rw [blk_a_pair w rnd c _ hp (by rw [hlen] at hp; exact hp), ghost_aMask]
    exact limb_congr c.aPairs ((m - shieldA.messageWords) / shieldA.legacyWidth) (m / 16384 - 2280) _ _ hrow.symm

/-- **`H`'s words** at draws `bga`: below the reserved rows' end, J's legacy view reads the ghost matrix. -/
theorem wordsH (bga : Fp2 × Fp2 × Fp2) (m : ℕ) (hm : m < 2604 * 2 ^ 14) :
    ∃ wd, legacyWord shieldH ((blockOfWitness w rnd c).h bga) m = some wd ∧
      algebraMap GF shdP_K wd.toGF = yH w rnd c bga (m / 2 ^ 14) (m % 2 ^ 14) := by
  rw [show (2 : ℕ) ^ 14 = 16384 from rfl] at hm ⊢
  have hi : m / 16384 < 2606 := by omega
  have ht : m % 16384 < 16384 := Nat.mod_lt _ (by norm_num)
  rw [yH_at w rnd c bga _ _ hi ht]
  by_cases hd : m < 2516 * 16384
  · refine ⟨blkU1THData w rnd bga ⟨m / 16384, by omega⟩ ⟨m % 16384, ht⟩, ?_, ?_⟩
    · unfold legacyWord
      rw [ite_eq_left (show m < shieldH.messageWords from hd)]
      exact blk_h_word w rnd c bga m hd ht
    · rw [thData_data w rnd c bga _ _ (by show m / 16384 < 2516; omega)]
  · have hlen : ((blockOfWitness w rnd c).h bga).pairs.length = 44 := List.length_ofFn
    have hp : (m - shieldH.messageWords) / shieldH.legacyWidth / 2 < ((blockOfWitness w rnd c).h bga).pairs.length := by
      rw [hlen]
      show (m - 2516 * 16384) / 16384 / 2 < 44
      omega
    refine ⟨_, legacyWord_mask shieldH _ m (by show 2516 * 16384 ≤ m; omega) hp, ?_⟩
    rw [thData_mask w (ghostBlkRnd rnd c) bga _ _ (by show 2516 ≤ m / 16384; omega) (by show m / 16384 < 2604; omega),
      Fp.toGF_ofGF]
    have hrow : m / 16384 - 2516 = (m - shieldH.messageWords) / shieldH.legacyWidth := by
      show m / 16384 - 2516 = (m - 2516 * 16384) / 16384
      omega
    refine congrArg (algebraMap GF shdP_K) ?_
    rw [limb_toGF]
    rw [blk_h_pair w rnd c bga _ hp (by rw [hlen] at hp; exact hp), ghost_hMask]
    exact limb_congr c.hPairs ((m - shieldH.messageWords) / shieldH.legacyWidth) (m / 16384 - 2516) _ _ hrow.symm

end Tables

/-! ## 4. The reader on built claims -/

/-- The empty boundary table: the legacy reader reads `.inp` / `.out` from it as `0`, as J's block reader does. -/
def tbE : Table := ⟨[], fun _ => [], fun _ => List.Vector.replicate 32 0⟩

theorem claimSem_tbE (z : Block.ZClaim) : Link.claimSem shdP_U 38 14 0 (tabMat 38 14 tbE.rows) z = 0 := by
  show Link.claimSem shdP_U 38 14 0 (tabMat 38 14 []) z = 0
  unfold Link.claimSem tabMat
  simp [ZK60.HonestShield.fp_zero_toGF]

/-- A private table of an accepted definition has canonical fixed coordinates. -/
theorem priv_tabCanon {prog : List SlotS} {pubs : PubTabs} {s : ℕ} {hist : Hist} {dr : List Fp2} {df : SlotDef}
    (h : defineS prog pubs s hist dr = .ok df) (p : Priv) (hp : Tab.priv p ∈ df.tabs) :
    ∀ c ∈ p.coords, ∀ v, c = Coord.fixed v → v.Canon := by
  obtain ⟨hc, rfl⟩ := defineS_ok h
  obtain ⟨t, -, he⟩ := List.mem_map.mp hp
  have hcan := tabCanon_eval (k := s) hc (pubs s hist dr) t
  rw [he] at hcan
  exact hcan

theorem claimPoint_canon (p : Priv) (rho : List Fp2) (hrc : ∀ a ∈ rho, a.Canon)
    (hcan : ∀ c ∈ p.coords, ∀ v, c = Coord.fixed v → v.Canon) : ∀ a ∈ claimPoint p rho, a.Canon := by
  intro a ha
  unfold claimPoint at ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  cases c with
  | rho j => exact Fp2.canon_getD hrc j
  | flip j => exact Fp2.canon_sub _ _ Fp2.canon_one (Fp2.canon_getD hrc j)
  | fixed w => exact hcan _ hc w rfl

section Built

variable {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
  (Pj : BlockParams) (hlog : Pj.logCols = 14) (cnA cnM ioIn ioOut : ℕ) (pubs : PubTabs)
  (hdef : Pj.define = defineS (progW16 (cfgShieldU1 cnA cnM) ioIn ioOut) pubs)

include hlog hdef in
/-- **J's block reader IS the legacy reader of the ghost tables** on the claim of every private table of an accepted
definition at J's program, at canonical challenges. -/
theorem readBlock_built (s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef) (hdf : Pj.define s hist dr = .ok df)
    (p : Priv) (hp : Tab.priv p ∈ df.tabs) (rho es : List Fp2) (hrc : ∀ a ∈ rho, a.Canon) :
    readBlock shdP_U (blockOfWitness w rnd c) hist p.cm
        (buildClaim Pj p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero) =
      blkU1Cs (blkU1TA w (ghostBlkRnd rnd c)) (blkU1TH w (ghostBlkRnd rnd c) (hist.beta, hist.gamma, hist.alpha)) tbE tbE
        p.cm (buildClaim Pj p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero) := by
  rw [hdef] at hdf
  have hal := ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.defineS_al
    (ZK60.Lib.SegmentRun.JRunSoundClosure.AlJ.progW16_al cnA cnM ioIn ioOut) hdf p hp
  have hra := BlkRangeJ.defineS_range (BlkRangeJ.progW16_range cnA cnM ioIn ioOut) hdf p hp
  have hpc := claimPoint_canon p rho hrc (priv_tabCanon hdf p hp)
  have hpl : p.coords.length = p.log → (claimPoint p rho).length = p.log := fun h => by
    unfold claimPoint
    rw [List.length_map, h]
  cases hc : p.cm with
  | a =>
    have hr := BlkRangeJ.privRange_a p hra hc
    have hin := BlkRangeJ.buildClaim_in Pj p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero
      2280 2502 (by norm_num) (Or.inl hc) hlog hal hr
    show ((readLogical shieldA (blockOfWitness w rnd c).a _).getD Fp2.zero).toK shdP_U =
      Link.claimSem shdP_U 2504 14 0 (fun i t => yA w rnd c i t) _
    exact BlkReadJ.readLogical_claimSem shdP_U shdP_hU shieldA _ 2504 14 (by norm_num) (yA w rnd c) _
      (BlkRangeJ.buildClaim_wf Pj p _ _ _ _ hr.log64 (hpl hr.coords) hpc)
      (BlkRangeJ.buildClaim_claimAl Pj p _ _ _ _ 2504 (Or.inl hc) hlog hal hr.ne)
      (fun q hq => (hin q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
      (fun q hq d hd => wordsA w rnd c _ (lt_of_lt_of_le (Nat.add_lt_add_left hd _) (hin q hq)))
  | h =>
    have hr := BlkRangeJ.privRange_h p hra hc
    have hin := BlkRangeJ.buildClaim_in Pj p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero
      2516 2604 (by norm_num) (Or.inr hc) hlog hal hr
    show ((readLogical shieldH ((blockOfWitness w rnd c).h (hist.beta, hist.gamma, hist.alpha)) _).getD
        Fp2.zero).toK shdP_U =
      Link.claimSem shdP_U 2606 14 0 (fun i t => yH w rnd c (hist.beta, hist.gamma, hist.alpha) i t) _
    exact BlkReadJ.readLogical_claimSem shdP_U shdP_hU shieldH _ 2606 14 (by norm_num)
      (yH w rnd c (hist.beta, hist.gamma, hist.alpha)) _
      (BlkRangeJ.buildClaim_wf Pj p _ _ _ _ hr.log64 (hpl hr.coords) hpc)
      (BlkRangeJ.buildClaim_claimAl Pj p _ _ _ _ 2606 (Or.inr hc) hlog hal hr.ne)
      (fun q hq => (hin q hq).trans (Nat.mul_le_mul_right _ (by norm_num)))
      (fun q hq d hd => wordsH w rnd c _ _ (lt_of_lt_of_le (Nat.add_lt_add_left hd _) (hin q hq)))
  | inp =>
    show ((none : Option Fp2).getD Fp2.zero).toK shdP_U = Link.claimSem shdP_U 38 14 0 (tabMat 38 14 tbE.rows) _
    rw [claimSem_tbE, Option.getD_none, Fp2.toK_zero]
  | out =>
    show ((none : Option Fp2).getD Fp2.zero).toK shdP_U = Link.claimSem shdP_U 38 14 0 (tabMat 38 14 tbE.rows) _
    rw [claimSem_tbE, Option.getD_none, Fp2.toK_zero]

end Built

/-! ## 5. The slot polynomial at an unselected slot -/

open ZK60.ProtocolClassify (stgPrivVals stgWords stgWords_canon shdP_hbij)

/-- **`stgPrivVals` at two parameter sets with the same row logs**, for readers agreeing on the built claims. -/
theorem stgPrivVals_built (P₁ P₂ : BlockParams) (hrow : ∀ c, rowLog P₁ c = rowLog P₂ c)
    (cs₁ cs₂ : Cm → Block.ZClaim → shdP_K) (rho es : List Fp2) :
    ∀ l : List Tab, (∀ q, Tab.priv q ∈ l →
      cs₁ q.cm (buildClaim P₁ q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero) =
        cs₂ q.cm (buildClaim P₁ q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero)) →
      stgPrivVals shdP_U shdP_hbij P₁ cs₁ rho es l = stgPrivVals shdP_U shdP_hbij P₂ cs₂ rho es l
  | [], _ => rfl
  | .priv q :: ts, h => by
    simp only [stgPrivVals]
    rw [h q List.mem_cons_self, ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ.buildClaim_congr P₁ P₂ q (hrow q.cm),
      stgPrivVals_built P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
  | .eq _ _ :: ts, h =>
    stgPrivVals_built P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
  | .pub _ :: ts, h =>
    stgPrivVals_built P₁ P₂ hrow cs₁ cs₂ rho es ts (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

/-- **J's slot polynomial at an unselected block slot** is the legacy `blkSlotPolyK` of any reader agreeing on the
slot's built claims at canonical challenges. -/
theorem slotPolynomial_blk (Pl : BlockParams) (e : ℕ)
    (hrow : ∀ c, rowLog (ZK60.Exec.StageV.atLog (ZK60.J.Run.jNoLeg Pl) e) c = rowLog Pl c)
    (s : ℕ) (assign cs : Cm → Block.ZClaim → shdP_K) (plane : ZK60.J.Lane → List Fp) (pair : Fp2) (df : SlotDef)
    (hag : ∀ q, Tab.priv q ∈ df.tabs → ∀ rho es : List Fp2, (∀ a ∈ rho, a.Canon) →
      assign q.cm (buildClaim (ZK60.Exec.StageV.atLog (ZK60.J.Run.jNoLeg Pl) e) q (claimPoint q rho)
        (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero) =
      cs q.cm (buildClaim (ZK60.Exec.StageV.atLog (ZK60.J.Run.jNoLeg Pl) e) q (claimPoint q rho)
        (oneMinusProd es) (maskCoef es q.extRound) Fp2.zero)) :
    ConcreteSlots.slotPolynomial shdP_U shdP_hbij (ZK60.Exec.StageV.atLog (ZK60.J.Run.jNoLeg Pl) e) assign none plane
      pair s df = ZK60.HonestShield.blkSlotPolyK Pl cs s df := by
  funext x
  unfold ConcreteSlots.slotPolynomial ZK60.HonestShield.blkSlotPolyK ConcreteSlots.privateWords
    ConcreteSlots.patchSelected
  dsimp only
  rw [stgPrivVals_built _ Pl hrow assign cs _ _ df.tabs (fun q hq => hag q hq _ _
    (fun a ha => stgWords_canon shdP_U shdP_hbij x a (List.mem_of_mem_take ha)))]
  rfl

/-! ## Non-vacuity -/

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises r := r = 0
  honestAccepts r := limbOf ⟨Fp.new 1, Fp.new 2⟩ r = (Fp.new 1).toGF ∧ limbOf ⟨Fp.new 1, Fp.new 2⟩ 1 = (Fp.new 2).toGF ∧
    (Fp.new 1).toGF ≠ (Fp.new 2).toGF

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(0 : ℕ), rfl, rfl, rfl, ?_⟩
  decide

end ZK60.Lib.SegmentRun.JHonest.BlkGhostJ
