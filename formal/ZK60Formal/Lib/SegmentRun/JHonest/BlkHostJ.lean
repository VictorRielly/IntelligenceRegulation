/-
Block host slots and the block loop's accumulator invariant at J's installed slot data (blocks, item 1 of the J8 lane
record, session 16): `MaskTrueJ.SlotMaskArith` at the host slots `2`, `14`-`18` of
`atLog (jNoLeg (shdU1_blkParams ..)) 14`, the invariant that carries the private sums they host, and the block's
`LoopMaskArith` with the IO slots `21`, `22` as the open edges.

* `slotProve_rec`, `jStSlotProve_rec`, **`advance_rec`**: one step of J's loop appends the slot's record, whose draws
  are the slot's drawn challenges.
* **`hostL_maskArith`**: a slot hosting SEVERAL slots: its `SlotMaskArith` from `cubeSum Q = Σ κ·X` and the
  accumulator fact `HostAcc` at every hosted slot (the list form of `SlotKindsJ.host_maskArith`).
* `BlkAccJ`: the block accumulator invariant (lengths, the records' definitions, the private scalars as the ghost
  legacy unmasked sums `spG` plus `cs[j]·G_j`); `blkAccJ_zero`, **`blkAccJ_step`**.
* **`blk_host_maskArith`** (slots `2`, `14`-`18`), **`blk_edge_unsel`** (every unselected slot but `21`, `22`),
  **`blk_loopMaskArith`**: the block's `LoopMaskArith` from the edges at `21`, `22`.

Non-vacuity: `BlkAccJ`'s length part at the empty start; failure control: a one-record history fails `recs_len` at `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSlotsJ
import ZK60Formal.Lib.SegmentRun.JHonest.SlotAccJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkHostJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.HonestShieldU1 (BlkU1Witness BlkU1Rand blkU1TA blkU1TH blkU1Cs blkU1SlotPolyK blkU1AlphaBad blkU1CmData
  blkU1_slot_indDeg shdU1_blk_hosted_spec shdU1_blk_slot_bounds shdU1_blk_tabsLenOk blkU1_host_cubeSum_eq_hosted
  blkU1Cs_eq_claimSem blkU1SlotPolyK_eq_polyS)
open ZK60.Exec.Block.Join.W16U1 (cfgU1)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.RunShape.Shield (ShieldLayer shieldShape shieldS0)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ
open ZK60.Lib.SegmentRun.JHonest.SlotKindsJ
open ZK60.Lib.SegmentRun.JHonest.SlotAccJ
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.BlkGhostJ (ghostBlkRnd tbE)
open ZK60.Lib.SegmentRun.JHonest.BlkSlotsJ (csG blkRdJ pJ blk_poly_eq blk_priv_maskArith blk_priv_scalar
  blk_sa_maskArith)
open ZK60.Lib.SegmentRun.JHonest.NativeWiring (CompactBlockCoins)

/-! ## 1. One step of the loop appends the slot's record -/

/-- **The honest slot's record carries the drawn challenges.** -/
theorem slotProve_rec (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (sp : SlotProof) (r : SlotRec) (acc' : Acc) (t' : Tr) (h : slotProve H P D s hist acc t = .ok (sp, r, acc', t')) :
    r.draws = (t.challengeFp2Vec H (P.draws s)).1 := by
  unfold slotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              rfl

/-- **J's routed slot keeps the honest slot's record.** -/
theorem jStSlotProve_rec (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P D sel s hist acc t = .ok out) :
    ∃ sp acc' t', slotProve H P D s hist acc t = .ok (sp, out.2.1, acc', t') := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨sp₁, a₁, t₁, hslot⟩

section Rec

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **One step of the loop appends the slot's record**, whose draws are the slot's drawn challenges. -/
theorem advance_rec (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    ∃ r : SlotRec, next.recs = before.recs ++ [r] ∧
      r.draws = (before.tr.challengeFp2Vec H ((atLog P (elog s)).draws s)).1 := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨sp', acc', t', hslot⟩ := jStSlotProve_rec H _ _ none s _ _ _ r hr
    refine ⟨r.2.1, ?_, slotProve_rec H _ _ s _ _ _ sp' _ acc' t' hslot⟩
    rw [hn]
    rfl
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    obtain ⟨sp', acc', t', hslot⟩ := jStSlotProve_rec H _ _ (some lane) s _ _ _ _ hj
    refine ⟨z.slot.2.1, ?_, slotProve_rec H _ _ s _ _ _ sp' _ acc' t' hslot⟩
    rw [hn]
    rfl

end Rec

/-! ## 2. A slot hosting several slots -/

private theorem sum_map_add' {α : Type} (f g : α → shdP_K) :
    ∀ l : List α, (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]
    ring

section HostList

variable (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- **A slot hosting the slots of `df.hosted`**: its `SlotMaskArith` from `cubeSum Q = Σ κ·X` and the accumulator
fact `scalars[k] = X k + cs[k]·G_k` at every hosted slot `k`. -/
theorem hostL_maskArith (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (X : ℕ → shdP_K)
    (hk : P.kind s = .host) (hd1 : 1 ≤ slotD P s)
    (hdeg : IndDegLE (slotD P s)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df))
    (hcan : ∀ vals, (df.poly vals).Canon)
    (hz : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df) =
      (df.hosted.map fun hk => hk.2.toK shdP_U * X hk.1).sum)
    (hacc : ∀ hk ∈ df.hosted, HostAcc acc hk.1 (X hk.1) (gJ P S a bRe bIm uRe uIm salts hk.1) ∧ hk.2.Canon)
    (hshape : ∀ hk ∈ df.hosted,
      hk.1 < S ∧ 0 < slotN P hk.1 ∧ slotN P hk.1 < 64 ∧ slotN P hk.1 * slotD P hk.1 + 2 ≤ 512) :
    SlotMaskArith P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  refine ⟨IndDegLE.add_smul hdeg (ZK60.Exec.Link.maskPoly_indDeg _ s _ _ hd1) _, ?_, hcan, hshape⟩
  intro claimed hcl
  have hscC : ((sdJ P assign select plane pair S a bRe bIm uRe uIm salts).scalar s hist acc df c).Canon :=
    ofK_canon shdP_U shdP_hbij _
  obtain ⟨hclCan, hclVal⟩ := hostedSum_ok_val acc.scalars df.hosted _ hscC
    (fun hk hm => ⟨(hacc hk hm).1.1, (hacc hk hm).2⟩) claimed hcl
  refine ⟨hclCan, ?_⟩
  rw [hclVal, scalar_host_toK P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c hk]
  show _ = cubeSum (fun x => ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df x +
    c.toK shdP_U * jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s x)
  rw [cubeSum_add_smul, hz]
  have hsum : (df.hosted.map fun hk => hk.2.toK shdP_U * (acc.scalars.getD hk.1 Fp2.zero).toK shdP_U).sum =
      (df.hosted.map fun hk => hk.2.toK shdP_U * X hk.1).sum + (df.hosted.map fun hk =>
        hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U * gJ P S a bRe bIm uRe uIm salts hk.1).sum := by
    rw [← sum_map_add']
    refine congrArg List.sum (List.map_congr_left fun hk hm => ?_)
    rw [(hacc hk hm).1.2]
    ring
  rw [hsum]
  ring

end HostList

/-! ## 3. The block accumulator invariant -/

private theorem getD_snoc_lt {α : Type} (l : List α) (x d : α) (j : ℕ) (hj : j < l.length) :
    (l ++ [x]).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]

private theorem getD_append_eq {α : Type} (l : List α) (x d : α) (j : ℕ) (hj : l.length = j) :
    (l ++ [x]).getD j d = x := by
  subst hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem seenOf_snoc_lt (bga : Fp2 × Fp2 × Fp2) (recs : List SlotRec) (r : SlotRec) (j : ℕ) (hj : j < recs.length) :
    seenOf bga (recs ++ [r]) j = seenOf bga recs j := by
  unfold seenOf
  rw [List.take_append_of_le_length (by omega)]

section Block

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)} {xIn xOut : shieldS0.Pos → ℤ}
  (w : BlkU1Witness Ly Pb xIn xOut) (rnd : BlkU1Rand) (c : CompactBlockCoins)
  (a : Fin 23 → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- The ghost legacy unmasked sum of slot `j` at the records `recs` (what the host slots read). -/
noncomputable abbrev spG (bga : Fp2 × Fp2 × Fp2) (recs : List SlotRec) (j : ℕ) : shdP_K :=
  spSum (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
    (polyS shdP_U (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
      (blkU1CmData (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb) rfl rfl (blkU1TA w (ghostBlkRnd rnd c))
        (blkU1TH w (ghostBlkRnd rnd c) bga) tbE tbE)
      (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut) (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG))
    bga recs j

/-- **The block accumulator invariant** at slot `s`: lengths, the records' definitions, and every private scalar is
the ghost legacy unmasked sum plus `cs[j]·G_j`. -/
structure BlkAccJ (bga : Fp2 × Fp2 × Fp2) (s : ℕ) (recs : List SlotRec) (acc : Acc) : Prop where
  recs_len : recs.length = s
  recs_def : ∀ j r, recs[j]? = some r →
    ∃ df, (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define j (histOf bga.1 bga.2.1 bga.2.2 (recs.take j))
        r.draws = .ok df ∧
      ((shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind j = .host ↔ df.hosted ≠ [])
  cs_len : acc.cs.length = s
  sc_len : acc.scalars.length = s
  priv_ok : ∀ j, j < s → (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind j = .priv →
    (acc.scalars.getD j Fp2.zero).toK shdP_U = spG tag ioIn ioOut checkOpening w rnd c bga recs j +
      (acc.cs.getD j Fp2.zero).toK shdP_U * gJ (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) 23 a bRe bIm uRe
        uIm salts j

theorem blkAccJ_zero (bga : Fp2 × Fp2 × Fp2) :
    BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga 0 [] {} :=
  ⟨rfl, fun j r h => by simp at h, rfl, rfl, fun j hj => absurd hj (by omega)⟩

/-- The ghost legacy polynomial at slot `s` IS `polyS` at the view of the records `recs ++ [r]`. -/
theorem blkPoly_eq_polyS (bga : Fp2 × Fp2 × Fp2) (s : ℕ) (hs : s < 23) (recs : List SlotRec) (r : SlotRec)
    (hlen : recs.length = s) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s (histOf bga.1 bga.2.1 bga.2.2 recs) r.draws =
      .ok df) :
    cubeSum (blkU1SlotPolyK (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb) (csG w rnd c bga) s df) =
      spG tag ioIn ioOut checkOpening w rnd c bga (recs ++ [r]) s := by
  have hprogOK : progOKb (rowLog (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb))
      (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut)
      (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).geom.slots = true :=
    DefW16.progW16_shieldU1_okP _ rfl (by show 0 < 14; norm_num) (by show 0 < 14; norm_num) Ly.cnA Ly.cnM ioIn ioOut
  have hrsAt : (recs ++ [r])[s]? = some r := by
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl
  have hrsTake : (recs ++ [r]).take s = recs := by
    rw [← hlen, List.take_append_of_le_length le_rfl, List.take_length]
  have hsn : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s (histSeen (seenOf bga (recs ++ [r]) s) s)
      (drSeen (seenOf bga (recs ++ [r]) s) s) = .ok df := by
    rw [histSeen_seenOf, hrsTake, drSeen_seenOf bga (recs ++ [r]) s r hrsAt]
    exact hdf
  exact congrArg cubeSum (funext fun x => blkU1SlotPolyK_eq_polyS (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)
    (blkU1CmData (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb) rfl rfl (blkU1TA w (ghostBlkRnd rnd c))
      (blkU1TH w (ghostBlkRnd rnd c) bga) tbE tbE) (csG w rnd c bga) (blkU1Cs_eq_claimSem _ rfl rfl _ _ _ _)
    (DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut) (pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG)
    rfl hprogOK s (seenOf bga (recs ++ [r]) s) df hsn
    (shdU1_blk_tabsLenOk tag ioIn ioOut checkOpening Ly Pb s hs _ _ df hdf) x)

variable (H : HIn → Dig) (sel : ℕ → Option Lane) (prepared : PreparedPairSource) (stage : Stage)

/-- J's block loop data at the legacy instance. -/
noncomputable abbrev blkLoopD : (s : ℕ) → Fp2 → SlotData (atLog (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening
    Ly Pb)) ((fun _ => 14) s)) :=
  loopD (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel (blkRdJ w rnd c) prepared stage
    23 a bRe bIm uRe uIm salts

/-- **One step of J's block loop keeps `BlkAccJ`.** -/
theorem blkAccJ_step (bga : Fp2 × Fp2 × Fp2) (hsel : ∀ s, (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s =
      .priv → sel s = none)
    (s : ℕ) (hs : s < 23) (before next : SlotCursor) (sp : SlotProof)
    (hinv : BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga s before.recs before.acc)
    (h : advance H (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel
      (blkLoopD tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts sel prepared stage) prepared stage
      bga.1 bga.2.1 bga.2.2 s before = .ok (sp, next)) :
    BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga (s + 1) next.recs next.acc := by
  obtain ⟨pair, df, -, hdf, hc, hsc⟩ := advance_acc H _ (fun _ => 14) sel _ prepared stage _ _ _ s before next sp h
  obtain ⟨r, hrecs, hdr⟩ := advance_rec H _ (fun _ => 14) sel _ prepared stage _ _ _ s before next sp h
  rw [← hdr] at hdf
  change (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s (histOf bga.1 bga.2.1 bga.2.2 before.recs)
    r.draws = .ok df at hdf
  have hrl := hinv.recs_len
  have hcl := hinv.cs_len
  have hsl := hinv.sc_len
  refine ⟨by rw [hrecs, List.length_append, hrl]; rfl, fun j r' hr' => ?_, by rw [hc, List.length_append, hcl]; rfl,
    by rw [hsc, List.length_append, hsl]; rfl, fun j hj hkj => ?_⟩
  · rw [hrecs] at hr' ⊢
    by_cases hlt : j < s
    · rw [List.getElem?_append_left (by omega)] at hr'
      rw [List.take_append_of_le_length (by omega)]
      exact hinv.recs_def j r' hr'
    · by_cases heq : j = s
      · subst heq
        rw [List.getElem?_append_right (by omega), hrl, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hr'
        subst hr'
        rw [show (before.recs ++ [r]).take j = before.recs by
          rw [← hrl, List.take_append_of_le_length le_rfl, List.take_length]]
        exact ⟨df, hdf, (shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb j hs _ _ df hdf).1⟩
      · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton, hrl]; omega)] at hr'
        cases hr'
  · rw [hrecs, hsc, hc]
    by_cases hlt : j < s
    · rw [getD_snoc_lt _ _ _ _ (by omega), getD_snoc_lt _ _ _ _ (by omega)]
      unfold spG spSum
      rw [seenOf_snoc_lt bga before.recs r j (by omega)]
      exact hinv.priv_ok j hlt hkj
    · have hjs : j = s := by omega
      subst hjs
      rw [getD_append_eq _ _ _ _ hsl, getD_append_eq _ _ _ _ hcl]
      have hselj := hsel j hkj
      have hsc' := blk_priv_scalar tag ioIn ioOut checkOpening w rnd c sel (ConcreteSlots.scheduledPlane prepared stage)
        pair a bRe bIm uRe uIm salts j hselj hkj (histOf bga.1 bga.2.1 bga.2.2 before.recs) before.acc r.draws df hdf
        (slotC H (atLog (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) 14) j before.tr)
      refine hsc'.trans ?_
      exact congrArg (· + _) (blkPoly_eq_polyS tag ioIn ioOut checkOpening w rnd c bga j hs before.recs r hrl df hdf)

/-! ## 4. The edges -/

/-- **A host block slot's `SlotMaskArith`** (slots `2`, `14`-`18`) at a cursor meeting the invariant. -/
theorem blk_host_maskArith (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (plane : Lane → List Fp) (pair : Fp2)
    (s : ℕ) (hs : s < 23) (hsel : sel s = none)
    (hk : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s = .host) (recs : List SlotRec) (acc : Acc)
    (hinv : BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga s recs acc)
    (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s (histOf bga.1 bga.2.1 bga.2.2 recs) dr = .ok df)
    (cc : Fp2) :
    SlotMaskArith (pJ tag ioIn ioOut checkOpening (Ly := Ly) (Pb := Pb)) (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe
      uIm salts s (histOf bga.1 bga.2.1 bga.2.2 recs) acc df cc := by
  obtain ⟨-, -, hd1, -, -⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb s hs
  obtain ⟨-, -, hspec⟩ := shdU1_blk_hosted_spec tag ioIn ioOut checkOpening Ly Pb s hs _ dr df hdf
  have hpe := blk_poly_eq tag ioIn ioOut checkOpening w rnd c plane pair s _ dr df hdf
  rw [← hsel] at hpe
  have hz := blkU1_host_cubeSum_eq_hosted tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) bga hβ hα hbad s hs
    hk recs hinv.recs_len hinv.recs_def dr df hdf
  refine hostL_maskArith _ (blkRdJ w rnd c) sel plane pair 23 a bRe bIm uRe uIm salts s _ acc df cc
    (spG tag ioIn ioOut checkOpening w rnd c bga recs) hk hd1 ?_ (defineS_polyC _ _ _ rfl s _ dr df hdf) ?_ ?_ ?_
  · rw [hpe]
    exact blkU1_slot_indDeg tag ioIn ioOut checkOpening w tbE tbE (ghostBlkRnd rnd c) bga s hs _ dr df hdf
  · rw [hpe]
    exact hz
  · intro hk' hm
    obtain ⟨hlt, -, hpriv, hcan⟩ := hspec hk' hm
    exact ⟨⟨by rw [hinv.sc_len]; exact hlt, hinv.priv_ok hk'.1 hlt hpriv⟩, hcan⟩
  · intro hk' hm
    obtain ⟨-, h23, -, -⟩ := hspec hk' hm
    obtain ⟨h0, h64, -, -, hW⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb hk'.1 h23
    exact ⟨h23, h0, h64, hW⟩

/-- **`EdgeMaskArith` at every unselected block slot but the IO slots**, at a cursor meeting the invariant. -/
theorem blk_edge_unsel (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false) (s : ℕ) (hs : s < 23) (h21 : s ≠ 21) (h22 : s ≠ 22)
    (hsel : sel s = none) (before : SlotCursor)
    (hinv : BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga s before.recs before.acc) :
    EdgeMaskArith H (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel (blkRdJ w rnd c)
      prepared stage bga.1 bga.2.1 bga.2.2 23 a bRe bIm uRe uIm salts s before := by
  obtain ⟨hN0, hN64, hd1, hd5, hW⟩ := shdU1_blk_slot_bounds tag ioIn ioOut checkOpening Ly Pb s hs
  refine ⟨⟨hs, hN0, hN64, hW, hd1, lt_of_le_of_lt hd5 five_lt_gP⟩, ?_⟩
  show match sel s with
    | none => _
    | some lane => _
  rw [hsel]
  intro df hdf
  change (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s _ _ = .ok df at hdf
  cases hk : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s with
  | priv =>
    exact blk_priv_maskArith tag ioIn ioOut checkOpening w rnd c sel _ _ a bRe bIm uRe uIm salts s hs hsel hk _ _ _ df
      hdf _
  | host =>
    exact blk_host_maskArith tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts sel bga hβ hα hbad _ _ s hs
      hsel hk before.recs before.acc hinv _ df hdf _
  | standalone =>
    have hsC : s = 3 ∨ s = 19 ∨ s = 20 := by
      change shdP_slotKind s = SlotKind.standalone at hk
      interval_cases s <;> first | omega | simp [shdP_slotKind] at hk
    exact blk_sa_maskArith tag ioIn ioOut checkOpening w rnd c sel _ _ a bRe bIm uRe uIm salts s hsC hsel
      (histOf bga.1 bga.2.1 bga.2.2 before.recs) hα hbad before.acc _ df hdf _

/-- **The block's `LoopMaskArith`** at the legacy instance, from the IO slots' edges (`21`, `22`). -/
theorem blk_loopMaskArith (bga : Fp2 × Fp2 × Fp2) (hβ : bga.1.Canon) (hα : bga.2.2.Canon)
    (hbad : blkU1AlphaBad Ly Pb bga = false)
    (hsel : ∀ s, s ≠ 21 → s ≠ 22 → sel s = none)
    (hio : ∀ s, (s = 21 ∨ s = 22) → ∀ cur : SlotCursor, cur.pairs.agrees prepared →
      EdgeMaskArith H (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel (blkRdJ w rnd c)
        prepared stage bga.1 bga.2.1 bga.2.2 23 a bRe bIm uRe uIm salts s cur)
    (before : SlotCursor) (hp : before.pairs.agrees prepared) (hc : before.pairs.next = before.census.length)
    (hrecs : before.recs = []) (hacc : before.acc = {}) :
    LoopMaskArith H (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel (blkRdJ w rnd c)
      prepared stage bga.1 bga.2.1 bga.2.2 23 a bRe bIm uRe uIm salts 23 0 before := by
  have hselP : ∀ s, (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).kind s = .priv → sel s = none := by
    intro s hk
    refine hsel s (fun h => ?_) (fun h => ?_)
    · subst h; exact absurd hk (by show shdP_slotKind 21 ≠ .priv; decide)
    · subst h; exact absurd hk (by show shdP_slotKind 22 ≠ .priv; decide)
  refine invLoopMaskArith H (jNoLeg (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb)) (fun _ => 14) sel prepared
    stage bga.1 bga.2.1 bga.2.2 (blkRdJ w rnd c) 23 a bRe bIm uRe uIm salts
    (fun s cur => s < 23 → BlkAccJ tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga s cur.recs cur.acc)
    (fun s b n sp _ hi hadv hs1 => blkAccJ_step tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts H sel
      prepared stage bga hselP s (by omega) b n sp (hi (by omega)) hadv) 23 0 before hp hc ?_ ?_
  · intro _
    rw [hrecs, hacc]
    exact blkAccJ_zero tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts bga
  · intro i _ hi cur hcp _ hinv
    by_cases hio' : i = 21 ∨ i = 22
    · exact hio i hio' cur hcp
    · exact blk_edge_unsel tag ioIn ioOut checkOpening w rnd c a bRe bIm uRe uIm salts H sel prepared stage bga hβ hα
        hbad i (by omega) (by omega) (by omega) (hsel i (by omega) (by omega)) cur (hinv (by omega))

end Block

/-! ## Non-vacuity -/

/-- Witness: the empty records and accumulator meet the length part of `BlkAccJ` at `0`; failure control: one record
does not. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List SlotRec
  premises recs := recs = []
  honestAccepts recs := recs.length = 0 ∧ ¬ ([⟨[], Fp2.zero, Fp2.zero, Fp2.zero, [], [], [], Fp2.zero⟩] :
    List SlotRec).length = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨[], rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.BlkHostJ
