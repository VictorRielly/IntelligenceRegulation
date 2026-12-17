/-
The selected-slot clause of the block cursor clauses at J (item 4 of the J8 lane record): `HonestCursorJG2.hBlkDet`'s
`take`, `checkSelected` and `pushAll` conjuncts at block IO slots `21`, `22`.

* `patchSelected_len`, `slotData_terms_len`: J's slot data has one private word per private table.
* `pair_getD_canon`: the pair read at any index of a canonical source is canonical.
* `io_coords`: the IO slots' selected table reads `ρ_0 .. ρ_18`.
* `blk_slotShape_io`: the IO slots' schedule entry is `(19, 1, 2)`.
* `blk_selShape`: every definition of the installed block `define` at IO slot `21` / `22` has the selected shape.
* `blk_takes21`, `blk_takes22`: no slot before `21` is selected, slot `21` is.
* **`blk_sel_J`**: the selected-slot conjuncts at every cursor reached from the empty start, for a canonical source.

Non-vacuity: the block schedule selects `21` and `22` and nothing before `21` (fixture: block `0`); failure control:
slot `20` is not selected.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SelCheckJ
import ZK60Formal.Lib.SegmentRun.JHonest.IncSelJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.BlkSelJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.HonestClassify (SlotData)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.HonestShieldU1 (shdU1_layer shdU1_blkPub)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 progW16_slot)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor scheduledSlotTakes)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (expectedPairs)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (blkP_eq blk_selected_none)
open ZK60.Lib.SegmentRun.JHonest.BlkIoJ (io_tabs ioCm)
open ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ (blk_sel21 blk_sel22 blk_site_in blk_site_out)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon)
open ZK60.Lib.SegmentRun.JHonest.SelectedRetargetJ (privTabCount stgPrivVals_len_count)
open ZK60.Lib.SegmentRun.JHonest.SelCheckJ

/-! ## 1. Private words, pairs -/

theorem patchSelected_len (sel : Option Lane) (plane : Lane → List Fp) (pair : Fp2) (tabs : List Tab)
    (rho es words : List Fp2) : (ConcreteSlots.patchSelected sel plane pair tabs rho es words).length = words.length := by
  unfold ConcreteSlots.patchSelected
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact List.length_set

/-- **J's slot data has one private word per private table.** -/
theorem slotData_terms_len (P : BlockParams) (assign : Hist → Cm → Block.ZClaim → shdP_K) (select : ℕ → Option Lane)
    (plane : Lane → List Fp) (M : MTable) (pair : Fp2) (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (full : List Fp2) :
    privTabCount df.tabs ≤
      ((ConcreteSlots.slotData shdP_U shdP_hbij P assign select plane M pair).terms s hist acc df c full).length := by
  show privTabCount df.tabs ≤ (ConcreteSlots.privateWords shdP_U shdP_hbij P (assign hist) (select s) plane pair df
    (full.take (slotShape P s).1) (full.drop (slotShape P s).1)).length
  unfold ConcreteSlots.privateWords
  rw [patchSelected_len, stgPrivVals_len_count]

/-- **The pair read at any index of a canonical source is canonical.** -/
theorem pair_getD_canon (src : PreparedPairSource) (hc : PairsCanon src) (n : ℕ) :
    (⟨(src.pairs.getD n (Fp.zero, Fp.zero)).1, (src.pairs.getD n (Fp.zero, Fp.zero)).2⟩ : Fp2).Canon := by
  rw [List.getD_eq_getElem?_getD]
  cases h : src.pairs[n]? with
  | none => exact Fp2.canon_zero
  | some q => exact hc q (List.mem_of_getElem? h)

/-! ## 2. The IO slots' definitions -/

section Io

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}

/-- **The IO slots' selected table reads `ρ_0 .. ρ_18`.** -/
theorem io_coords (s : ℕ) (hs : s = 21 ∨ s = 22) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hdf : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df) :
    ∃ l p, df.tabs = l ++ [.priv p] ∧ p.coords = (List.range' 0 19).map Coord.rho := by
  obtain ⟨-, hdfEq⟩ := defineS_ok hdf
  obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut s (by omega)
  rw [hslot] at hdfEq
  subst hdfEq
  rcases hs with rfl | rfl
  · rw [rawSlot21_u1]
    refine ⟨[_, _], _, rfl, ?_⟩
    show List.map (CoordS.eval _) (DefW16.rhoC 0 19) = _
    rw [DefW16.rhoC, List.map_map]
    rfl
  · rw [rawSlot22_u1]
    refine ⟨[_, _], _, rfl, ?_⟩
    show List.map (CoordS.eval _) (DefW16.rhoC 0 19) = _
    rw [DefW16.rhoC, List.map_map]
    rfl

end Io

/-- A point of `ρ` coordinates is canonical at canonical `ρ`. -/
theorem claimPoint_rho_canon (p : Priv) (n : ℕ) (hc : p.coords = (List.range' 0 n).map Coord.rho) (rho : List Fp2)
    (hr : ∀ x ∈ rho, x.Canon) : ∀ x ∈ claimPoint p rho, x.Canon := by
  intro x hx
  unfold claimPoint at hx
  rw [hc, List.map_map, List.mem_map] at hx
  obtain ⟨k, -, rfl⟩ := hx
  show (rho.getD k Fp2.zero).Canon
  rw [List.getD_eq_getElem?_getD]
  cases h : rho[k]? with
  | none => exact Fp2.canon_zero
  | some y => exact hr y (List.mem_of_getElem? h)

theorem blk_slotShape_io (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (e : ℕ)
    (i : ℕ) (hi : i = 21 ∨ i = 22) : slotShape (StageV.atLog ((cfgAlgs P).middle k).P e) i = (19, 1, 2) := by
  show ((cfgAlgs P).middle k).P.geom.slots.getD i (0, 0, 0) = _
  rw [blkP_eq P hR k]
  show Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) = _
  rcases hi with rfl | rfl <;> decide

/-- **Every definition of the installed block `define` at an IO slot has the selected shape.** -/
theorem blk_selShape (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (i : ℕ)
    (lane : Lane) (hsel : Blk.selected k.val i = some lane) (hist : Hist) (dr : List Fp2) (plane : List Fp)
    (hplane : 2 ^ 19 ≤ plane.length) (df : SlotDef)
    (hdf : (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN).define i hist dr = .ok df) :
    SelShape (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN) i lane plane df := by
  have hi : (i = 21 ∧ lane = .input) ∨ (i = 22 ∧ lane = .output) := by
    by_cases h21 : i = 21
    · subst h21
      rw [blk_sel21 k] at hsel
      exact Or.inl ⟨rfl, (Option.some.inj hsel).symm⟩
    · by_cases h22 : i = 22
      · subst h22
        rw [blk_sel22 k] at hsel
        exact Or.inr ⟨rfl, (Option.some.inj hsel).symm⟩
      · rw [blk_selected_none k.val i h21 h22] at hsel
        cases hsel
  have hi' : i = 21 ∨ i = 22 := by rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hdf' : (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening (shdU1_layer k.val k.isLt)
      (shdU1_blkPub P.statement hR k.val k.isLt)).define i hist dr = .ok df := by
    have hEq : (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN).define =
        (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening (shdU1_layer k.val k.isLt)
          (shdU1_blkPub P.statement hR k.val k.isLt)).define := by
      show ((cfgAlgs P).middle k).P.define = _
      rw [blkP_eq P hR k]
      rfl
    rw [← hEq]
    exact hdf
  obtain ⟨l, p, htabs, hcm, hsl, hlog, hext, hcl, hl, -, -⟩ :=
    io_tabs P.stageTag P.ioIn P.ioOut P.checkOpening i hi' hist dr df hdf'
  obtain ⟨l', p', htabs', hco⟩ := io_coords P.stageTag P.ioIn P.ioOut P.checkOpening i hi' hist dr df hdf'
  have hpp : p' = p := by
    have h1 := congrArg List.getLast? (htabs'.symm.trans htabs)
    rw [List.getLast?_concat, List.getLast?_concat] at h1
    exact Tab.priv.inj (Option.some.inj h1)
  subst hpp
  refine ⟨l, p', htabs, ?_, ?_, ?_, by rw [hcl, hlog], hsl, by rw [hlog]; exact hplane, by rw [hlog]; decide,
    claimPoint_rho_canon p' 19 hco⟩
  · rw [hcm]
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro q hq
    rw [hl q hq]
    simp [Blk.ioLane]
  · rw [blk_slotShape_io P hR k _ i hi', hext]
    decide

/-! ## 3. The pair schedule -/

theorem blk_takes21 (k : ℕ) : scheduledSlotTakes (Blk.selected k) 21 0 = 0 :=
  takes_zero _ 21 0 (fun j _ hj => blk_selected_none k j (by omega) (by omega))

theorem blk_takes22 (k : Fin blocks) : scheduledSlotTakes (Blk.selected k.val) 22 0 = 1 := by
  rw [takes_succ, blk_takes21, Nat.zero_add, blk_sel21 k]
  rfl

/-! ## 4. The selected-slot clause -/

/-- **The block selected-slot conjuncts** of `HonestCursorJG2.hBlkDet` at every cursor reached from a start on the
block's schedule, for a canonical source. -/
theorem blk_sel_J (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    (smp : NativeWiring.NativeSample) (hPC : PairsCanon smp.prepared) (b g a : Fp2) (cur0 : SlotCursor)
    (h2 : cur0.pairs.agrees smp.prepared) (h3 : cur0.pairs.next = expectedPairs (.block k))
    (h4 : cur0.pairs.next = cur0.census.length) (i : ℕ) (cur : SlotCursor)
    (hcur : proveSlotCursor P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) ((cfgAlgs P).blockSlot smp k) smp.prepared (.block k.val) b g a i 0 cur0 = some cur) :
    ∀ (lane : Lane), Blk.selected k.val i = some lane →
      (∃ tk, cur.pairs.take (.block k.val) lane = some tk) ∧
      (∀ r, let ab := smp.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
       jStSlotProve P.H (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN)
         (OwnedSlot.ownSlotData _ ((cfgAlgs P).blockSlot smp k i) lane
           (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
         (some lane) i (histOf b g a cur.recs) cur.acc cur.tr = .ok r →
       (∃ sel, OwnedSlot.checkSelected (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN)
         (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
         lane i (histOf b g a cur.recs) r = .ok sel) ∧
       (∃ cen', pushAll cur.census (.block k.val) r.2.2.2.1 = some cen')) := by
  intro lane hsel
  obtain ⟨-, hcn, hn⟩ := cursor_pairs P.H _ _ _ _ smp.prepared _ b g a i 0 cur0 cur hcur h2 h4
  have hsite : (Stage.block k.val).site lane = some cur.pairs.next ∧ cur.pairs.next < sites := by
    rw [hn, h3]
    by_cases h21 : i = 21
    · subst h21
      rw [blk_sel21 k] at hsel
      obtain rfl := (Option.some.inj hsel).symm
      rw [blk_takes21, blk_site_in k]
      refine ⟨rfl, ?_⟩
      have := k.isLt
      simp only [expectedPairs, sites, planes, blocks] at this ⊢
      omega
    · by_cases h22 : i = 22
      · subst h22
        rw [blk_sel22 k] at hsel
        obtain rfl := (Option.some.inj hsel).symm
        rw [blk_takes22 k, blk_site_out k]
        refine ⟨by simp only [expectedPairs]; congr 1, ?_⟩
        have := k.isLt
        simp only [expectedPairs, sites, planes, blocks] at this ⊢
        omega
      · rw [blk_selected_none k.val i h21 h22] at hsel
        cases hsel
  refine ⟨?_, ?_⟩
  · refine take_at_cursor P.H _ _ _ _ smp.prepared _ b g a i cur0 cur hcur h2 h4 lane ?_ ?_
    · rw [← hn]; exact hsite.1
    · rw [← hn]; exact hsite.2
  · intro r ab hr
    obtain ⟨sel, hck, hemit, hok⟩ := checkSelected_of_prove P.H _ ((cfgAlgs P).blockSlot smp k i) lane
      (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) _ (pair_getD_canon smp.prepared hPC cur.pairs.next) i
      (histOf b g a cur.recs) cur.acc cur.tr r hr
      (fun df hdf => blk_selShape P hR k i lane hsel _ _ _
        (by rw [sourcePlane_length smp.prepared _ hsite.2]; decide) df hdf)
      (fun df c full => slotData_terms_len _ _ _ _ _ _ i _ _ df c full)
    refine ⟨⟨sel, hck⟩, ?_⟩
    rw [hemit]
    refine pushAll_single cur.census _ lane sel.record cur.pairs.next hsite.1 ?_
    rw [← hcn]
    exact hok _

/-! ## Non-vacuity -/

/-- Non-vacuity: at block `0` the schedule selects `21` and `22` and nothing before `21`; failure control: slot `20`
is not selected. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Fin blocks
  premises k := k = ⟨0, by decide⟩
  honestAccepts k := Blk.selected k.val 21 = some .input ∧ Blk.selected k.val 22 = some .output ∧
    scheduledSlotTakes (Blk.selected k.val) 21 0 = 0 ∧ Blk.selected k.val 20 = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨⟨0, by decide⟩, rfl, blk_sel21 _, blk_sel22 _, blk_takes21 0, blk_selected_none 0 20 (by decide) (by decide)⟩

end ZK60.Lib.SegmentRun.JHonest.BlkSelJ
