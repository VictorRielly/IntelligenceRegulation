/-
The block route clause at J (item 4 of the J8 lane record): `HonestCursorJG2.hBlkDet`'s route conjunct, at every
reachable block cursor.

* `cursor_recs_canon`: along `proveSlotCursor`, every recorded draw is canonical (each step appends a record whose
  draws are drawn challenges, `BlkHostJ.advance_rec`, canonical by `chalVec_canon`).
* `jBga_canon`: the block's `β` and `α` are canonical (drawn challenges).
* `routeOk_snoc`: a table list with no IO table before one selected private table of the lane routes.
* `blkIo_define_ok`: at block IO slots `21`, `22` the definition accepts wherever the history is canonical (the slots'
  `nonzero` list is empty), and the accepted table list routes on the slot's lane (`BlkIoJ.io_tabs`).
* **`blk_route_J`**: the route check accepts at every block slot, canonical `β`, `α` and recorded draws.
* **`blk_route_cursor`**: the clause in the form `HonestCursorJG2.hBlkDet` asks, at every cursor reached from the
  empty start.

Non-vacuity: `routeOk .input` holds on an `A` table then one `Inp` table (fixture); failure control: the same list
with an `Out` table appended fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkIoWireJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteIncJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.RouteBlkJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.HonestClassify (SlotData)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.HonestShieldU1 (shdU1_layer shdU1_blkPub)
open ZK60.Exec.Block.Join.W16U1 (cfgU1 progW16_slot)
open ZK60.Block (BlockPublic)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.BlkHostJ (advance_rec)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (blkP_eq)
open ZK60.Lib.SegmentRun.JHonest.BlkIoJ (io_tabs ioCm)
open ZK60.Lib.SegmentRun.JHonest.BlkIoWireJ (blk_sel21 blk_sel22)
open ZK60.Lib.SegmentRun.JHonest.RouteIncJ (jStRoute_some_of jStRoute_none)

/-! ## 1. Reachable cursors record canonical draws -/

/-- **Every recorded draw along `proveSlotCursor` is canonical**, if the start's are. -/
theorem cursor_recs_canon (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
    (b g a : Fp2) :
    ∀ (i s : ℕ) (cur0 cur : SlotCursor), proveSlotCursor H P elog sel D prepared stage b g a i s cur0 = some cur →
      (∀ r ∈ cur0.recs, ∀ x ∈ r.draws, x.Canon) → ∀ r ∈ cur.recs, ∀ x ∈ r.draws, x.Canon
  | 0, _, cur0, cur, h, h0 => by
    have he : cur0 = cur := Option.some.inj h
    subst he
    exact h0
  | i + 1, s, cur0, cur, h, h0 => by
    unfold proveSlotCursor at h
    split at h
    · rename_i sp cur' hadv
      obtain ⟨r, hrecs, hdr⟩ := advance_rec H P elog sel D prepared stage b g a s cur0 cur' sp hadv
      refine cursor_recs_canon H P elog sel D prepared stage b g a i (s + 1) cur' cur h ?_
      intro r' hr' x hx
      rw [hrecs] at hr'
      rcases List.mem_append.mp hr' with h1 | h1
      · exact h0 r' h1 x hx
      · rw [List.mem_singleton] at h1
        subst h1
        rw [hdr] at hx
        exact chalVec_canon H _ _ x hx
    · cases h

/-- **The block's `β` and `α` are canonical**: drawn challenges. -/
theorem jBga_canon (H : HIn → Dig) {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (t : Tr) :
    (jBga H J core t).1.1.Canon ∧ (jBga H J core t).1.2.2.Canon :=
  ⟨canon_challengeFp2Of _, canon_challengeFp2Of _⟩

/-! ## 2. The IO slots' definitions route -/

/-- **A routable table list**: no IO table, then one private table of the lane. -/
theorem routeOk_snoc (ln : Lane) (l : List Tab) (p : Priv) (hl : ∀ q, Tab.priv q ∈ l → q.cm = .a)
    (hp : Blk.ioLane p.cm = some ln) : routeOk ln (l ++ [.priv p]) = true := by
  unfold routeOk
  rw [List.filter_append, List.any_append]
  rw [List.filter_eq_nil_iff.mpr ?h1]
  rw [List.any_eq_false.mpr ?h2]
  · simp [hp]
  case h1 =>
    intro tb htb
    cases tb with
    | priv q => simp [hl q htb, Blk.ioLane]
    | eq _ _ => simp
    | pub _ => simp
  case h2 =>
    intro tb htb
    cases tb with
    | priv q => simp [hl q htb, Blk.ioLane]
    | eq _ _ => simp
    | pub _ => simp

section Io

variable (tag : MTag) (ioIn ioOut : ℕ)
  (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  {Ly : ShieldLayer} {Pb : BlockPublic (shieldShape Ly)}

/-- **IO slots `21`, `22` define and route** wherever the history is canonical. -/
theorem blkIo_define_ok (s : ℕ) (hs : s = 21 ∨ s = 22) (hist : Hist) (dr : List Fp2) (hc : HistCanon hist dr) :
    ∃ df, (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df ∧
      routeOk (if s = 21 then .input else .output) df.tabs = true := by
  obtain ⟨ak, hk', hslot⟩ := progW16_slot (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut s (by omega)
  have hnz : ((Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut).getD s SlotS.empty).nonzero = [] := by
    rw [hslot]
    rcases hs with rfl | rfl
    · show (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) 21).nonzero = []
      rw [rawSlot21_u1]
    · show (Exec.Block.DefW16.rawSlot (cfgU1 Ly.cnA Ly.cnM) 22).nonzero = []
      rw [rawSlot22_u1]
  have hdefEq : (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define =
      defineS (Exec.Block.DefW16.progW16 (cfgU1 Ly.cnA Ly.cnM) ioIn ioOut)
        (Exec.Block.Join.W16U1.Tab.pubsU1 Pb (shdP_bitLay Ly) (shdP_w16Pub Ly Pb) (shieldShape Ly).nG) := rfl
  have hok : ∃ df, (shdU1_blkParams tag ioIn ioOut checkOpening Ly Pb).define s hist dr = .ok df := by
    rw [hdefEq]
    unfold defineS
    rw [ite_eq_left hc, hnz]
    exact ⟨_, rfl⟩
  obtain ⟨df, hdf⟩ := hok
  refine ⟨df, hdf, ?_⟩
  obtain ⟨l, p, htabs, hcm, -, -, -, -, hl, -, -⟩ := io_tabs tag ioIn ioOut checkOpening s hs hist dr df hdf
  rw [htabs]
  refine routeOk_snoc _ l p hl ?_
  rw [hcm]
  rcases hs with rfl | rfl <;> rfl

end Io

/-! ## 3. The block route clause -/

/-- **The block route clause**: at every block slot, wherever `β`, `α` and the recorded draws are canonical, the
route check accepts. -/
theorem blk_route_J (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks) (i : ℕ)
    (b g a : Fp2) (hb : b.Canon) (ha : a.Canon) (recs : List SlotRec)
    (hrecs : ∀ r ∈ recs, ∀ x ∈ r.draws, x.Canon) (t : Tr) :
    jStRoute P.H (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val i) i (histOf b g a recs) t = .ok () := by
  have hc : ∀ dr : List Fp2, (∀ x ∈ dr, x.Canon) → HistCanon (histOf b g a recs) dr := by
    intro dr hdr
    refine ⟨ha, hb, ?_, hdr⟩
    intro l hl x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact hrecs r hr x hx
  have hdefEq : (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN).define =
      (shdU1_blkParams P.stageTag P.ioIn P.ioOut P.checkOpening (shdU1_layer k.val k.isLt)
        (shdU1_blkPub P.statement hR k.val k.isLt)).define := by
    show ((cfgAlgs P).middle k).P.define = _
    rw [blkP_eq P hR k]
    rfl
  have hdr := chalVec_canon P.H ((StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN).draws i) t
  by_cases h21 : i = 21
  · subst h21
    rw [blk_sel21 k]
    obtain ⟨df, hdf, hr⟩ := blkIo_define_ok P.stageTag P.ioIn P.ioOut P.checkOpening 21 (Or.inl rfl) _ _ (hc _ hdr)
    rw [← hdefEq] at hdf
    exact jStRoute_some_of P.H _ .input 21 _ t df hdf hr
  · by_cases h22 : i = 22
    · subst h22
      rw [blk_sel22 k]
      obtain ⟨df, hdf, hr⟩ := blkIo_define_ok P.stageTag P.ioIn P.ioOut P.checkOpening 22 (Or.inr rfl) _ _ (hc _ hdr)
      rw [← hdefEq] at hdf
      exact jStRoute_some_of P.H _ .output 22 _ t df hdf hr
    · rw [BlkWireJ.blk_selected_none k.val i h21 h22]
      exact jStRoute_none P.H _ i _ t

/-- **The block route clause at every cursor reached from the empty start**, at the block's drawn `β`, `α`
(`HonestCursorJG2.hBlkDet`'s route conjunct). -/
theorem blk_route_cursor (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    {SrcC FP : Type} (J : JParams SrcC FP) (core : Core) (tA : Tr)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((cfgAlgs P).middle k).P ((fun _ => ((cfgAlgs P).middle k).P.endpointLogN) s)))
    (prepared : PreparedPairSource) (stage : Stage) (cur0 : SlotCursor) (h0 : cur0.recs = []) (i : ℕ)
    (cur : SlotCursor)
    (hcur : proveSlotCursor P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) D prepared stage (jBga P.H J core tA).1.1 (jBga P.H J core tA).1.2.1
      (jBga P.H J core tA).1.2.2 i 0 cur0 = some cur) :
    jStRoute P.H (StageV.atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val i) i (histOf (jBga P.H J core tA).1.1 (jBga P.H J core tA).1.2.1
        (jBga P.H J core tA).1.2.2 cur.recs) cur.tr = .ok () :=
  blk_route_J P hR k i _ _ _ (jBga_canon P.H J core tA).1 (jBga_canon P.H J core tA).2 cur.recs
    (cursor_recs_canon P.H _ _ _ D prepared stage _ _ _ i 0 cur0 cur hcur (by rw [h0]; intro r hr; cases hr)) cur.tr

/-! ## Non-vacuity -/

/-- An `A` table, then one `Inp` table. -/
def fxRouteBlk : List Tab := [.priv ⟨.a, [(0, Fp2.one)], 19, [], 0, 0⟩, .priv ⟨.inp, [(0, Fp2.one)], 19, [], 0, 0⟩]

/-- Non-vacuity: `routeOk .input` holds on `fxRouteBlk` (as `routeOk_snoc` predicts); failure control: an `Out` table
appended makes it fail. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises l := l = fxRouteBlk
  honestAccepts l := routeOk .input l = true ∧
    routeOk .input (l ++ [.priv ⟨.out, [(0, Fp2.one)], 19, [], 0, 0⟩]) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨fxRouteBlk, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.RouteBlkJ
