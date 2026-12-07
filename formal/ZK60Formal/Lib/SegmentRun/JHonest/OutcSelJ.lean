/-
The selected-slot clause of the OUT-C cursor clauses at J (item 4 of the J8 lane record): `HonestCursorJG2.hOutDet`'s
`take`, `checkSelected` and `pushAll` conjuncts at OUT-C slot `0`.

* `outc_selShape`: the installed OUT-C definition at slot `0` (`outcDefIO`, which never refuses) has the selected
  shape: an equality table and an `A` table, then the `Inp` table, one unit slice of log `19` whose point is the
  verdict row's `7` fixed bits then `ρ_0 .. ρ_11`.
* **`outc_sel_J`**: the selected-slot conjuncts at every cursor reached from a start on the OUT-C schedule, for a
  canonical source.

Non-vacuity: the OUT-C schedule selects slot `0` on the input lane and no other slot (fixture: slot `1`); failure
control: slot `0` is not on the output lane.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlkSelJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteOutJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSlot0J

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.OutcSelJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs outInstanceV proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor scheduledSlotTakes)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (expectedPairs)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon)
open ZK60.Lib.SegmentRun.JHonest.SelCheckJ
open ZK60.Lib.SegmentRun.JHonest.BlkSelJ (slotData_terms_len pair_getD_canon)

/-- **The installed OUT-C definition at slot `0` has the selected shape.** -/
theorem outc_selShape (P : NativeWiring.ShieldInstance) (hist : Hist) (dr : List Fp2) (plane : List Fp)
    (hplane : 2 ^ 19 ≤ plane.length) (df : SlotDef)
    (hdf : (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define 0 hist dr = .ok df) :
    SelShape (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) 0 .input plane df := by
  have hdf' : (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define 0 hist dr =
      StageV.outcDefIO (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) (shdP_outcGeo P.outRow) dr :=
    rfl
  rw [hdf', outcDefIO_ok] at hdf
  obtain rfl := (Except.ok.inj hdf)
  have hlog : (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).bOutLog = 19 := by
    show Nat.log2 (128 * 4096) = 19
    rw [show 128 * 4096 = 2 ^ 19 by norm_num]
    exact Nat.log2_two_pow
  have htb : (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).tBits = 7 := shdP_clog2_128
  have hdb : (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).dBits = 12 :=
    (shdP_outcPub_logs P.statement P.weightsDigest).2.2.2
  refine ⟨[_, _], _, rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq
    · cases hq
    · cases hq
      simp [Blk.ioLane]
  · show 0 < (slotShape (outInstanceV P).bp 0).2.1
    rw [show slotShape (outInstanceV P).bp 0 = (12, 1, 2) from
      OutcSlot0J.outc_slotShape0 P.stageTag P.statement P.weightsDigest P.outRow P.verdict]
    decide
  · show (fixedBits _ _ ++ rhoC 0 _).length = _
    rw [List.length_append, fixedBits, rhoC, List.length_map, List.length_map, List.length_range,
      List.length_range', htb, hdb, hlog]
  · show 2 ^ (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).bOutLog ≤ plane.length
    rw [hlog]
    exact hplane
  · show 2 ^ (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict).bOutLog ≤ width
    rw [hlog]
    decide
  · intro rho hr x hx
    simp only [claimPoint, fixedBits, rhoC, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp] at hx
    rcases hx with ⟨b, -, rfl⟩ | ⟨k, -, rfl⟩
    · split
      · exact Fp2.canon_one
      · exact Fp2.canon_zero
    · show (rho.getD k Fp2.zero).Canon
      rw [List.getD_eq_getElem?_getD]
      cases h : rho[k]? with
      | none => exact Fp2.canon_zero
      | some y => exact hr y (List.mem_of_getElem? h)

/-- **The OUT-C selected-slot conjuncts** of `HonestCursorJG2.hOutDet` at every cursor reached from a start on the
OUT-C schedule, for a canonical source. -/
theorem outc_sel_J (P : NativeWiring.ShieldInstance) (smp : NativeWiring.NativeSample) (hPC : PairsCanon smp.prepared)
    (b g a : Fp2) (cur0 : SlotCursor) (h2 : cur0.pairs.agrees smp.prepared) (h3 : cur0.pairs.next = expectedPairs .outC)
    (h4 : cur0.pairs.next = cur0.census.length) (i : ℕ) (cur : SlotCursor)
    (hcur : proveSlotCursor P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel
      ((cfgAlgs P).outSlot smp) smp.prepared .outC b g a i 0 cur0 = some cur) :
    ∀ (lane : Lane), jOutcSel i = some lane →
      (∃ tk, cur.pairs.take .outC lane = some tk) ∧
      (∀ r, let ab := smp.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
       jStSlotProve P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
         (OwnedSlot.ownSlotData _ ((cfgAlgs P).outSlot smp i) lane
           (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
         (some lane) i (histOf b g a cur.recs) cur.acc cur.tr = .ok r →
       (∃ sel, OwnedSlot.checkSelected (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN)
         (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
         lane i (histOf b g a cur.recs) r = .ok sel) ∧
       (∃ cen', pushAll cur.census .outC r.2.2.2.1 = some cen')) := by
  intro lane hsel
  have hi : i = 0 ∧ lane = .input := by
    by_cases h0 : i = 0
    · subst h0
      exact ⟨rfl, (Option.some.inj hsel).symm⟩
    · rw [show jOutcSel i = none by simp [jOutcSel, h0]] at hsel
      cases hsel
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨-, hcn, hn⟩ := cursor_pairs P.H _ _ _ _ smp.prepared _ b g a 0 0 cur0 cur hcur h2 h4
  have hsite : Stage.outC.site .input = some cur.pairs.next ∧ cur.pairs.next < sites := by
    rw [hn, h3]
    exact ⟨rfl, by decide⟩
  refine ⟨?_, ?_⟩
  · refine take_at_cursor P.H _ _ _ _ smp.prepared _ b g a 0 cur0 cur hcur h2 h4 .input ?_ ?_
    · rw [← hn]; exact hsite.1
    · rw [← hn]; exact hsite.2
  · intro r ab hr
    obtain ⟨sel, hck, hemit, hok⟩ := checkSelected_of_prove P.H _ ((cfgAlgs P).outSlot smp 0) .input
      (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) _ (pair_getD_canon smp.prepared hPC cur.pairs.next) 0
      (histOf b g a cur.recs) cur.acc cur.tr r hr
      (fun df hdf => outc_selShape P _ _ _ (by rw [sourcePlane_length smp.prepared _ hsite.2]; decide) df hdf)
      (fun df c full => slotData_terms_len _ _ _ _ _ _ 0 _ _ df c full)
    refine ⟨⟨sel, hck⟩, ?_⟩
    rw [hemit]
    refine pushAll_single cur.census _ .input sel.record cur.pairs.next hsite.1 ?_
    rw [← hcn]
    exact hok _

/-! ## Non-vacuity -/

/-- Non-vacuity: OUT-C selects slot `0` on the input lane and not slot `1` (fixture); failure control: slot `0` is not
on the output lane. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := jOutcSel 0 = some .input ∧ jOutcSel n = none ∧ jOutcSel 0 ≠ some .output

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(1 : ℕ), rfl, rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.OutcSelJ
