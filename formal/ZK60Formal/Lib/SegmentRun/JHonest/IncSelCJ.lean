/-
The selected-slot clause of the IN-C cursor clauses at J (item 4 of the J8 lane record): `HonestCursorJG2.hInDet`'s
`take`, `checkSelected` and `pushAll` conjuncts at IN-C slot `1`.

* `inc_selShape`: wherever the installed IN-C definition at slot `1` accepts (`incDefQZC_eq_of_ok`), it has the
  selected shape: eight tables with no IO table, then the `Out` table, one unit slice of log `19` whose point is
  `ρ_5 .. ρ_11` then the embedding point `r_emb` (the head's draws `3 .. 14`, canonical).
* **`inc_sel_J`**: the selected-slot conjuncts at every cursor reached from a start on the IN-C schedule, for a
  canonical source and a canonical head of `15` draws.

Non-vacuity: the IN-C schedule selects slot `1` on the output lane and not slot `0` (fixture: slot `0`); failure
control: slot `1` is not on the input lane.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutcSelJ
import ZK60Formal.Lib.SegmentRun.JHonest.RouteIncJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.IncSelCJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor scheduledSlotTakes)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (expectedPairs)
open ZK60.Lib.SegmentRun.JHonest.IncSelJ (PairsCanon)
open ZK60.Lib.SegmentRun.JHonest.SelCheckJ
open ZK60.Lib.SegmentRun.JHonest.BlkSelJ (slotData_terms_len pair_getD_canon)

/-- **Wherever the installed IN-C definition at slot `1` accepts, it has the selected shape**, at a canonical head of
`15` draws. -/
theorem inc_selShape (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (ch : List Fp2) (hchLen : ch.length = 15) (hchCan : ∀ a ∈ ch, a.Canon) (hist : Hist) (t : Tr) (H : HIn → Dig)
    (plane : List Fp) (hplane : 2 ^ 19 ≤ plane.length) (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN 1)).define 1 hist
        (Tr.challengeFp2Vec H t ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN 1)).draws 1)).1 = .ok df) :
    SelShape (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN 1)) 1 .output plane df := by
  have hvi : inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
    unfold inInstanceV cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig
    dsimp only
    rw [hEmb]
  rw [hvi] at hdf ⊢
  have hti : (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).tiLog = 12 :=
    (shdP_incPub_logs P.statement P.embeddingDigest (embFoldL P.statement.inp)).1
  have hdl : (Tr.challengeFp2Vec H t ((StageV.atLog ((shdVi P.stageTag P.statement P.embeddingDigest
      P.inRow).bp (incCtx (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub ch))
      (incElog (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub
        (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo.bLogN 1)).draws 1)).1.length = 17 := by
    rw [chalVec_length]
    show incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) 1 = 17
    simp [incDraws, hti]
  have hshape := IncSelJ.inc_slotShape1_atLog P.stageTag P.statement P.embeddingDigest P.inRow
    (incCtx (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub ch)
    (incElog (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub
      (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo.bLogN 1)
  change StageV.incDefQZC (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp))
      (shdP_incGeo P.inRow) (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch)
      _ = .ok df at hdf
  have hEq := incDefQZC_eq_of_ok _ _ _ hti _ hdl (chalVec_canon _ _ _) df hdf
  subst hEq
  have htb : (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).tBits = 7 := shdP_clog2_128
  have hbin : (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).bInLog = 19 := by
    show Nat.log2 (128 * 4096) = 19
    rw [show 128 * 4096 = 2 ^ 19 by norm_num]
    exact Nat.log2_two_pow
  have hrE : (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch).rEmb = ch.drop 3 :=
    rfl
  refine ⟨[_, _, _, _, _, _, _, _], _, rfl, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> cases hq <;> simp [Blk.ioLane]
  · rw [hshape]
    exact Nat.one_pos
  · show (rhoC _ _ ++ fixedC _).length = _
    rw [List.length_append, rhoC, fixedC, List.length_map, List.length_map, List.length_range', hrE,
      List.length_drop, hchLen, hti, htb, hbin]
  · show 2 ^ (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).bInLog ≤ plane.length
    rw [hbin]
    exact hplane
  · show 2 ^ (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).bInLog ≤ width
    rw [hbin]
    decide
  · intro rho hr x hx
    simp only [claimPoint, rhoC, fixedC, List.map_append, List.map_map, List.mem_append, List.mem_map,
      Function.comp] at hx
    rcases hx with ⟨k, -, rfl⟩ | ⟨v, hv, rfl⟩
    · show (rho.getD k Fp2.zero).Canon
      rw [List.getD_eq_getElem?_getD]
      cases h : rho[k]? with
      | none => exact Fp2.canon_zero
      | some y => exact hr y (List.mem_of_getElem? h)
    · rw [hrE] at hv
      exact hchCan v (List.mem_of_mem_drop hv)

/-- **The IN-C selected-slot conjuncts** of `HonestCursorJG2.hInDet` at every cursor reached from a start on the IN-C
schedule, for a canonical source and a canonical head of `15` draws. -/
theorem inc_sel_J (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (smp : NativeWiring.NativeSample) (hPC : PairsCanon smp.prepared) (ch : List Fp2) (hchLen : ch.length = 15)
    (hchCan : ∀ a ∈ ch, a.Canon) (cur0 : SlotCursor) (h2 : cur0.pairs.agrees smp.prepared)
    (h3 : cur0.pairs.next = expectedPairs .inC) (h4 : cur0.pairs.next = cur0.census.length) (i : ℕ)
    (cur : SlotCursor)
    (hcur : proveSlotCursor P.H ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel ((cfgAlgs P).inSlot smp ch) smp.prepared .inC
      Fp2.zero Fp2.zero Fp2.zero i 0 cur0 = some cur) :
    ∀ (lane : Lane), jIncSel i = some lane →
      (∃ tk, cur.pairs.take .inC lane = some tk) ∧
      (∀ r, let ab := smp.prepared.pairs.getD cur.pairs.next (Fp.zero, Fp.zero)
       jStSlotProve P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
           (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
         (OwnedSlot.ownSlotData _ ((cfgAlgs P).inSlot smp ch i) lane
           (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 })
         (some lane) i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr = .ok r →
       (∃ sel, OwnedSlot.checkSelected (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
           (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i))
         (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) { c0 := ab.1, c1 := ab.2 }
         lane i (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) r = .ok sel) ∧
       (∃ cen', pushAll cur.census .inC r.2.2.2.1 = some cen')) := by
  intro lane hsel
  have hi : i = 1 ∧ lane = .output := by
    by_cases h1 : i = 1
    · subst h1
      exact ⟨rfl, (Option.some.inj hsel).symm⟩
    · rw [show jIncSel i = none by simp [jIncSel, h1]] at hsel
      cases hsel
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨-, hcn, hn⟩ := cursor_pairs P.H _ _ _ _ smp.prepared _ _ _ _ 1 0 cur0 cur hcur h2 h4
  have hsite : Stage.inC.site .output = some cur.pairs.next ∧ cur.pairs.next < sites := by
    rw [hn, h3]
    exact ⟨rfl, by decide⟩
  refine ⟨?_, ?_⟩
  · refine take_at_cursor P.H _ _ _ _ smp.prepared _ _ _ _ 1 cur0 cur hcur h2 h4 .output ?_ ?_
    · rw [← hn]; exact hsite.1
    · rw [← hn]; exact hsite.2
  · intro r ab hr
    obtain ⟨sel, hck, hemit, hok⟩ := checkSelected_of_prove P.H _ ((cfgAlgs P).inSlot smp ch 1) .output
      (OwnedSlot.sourcePlane smp.prepared cur.pairs.next) _ (pair_getD_canon smp.prepared hPC cur.pairs.next) 1
      (histOf Fp2.zero Fp2.zero Fp2.zero cur.recs) cur.acc cur.tr r hr
      (fun df hdf => inc_selShape P hEmb ch hchLen hchCan _ cur.tr P.H _
        (by rw [sourcePlane_length smp.prepared _ hsite.2]; decide) df hdf)
      (fun df c full => slotData_terms_len _ _ _ _ _ _ 1 _ _ df c full)
    refine ⟨⟨sel, hck⟩, ?_⟩
    rw [hemit]
    refine pushAll_single cur.census _ .output sel.record cur.pairs.next hsite.1 ?_
    rw [← hcn]
    exact hok _

/-! ## Non-vacuity -/

/-- Non-vacuity: IN-C selects slot `1` on the output lane and not slot `0` (fixture); failure control: slot `1` is not
on the input lane. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 0
  honestAccepts n := jIncSel 1 = some .output ∧ jIncSel n = none ∧ jIncSel 1 ≠ some .input

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : ℕ), rfl, rfl, rfl, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.IncSelCJ
