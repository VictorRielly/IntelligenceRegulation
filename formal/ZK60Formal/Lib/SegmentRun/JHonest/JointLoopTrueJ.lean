/-
Item 5 of the J8 lane record, joint part (FINDING 11 ruling (a)), loop piece: **record truth is preserved along any
stage's slot loop, and the restated joint field of the tower claim facts holds** wherever the input census is true.

FINDING 11: the v1 field `SealedFactsS.TowerClaimsJ.jointClaims` (the same body as
`HonestTowerFacts.TowerFactsJ.jointClaims`) quantifies over every census meeting `CensusInv`, which checks geometry
and encodings only, so it is unsatisfiable wherever the honest OUT-C loop succeeds; every statement taking it
(`SealedFactsS.jDeployed_complete_S2`, `CursorPinsJ.jDeployed_complete_G4` and the v1 chain through `TowerFactsJ`) has
an unsatisfiable premise. Ruling (a): the restated field `JointClaimsJ.jointClaims` below takes the hypothesis
`CensusTrueJ s census` (every census record is true of the filled joint source), which the run invariant's twin
carries.

* `slot_es_canon`: an accepted slot's extension challenges are canonical (the slot's own check);
* `push_site_ok`: a one-record push at a scheduled site passes the census checks there and appends the record;
* **`push_true2`**: `JointRecTrueJ.push_true` with its canonicity premises discharged: an accepted owned slot on the
  prepared source (cursor agreeing, filled words canonical) keeps the cursor agreeing, appends one record at the
  cursor's site, and that record is true of the filled source;
* `selCount`; **`loop_trueJ`**: along any stage's `proveLoop` (stage-generic, leaf-independent), the cursor keeps
  agreeing with the source, every census record stays true, and the census grows by the number of selected slots;
* `CensusTrueJ`, `JointClaimsJ` (the restated joint field); **`jointClaims_of`**: `JointClaimsJ` holds at every sample
  whose joint coins are well formed (`CommitTotal.JointCoinsOk`, a sampler fact).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the OUT-C selector selects exactly one of its eight slots; failure
control: the IN-C selector selects none of OUT-C's first slot.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.JointSiteTrueJ
import ZK60Formal.Lib.SegmentRun.JHonest.CommitTotal
import ZK60Formal.Lib.SegmentRun.JHonest.RunReadyInv

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.ProtocolClassify (shdP_U shdP_hU)
open ZK60.HonestClassify (SlotData slotProve)
open ZK60.HonestShield (slotProve_ok_struct)
open ZK60.B6b.TowerExec (canon canon_iff)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.JointRecTrueJ (RecTrueJ fillX push_true checkSelected_record recordOf_one)
open ZK60.Lib.SegmentRun.JHonest.JointSiteTrueJ (jointCommit_data census_towerTrue census_sitesWF)
open ZK60.Lib.SegmentRun.JHonest.HonestTowerInputK
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.RunReadyInv (expectedPairs proveLoop_censusInv)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk filled_canon fp_fromBase_canon)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)

/-! ## 1. Slot and push facts -/

/-- An accepted slot's extension challenges are canonical. -/
theorem slot_es_canon (H : HIn → Dig) (P : BlockParams) (D : SlotData P) (sel : Option Lane) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (r : OwnedSlot.SlotRun) (h : jStSlotProve H P D sel s hist acc t = .ok r) :
    ∀ e ∈ r.2.1.es, e.Canon := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp r' acc' t' hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          obtain ⟨-, -, -, -, -, hesOk, -⟩ := slotProve_ok_struct H P D s hist acc t sp r' acc' t' hslot
          exact fun e he => (hesOk e he).1

/-- A one-record push at a scheduled site passes the census checks there and appends the record. -/
theorem push_site_ok (c c' : Census) (st : Stage) (lane : Lane) (tc : TermClaim) (site : ℕ)
    (hs : st.site lane = some site) (h : pushAll c st [(lane, tc)] = some c') :
    SiteClaimOk c.length site tc ∧ c' = c ++ [(site, tc)] := by
  by_cases hok : SiteClaimOk c.length site tc
  · simp only [pushAll, List.foldlM_cons, List.foldlM_nil, censusPush, hs, ite_eq_left hok] at h
    exact ⟨hok, (Option.some.inj h).symm⟩
  · simp only [pushAll, List.foldlM_cons, List.foldlM_nil, censusPush, hs, ite_eq_right hok] at h
    cases h

open private orRefuse_ok from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

/-- **An accepted owned slot's push is true of the filled source**, with no premise beyond the cursor's agreement and
the filled words' canonicity. -/
theorem push_true2 (H : HIn → Dig) (P : BlockParams) (D : Fp2 → SlotData P) (prep : PreparedPairSource)
    (fill : Fin pairFillerCount → Fp) (hFC : ∀ w ∈ prep.filled fill, w.v < P64) (stage : Stage) (lane : Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (tr : Tr) (pairs : LivePairs) (census : Census) (out : OwnedSlot.OwnedRun)
    (ha : pairs.agrees prep)
    (h : OwnedSlot.proveFromPrepared H P D prep stage lane s hist acc tr pairs census = .ok out) :
    out.pairs.agrees prep ∧ out.census = census ++ [(pairs.next, out.selected.record)] ∧
      RecTrueJ shdP_U (fillX prep fill) (pairs.next, out.selected.record) := by
  have h' := h
  unfold OwnedSlot.proveFromPrepared OwnedSlot.proveOwnedSlot at h
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨⟨pair, next⟩, ht, slot, hslot, sel, hsel, c, hc, ho⟩ := h
  cases ho
  have ht' := orRefuse_ok ht
  obtain ⟨hsite, -, hq, -, -⟩ := LivePairs.take_from_source prep pairs next stage lane pair ha ht'
  obtain ⟨h0, h1⟩ := LivePairs.take_from_filled_source prep fill pairs next stage lane pair ha ht'
  have hwC : ∀ w : Fp, w.v < P64 → w.Canon := fun w hw => ((canon_iff _).mp (fp_fromBase_canon w hw)).1
  have hpair : ∀ x q, pairs.take stage lane = some (x, q) → x.Canon := by
    intro x q hx
    rw [ht'] at hx
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hx)
    exact ⟨hwC _ (hFC _ (List.mem_of_getElem? h0)), hwC _ (hFC _ (List.mem_of_getElem? h1))⟩
  obtain ⟨-, hrec, hem⟩ := checkSelected_record P _ pair lane s hist slot sel hsel
  have hpush := orRefuse_ok hc
  rw [hem] at hpush
  obtain ⟨hok, -⟩ := push_site_ok census _ stage lane sel.record pairs.next hsite hpush
  obtain ⟨-, -, -, -, -, -, hpt, -, -⟩ := recordOf_one _ _ _ _ _ _ hrec
  have hptC : ∀ x ∈ claimPoint sel.table slot.2.1.rho, x.Canon := by
    intro x hx
    have hw : Blk.w2 x ∈ sel.record.point := by
      rw [hpt]
      exact List.mem_map_of_mem hx
    exact hok.1.2.2.2.2.2.2.2.2.2 _ hw
  obtain ⟨hcen, hT⟩ := push_true shdP_U shdP_hU H P D prep fill stage lane s hist acc tr pairs census
    ⟨slot, sel, next, c⟩ ha (ZK60.J.site_lt hsite) h' (slot_es_canon H P _ _ s hist acc tr slot hslot) hptC
    hpair
  exact ⟨hq, hcen, hT⟩

/-! ## 2. The slot loop -/

/-- The number of selected slots among `n` slots from `s`. -/
def selCount (sel : ℕ → Option Lane) (s n : ℕ) : ℕ := ((List.range' s n).filter fun j => (sel j).isSome).length

theorem selCount_succ (sel : ℕ → Option Lane) (s n : ℕ) :
    selCount sel s (n + 1) = (if (sel s).isSome then 1 else 0) + selCount sel (s + 1) n := by
  unfold selCount
  rw [List.range'_succ, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prep : PreparedPairSource) (stage : Stage) (b g a : Fp2)
  (fill : Fin pairFillerCount → Fp) (hFC : ∀ w ∈ prep.filled fill, w.v < P64)

include hFC in
theorem advance_true (s : ℕ) (before next : SlotCursor) (sp : SlotProof) (ha : before.pairs.agrees prep)
    (hT : ∀ x ∈ before.census, RecTrueJ shdP_U (fillX prep fill) x)
    (h : OwnedSchedule.advance H P elog sel D prep stage b g a s before = .ok (sp, next)) :
    next.pairs.agrees prep ∧ (∀ x ∈ next.census, RecTrueJ shdP_U (fillX prep fill) x) ∧
      next.census.length = before.census.length + (if (sel s).isSome then 1 else 0) := by
  unfold OwnedSchedule.advance at h
  dsimp only at h
  cases hs : sel s with
  | none =>
    rw [hs] at h
    obtain ⟨r, _, heq⟩ := RunInvariants.exMap_ok _ _ _ h
    have hn : (⟨before.recs ++ [r.2.1], r.2.2.1, before.emitted ++ r.2.2.2.1, r.2.2.2.2,
        before.pairs, before.census⟩ : SlotCursor) = next := congrArg Prod.snd heq
    rw [← hn]
    exact ⟨ha, hT, by simp⟩
  | some lane =>
    rw [hs] at h
    obtain ⟨r, hr, heq⟩ := RunInvariants.exMap_ok _ _ _ h
    have hn : (⟨before.recs ++ [r.slot.2.1], r.slot.2.2.1, before.emitted ++ r.slot.2.2.2.1, r.slot.2.2.2.2,
        r.pairs, r.census⟩ : SlotCursor) = next := congrArg Prod.snd heq
    rw [← hn]
    obtain ⟨hq, hcen, hTr⟩ := push_true2 H (atLog P (elog s)) (D s) prep fill hFC stage lane s _ before.acc
      before.tr before.pairs before.census r ha hr
    refine ⟨hq, ?_, by rw [hcen]; simp⟩
    rw [hcen]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hT x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact hTr

include hFC in
/-- **Record truth along a slot loop** (any stage): the cursor keeps agreeing with the source, every census record
stays true of the filled source, and the census grows by the number of selected slots. -/
theorem loop_trueJ : ∀ (n s : ℕ) (before : SlotCursor) (slots : List SlotProof) (last : SlotCursor),
    OwnedSchedule.proveLoop H P elog sel D prep stage b g a n s before = .ok (slots, last) →
    before.pairs.agrees prep → (∀ x ∈ before.census, RecTrueJ shdP_U (fillX prep fill) x) →
    last.pairs.agrees prep ∧ (∀ x ∈ last.census, RecTrueJ shdP_U (fillX prep fill) x) ∧
      last.census.length = before.census.length + selCount sel s n
  | 0, s, before, slots, last, h, ha, hT => by
    simp only [OwnedSchedule.proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨ha, hT, by simp [selCount]⟩
  | n + 1, s, before, slots, last, h, ha, hT => by
    simp only [OwnedSchedule.proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, mid⟩, hf, ⟨tail, fin⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    rw [← heq.2]
    obtain ⟨ha1, hT1, hl1⟩ := advance_true H P elog sel D prep stage b g a fill hFC s before mid sp ha hT hf
    obtain ⟨ha2, hT2, hl2⟩ := loop_trueJ n (s + 1) mid tail fin hr ha1 hT1
    refine ⟨ha2, hT2, ?_⟩
    rw [hl2, hl1, selCount_succ]
    ring

end Loop

/-! ## 3. The restated joint field -/

/-- **Census truth** (FINDING 11 ruling (a)): every census record is true of the sample's filled joint source. -/
def CensusTrueJ (s : NativeWiring.NativeSample) (census : Census) : Prop :=
  ∀ x ∈ census, RecTrueJ shdP_U (fillX s.prepared s.unusedJoint) x

/-- **The restated joint field of the tower claim facts** (FINDING 11 ruling (a)): `TowerClaimsJ.jointClaims` with the
extra hypothesis `CensusTrueJ s census`. The v1 field (without it) is unsatisfiable; see the module docstring. -/
structure JointClaimsJ (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample) : Prop where
  jointClaims : ∀ (trIn : Tr) (pairs : LivePairs) (census : Census),
    trIn.key = t0.key → pairs.agrees s.prepared → pairs.next = expectedPairs .outC →
    pairs.next = census.length → CensusInv census → CensusTrueJ s census →
    let vo := outInstanceV P
    let head := jOutcSlotHead P.H vo ((cfgAlgs P).outRoots s) trIn
    let bga := OutcV.bga head.draws
    let cur0 := OwnedSchedule.slotStart head pairs census
    ∀ slots cur1,
      OwnedSchedule.proveLoop P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
        s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 = .ok (slots, cur1) →
      ∀ (src : ProverTower.Committed),
        TowerBackend.jointCommit P.H P.towerTags P.jointKey 21 s.joint (s.prepared.filled s.unusedJoint) =
          some src →
      let sites := List.map WideExec.projectSite cur1.census
      SitesWellFormed (jointCfgJ P) sites ∧
        TowerClaimsTrue (jointCfgJ P).geo.src src.source.data 0 (sites.map fun c => (c.terms, c.value))

theorem selCount_outC : selCount jOutcSel 0 8 = 1 := by decide

/-- **The restated joint field holds** at every sample whose joint coins are well formed (a sampler fact): the OUT-C
loop pushes exactly one record, true of the filled source, so the final census is full, invariant and true. -/
theorem jointClaims_of (P : NativeWiring.ShieldInstance) (t0 : Tr) (s : NativeWiring.NativeSample)
    (hJC : JointCoinsOk s) : JointClaimsJ P t0 s := by
  refine ⟨fun trIn pairs census _ ha hnext hlen hinv hT => ?_⟩
  intro vo head bga cur0 slots cur1 hloop src hsrc sts
  have hFC := filled_canon s hJC
  obtain ⟨-, hT1, hl1⟩ := loop_trueJ P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
    s.prepared .outC bga.1 bga.2.1 bga.2.2 s.unusedJoint hFC 8 0 cur0 slots cur1 hloop ha hT
  have hinv1 := proveLoop_censusInv P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgs P).outSlot s)
    s.prepared .outC bga.1 bga.2.1 bga.2.2 8 0 cur0 slots cur1 hinv hloop
  have hlen1 : cur1.census.length = ZK60.J.sites := by
    rw [hl1, selCount_outC]
    show census.length + 1 = ZK60.J.sites
    rw [← hlen, hnext]
    rfl
  refine ⟨census_sitesWF P cur1.census hlen1 hinv1, ?_⟩
  rw [jointCommit_data P.H P.towerTags P.jointKey 21 s.joint _ src hsrc]
  exact census_towerTrue cur1.census hlen1 hinv1 s.prepared s.unusedJoint hT1

/-! ## Non-vacuity -/

/-- Witness: the OUT-C selector selects exactly one of its eight slots; failure control: the IN-C selector does not
select slot `0`. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 8
  honestAccepts n := selCount jOutcSel 0 n = 1 ∧ selCount jIncSel 0 1 ≠ 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(8 : ℕ), rfl, selCount_outC, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.JointLoopTrueJ
