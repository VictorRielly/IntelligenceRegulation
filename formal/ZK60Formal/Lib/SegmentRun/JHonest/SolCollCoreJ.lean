/-
The collision-site transfer from completed honest slots to prefixes.
A prefix reads only through the named sumcheck round. Its context is
computed from the records already held at the input cursor.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SiteSumJ
import ZK60Formal.Lib.SegmentRun.JHonest.SelCheckJ
import ZK60Formal.Lib.SegmentRun.JHonest.CollLoopJ
import ZK60Formal.Lib.SegmentRun.JHonest.InCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.OutCollRJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteAtJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteInCurJ
import ZK60Formal.Lib.SegmentRun.JHonest.SiteOutCurJ

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace ZK60.Lib.SegmentRun.JHonest.SolCollCoreJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (scChalTrAt proveSlotCursor)
open ZK60.Lib.SegmentRun.JHonest.SiteSumJ (scSiteAt)
open private advance_noPair advance_withPair from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- The data needed before reading a selected slot's terminal terms. -/
def prefixData (Q : BlockParams) (D : Fp2 → SlotData Q) (sel : Option Lane) (cur : SlotCursor) : SlotData Q :=
  match sel with
  | none => D Fp2.zero
  | some _ => D ⟨(cur.pairs.unread.headD (Fp.zero, Fp.zero)).1,
      (cur.pairs.unread.headD (Fp.zero, Fp.zero)).2⟩

/-- A successful take returns the pair already present at the cursor. -/
theorem take_head (pairs next : LivePairs) (stage : Stage) (lane : Lane) (pair : Fp2)
    (h : pairs.take stage lane = some (pair, next)) :
    pair = ⟨(pairs.unread.headD (Fp.zero, Fp.zero)).1, (pairs.unread.headD (Fp.zero, Fp.zero)).2⟩ := by
  unfold LivePairs.take at h
  cases ht : pairTake pairs.next stage lane with
  | none => simp [ht] at h
  | some n =>
    cases hu : pairs.unread with
    | nil => simp [ht, hu] at h
    | cons p ps =>
      obtain ⟨re, im⟩ := p
      simp only [ht, hu, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      simpa only [hu, List.headD_cons] using h.1.symm

/-- Writing the selected terminal does not change the scalar or the
sumcheck rounds that precede it. -/
theorem scSiteAt_owned (H : HIn → Dig) (Q : BlockParams) (D : Fp2 → SlotData Q)
    (lane : Lane) (plane : List Fp) (pair : Fp2) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (k : ℕ) :
    scSiteAt H Q (OwnedSlot.ownSlotData Q D lane plane pair) s hist acc t k =
      scSiteAt H Q (D pair) s hist acc t k := by
  unfold scSiteAt
  split
  · rfl
  · rfl

/-- The completed prover's proof has exactly the prefix read by scSiteAt. -/
theorem slotProve_prefix (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (sp : SlotProof) (r : SlotRec) (acc' : Acc) (t' : Tr)
    (h : slotProve H Q D s hist acc t = .ok (sp, r, acc', t')) (k : ℕ) :
    scSiteAt H Q D s hist acc t k = scChalTrAt H sp.rounds (slotT4 H Q s t sp.scalar) k := by
  obtain ⟨df, hdf, hsp, _⟩ := SelCheckJ.slotProve_out H Q D s hist acc t sp r acc' t' h
  unfold scSiteAt
  rw [hdf, hsp]

/-- Routing preserves the proof used by the sumcheck prefix. -/
theorem routed_prefix (H : HIn → Dig) (Q : BlockParams) (D : SlotData Q) (sel : Option Lane)
    (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr)
    (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H Q D sel s hist acc t = .ok out) (k : ℕ) :
    scSiteAt H Q D s hist acc t k = scChalTrAt H out.1.rounds (slotT4 H Q s t out.1.scalar) k := by
  obtain ⟨acc', t', hs⟩ := CollLoopJ.jStSlotProve_sp H Q D sel s hist acc t out h
  exact slotProve_prefix H Q D s hist acc t out.1 out.2.1 acc' t' hs k

section Step
variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
  (stage : Stage) (beta gamma alpha : Fp2)

/-- A successful owned step agrees with the prefix computed before
reading terminal checks or any later challenge refusal. -/
theorem advance_prefix (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next))
    (k : ℕ) :
    scSiteAt H (atLog P (elog s)) (prefixData (atLog P (elog s)) (D s) (sel s) before) s
      (histOf beta gamma alpha before.recs) before.acc before.tr k =
      scChalTrAt H sp.rounds (slotT4 H (atLog P (elog s)) s before.tr sp.scalar) k := by
  cases hsel : sel s with
  | none =>
    obtain ⟨out, hs, he⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hsp : sp = out.1 := congrArg Prod.fst he
    rw [prefixData, hsp]
    exact routed_prefix H _ _ none s _ _ _ out hs k
  | some lane =>
    obtain ⟨out, hs, he⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp hsel h
    obtain ⟨pair, ht, hj, _⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census out hs
    have hsp : sp = out.slot.1 := congrArg Prod.fst he
    have hp := take_head before.pairs out.pairs stage lane pair ht
    have hr := routed_prefix H _ _ (some lane) s _ _ _ out.slot hj k
    rw [scSiteAt_owned] at hr
    rw [prefixData, hsp, ← hp]
    exact hr
end Step

/-! A single collision location before and after the whole-step guard. -/
open ZK60.Lib.SegmentRun.JHonest.CollSiteJ (CollSpec)

section Pair
variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource)
  (stage : Stage) (beta gamma alpha : Fp2)

/-- The completed-slot site, factored through its cursor. -/
def completedAt (c : CollSpec) (start : SlotCursor) : Option (Tr × Fp2) := do
  let cur ← proveSlotCursor H P elog sel D prepared stage beta gamma alpha c.jb 0 start
  match OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha c.jb cur with
  | .error _ => none
  | .ok (sp, _) =>
    (scChalTrAt H sp.rounds (slotT4 H (atLog P (elog c.jb)) c.jb cur.tr sp.scalar) c.kb).map
      fun t => (t, c.val cur.recs)

/-- Compute only through the collision round and read its context from
records preceding that round. -/
def prefixAt (c : CollSpec) (start : SlotCursor) : Option (Tr × Fp2) := do
  let cur ← proveSlotCursor H P elog sel D prepared stage beta gamma alpha c.jb 0 start
  (scSiteAt H (atLog P (elog c.jb)) (prefixData (atLog P (elog c.jb)) (D c.jb) (sel c.jb) cur)
    c.jb (histOf beta gamma alpha cur.recs) cur.acc cur.tr c.kb).map fun t => (t, c.val cur.recs)

/-- Removing the post-site guard preserves every previously named
pair, with the same transcript and the same bad value. -/
theorem prefixAt_of_completedAt (c : CollSpec) (start : SlotCursor) (p : Tr × Fp2)
    (h : completedAt H P elog sel D prepared stage beta gamma alpha c start = some p) :
    prefixAt H P elog sel D prepared stage beta gamma alpha c start = some p := by
  unfold completedAt at h
  unfold prefixAt
  obtain ⟨cur, hc, hp⟩ := Option.bind_eq_some_iff.mp h
  apply Option.bind_eq_some_iff.mpr
  refine ⟨cur, hc, ?_⟩
  cases ha : OwnedSchedule.advance H P elog sel D prepared stage beta gamma alpha c.jb cur with
  | error e => rw [ha] at hp; cases hp
  | ok out =>
    obtain ⟨sp, nx⟩ := out
    rw [ha] at hp
    rw [advance_prefix H P elog sel D prepared stage beta gamma alpha c.jb cur nx sp ha c.kb]
    exact hp
end Pair


section Endpoints
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.TraceStateRJ (traceStateAtRC cfgAlgsRC inInstanceVR outInstanceVR)
open ZK60.Lib.SegmentRun.JHonest.InSitesRJ (inSlotStartR)

variable (lr : LeafRule)

/-- The IN-C collision prefix with the original cursor and context. -/
noncomputable def inPrefixAtR (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAtRC lr P s t0 .inC
    let vi := inInstanceVR lr P
    let head := InCollRJ.inHeadR lr P s st
    let bp := vi.bp (incCtx vi.pub head.draws)
    prefixAt P.H bp (incElog vi.pub vi.geo.bLogN) jIncSel ((cfgAlgsRC lr P).inSlot s head.draws)
      s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c (inSlotStartR lr P s st)

/-- The OUT-C collision prefix with the original cursor and context. -/
noncomputable def outPrefixAtR (P : NativeWiring.ShieldInstance) (t0 : Tr) :
    Option CollSpec → NativeWiring.NativeSample → Option (Tr × Fp2)
  | none, _ => none
  | some c, s => do
    let st ← traceStateAtRC lr P s t0 .outC
    let vo := outInstanceVR lr P
    let head := OutCollRJ.outHeadR lr P s st
    let bga := OutcV.bga head.draws
    prefixAt P.H vo.bp (fun _ => vo.bp.endpointLogN) jOutcSel ((cfgAlgsRC lr P).outSlot s)
      s.prepared .outC bga.1 bga.2.1 bga.2.2 c (OwnedSchedule.slotStart head st.owner.pairs st.joint.census)

/-- Each pair named by the old IN-C extractor remains named by the prefix. -/
theorem inPrefixAtR_of_old (P : NativeWiring.ShieldInstance) (t0 : Tr) (spec : Option CollSpec)
    (s : NativeWiring.NativeSample) (p : Tr × Fp2) (h : InCollRJ.inCollAtR lr P t0 spec s = some p) :
    inPrefixAtR lr P t0 spec s = some p := by
  cases spec with
  | none => cases h
  | some c =>
    unfold InCollRJ.inCollAtR at h
    unfold inPrefixAtR
    dsimp only at h ⊢
    obtain ⟨st, hst, hp⟩ := Option.bind_eq_some_iff.mp h
    apply Option.bind_eq_some_iff.mpr
    refine ⟨st, hst, ?_⟩
    exact prefixAt_of_completedAt P.H _ _ _ _ s.prepared .inC Fp2.zero Fp2.zero Fp2.zero c _ p hp

/-- Each pair named by the old OUT-C extractor remains named by the prefix. -/
theorem outPrefixAtR_of_old (P : NativeWiring.ShieldInstance) (t0 : Tr) (spec : Option CollSpec)
    (s : NativeWiring.NativeSample) (p : Tr × Fp2) (h : OutCollRJ.outCollAtR lr P t0 spec s = some p) :
    outPrefixAtR lr P t0 spec s = some p := by
  cases spec with
  | none => cases h
  | some c =>
    unfold OutCollRJ.outCollAtR at h
    unfold outPrefixAtR
    dsimp only at h ⊢
    obtain ⟨st, hst, hp⟩ := Option.bind_eq_some_iff.mp h
    apply Option.bind_eq_some_iff.mpr
    refine ⟨st, hst, ?_⟩
    exact prefixAt_of_completedAt P.H _ _ _ _ s.prepared .outC _ _ _ c _ p hp

end Endpoints




/-! Source custody follows from reachability of the named state. -/
section Custody
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JHonest.CommitTotal (JointCoinsOk)

theorem named_state_prepared (lr : LeafRule) (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (t0 : Tr) (c : JRunInterface.Cursor)
    (st : WireRun.RunState ProverTower.Committed) (hkey : t0.key.isSome = true) (hcoins : JointCoinsOk s)
    (hstate : TraceStateRJ.traceStateAtRC lr P s t0 c = some st) :
    st.owner.sourceSeal.prepared = s.prepared := by
  exact (CensusReadyRJ.stateReadyT_reachableRC lr P s t0 hkey hcoins c st
    (SiteKeyJ.reach_of_traceStateAtRC lr P s t0 c st hstate)).ready.prepared

theorem named_state_pairs (lr : LeafRule) (P : NativeWiring.ShieldInstance)
    (s : NativeWiring.NativeSample) (t0 : Tr) (c : JRunInterface.Cursor)
    (st : WireRun.RunState ProverTower.Committed) (hkey : t0.key.isSome = true) (hcoins : JointCoinsOk s)
    (hstate : TraceStateRJ.traceStateAtRC lr P s t0 c = some st) :
    st.owner.pairs.agrees s.prepared := by
  exact (CensusReadyRJ.stateReadyT_reachableRC lr P s t0 hkey hcoins c st
    (SiteKeyJ.reach_of_traceStateAtRC lr P s t0 c st hstate)).ready.pairsAgrees
end Custody

/-! The replacement families retain the original site indices and costs. -/
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (SiteExtractor extractorFires)
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28 (cursorSiteCounts)
open ZK60.Lib.SegmentRun.JHonest.CollFireJ (collSlot collSlot_some)
open ZK60.Lib.SegmentRun.JHonest.GroupCollJ (collExtractor)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.HonestClassify (kPer)
open ZK60.Circuit (gP)

/-- Pair extension preserves firing and the exact bad value. -/
theorem collFires_mono (P : NativeWiring.ShieldInstance)
    (f g : NativeWiring.NativeSample → Option (Tr × Fp2)) (s : NativeWiring.NativeSample)
    (hext : ∀ p, f s = some p → g s = some p)
    (hf : extractorFires P (collExtractor f) s) : extractorFires P (collExtractor g) s := by
  obtain ⟨tr, x, ht, hx, hb⟩ := hf
  cases hp : f s with
  | none => simp [collExtractor, hp] at ht
  | some tv =>
    have ht' : tv.1 = tr := by simpa [collExtractor, hp] using ht
    have hx' : tv.2 = x := Option.some.inj (by simpa [collExtractor, hp] using hx)
    have hg := hext tv hp
    exact ⟨tr, x, by simp [collExtractor, hg, ht'], by simp [collExtractor, hg, hx'], hb⟩

variable (lr : LeafRule)

/-- IN-C's nine collision sites read prefixes; other indices are unchanged. -/
noncomputable def inPrefixSiteR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) : SiteExtractor :=
  match collSlot .inC kind idx.val with
  | some (_, q) => collExtractor (inPrefixAtR lr P t0 (CollSiteJ.specIn.getD q none))
  | none => InSitesRJ.inCSiteExtractorR lr P t0 kind idx

/-- OUT-C's 130 collision sites read prefixes; other indices are unchanged. -/
noncomputable def outPrefixSiteR (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) : SiteExtractor :=
  match collSlot .outC kind idx.val with
  | some (_, q) => collExtractor (outPrefixAtR lr P t0 (CollSiteJ.specOut.getD q none))
  | none => OutSitesRJ.outCSiteExtractorR lr P t0 kind idx

theorem inPrefixSite_bound (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) :
    (inPrefixSiteR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold inPrefixSiteR
  cases hc : collSlot .inC kind idx.val with
  | none => exact InSitesRJ.inCSiteExtractorR_bound_le lr P t0 kind idx
  | some bq =>
    obtain ⟨b, q⟩ := bq
    obtain ⟨rfl, _⟩ := collSlot_some hc
    exact le_refl _

theorem outPrefixSite_bound (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) :
    (outPrefixSiteR lr P t0 kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  unfold outPrefixSiteR
  cases hc : collSlot .outC kind idx.val with
  | none => exact OutSitesRJ.outCSiteExtractorR_bound_le lr P t0 kind idx
  | some bq =>
    obtain ⟨b, q⟩ := bq
    obtain ⟨rfl, _⟩ := collSlot_some hc
    exact le_refl _

/-- Every firing in the old IN-C family fires at the same new index. -/
theorem inPrefixSite_fires (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .inC kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (InCollRJ.inSiteCR lr P t0 kind idx) s) :
    extractorFires P (inPrefixSiteR lr P t0 kind idx) s := by
  unfold InCollRJ.inSiteCR at h
  unfold inPrefixSiteR
  cases hc : collSlot .inC kind idx.val with
  | none => rw [hc] at h; exact h
  | some bq =>
    obtain ⟨b, q⟩ := bq
    rw [hc] at h
    exact collFires_mono P _ _ s (fun p hp => inPrefixAtR_of_old lr P t0 _ s p hp) h

/-- Every firing in the old OUT-C family fires at the same new index. -/
theorem outPrefixSite_fires (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (kind : Fin 7) (idx : Fin (cursorSiteCounts .outC kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (OutCollRJ.outSiteCR lr P t0 kind idx) s) :
    extractorFires P (outPrefixSiteR lr P t0 kind idx) s := by
  unfold OutCollRJ.outSiteCR at h
  unfold outPrefixSiteR
  cases hc : collSlot .outC kind idx.val with
  | none => rw [hc] at h; exact h
  | some bq =>
    obtain ⟨b, q⟩ := bq
    rw [hc] at h
    exact collFires_mono P _ _ s (fun p hp => outPrefixAtR_of_old lr P t0 _ s p hp) h


/-- Replace only the collision branches of the 28-cursor family. -/
noncomputable def prefixSiteCR (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : JRunInterface.Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) : SiteExtractor :=
  match c, idx with
  | .inC, idx => inPrefixSiteR lr P t0 kind idx
  | .block k, idx => BlkSitesRJ.blkSiteAR lr P t0 k kind idx
  | .outC, idx => outPrefixSiteR lr P t0 kind idx
  | .done, idx => absurd idx.isLt (by simp [cursorSiteCounts])

theorem prefixSiteCR_bound (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : JRunInterface.Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) :
    (prefixSiteCR lr P t0 c kind idx).boundK ≤ kPer gP (2 ^ 17) (2 ^ 20) kind := by
  cases c with
  | inC => exact inPrefixSite_bound lr P t0 kind idx
  | outC => exact outPrefixSite_bound lr P t0 kind idx
  | block k => exact BlkSitesRJ.blkSiteAR_bound_le lr P t0 k kind idx
  | done => exact absurd idx.isLt (by simp [cursorSiteCounts])

/-- The corrected family preserves every old firing at its original index. -/
theorem prefixSiteCR_fires (lr : LeafRule) (P : NativeWiring.ShieldInstance) (t0 : Tr)
    (c : JRunInterface.Cursor) (kind : Fin 7) (idx : Fin (cursorSiteCounts c kind)) (s : NativeWiring.NativeSample)
    (h : extractorFires P (SealedCoverRJ.siteCR lr P t0 c kind idx) s) :
    extractorFires P (prefixSiteCR lr P t0 c kind idx) s := by
  cases c with
  | inC => exact inPrefixSite_fires lr P t0 kind idx s h
  | outC => exact outPrefixSite_fires lr P t0 kind idx s h
  | block k => exact h
  | done => exact absurd idx.isLt (by simp [cursorSiteCounts])


/-! Models for the prefix at one round, carrying a pre-existing value. -/
open ZK60.Exec (QB)
open ZK60.Lib.SegmentRun.JHonest.FreshStepJ (Disc oC)

section Model
variable {L : ℕ}

/-- Add the already known collision value to the sumcheck prefix. -/
def prefixRoundOC (Q : BlockParams) (D : SlotData Q) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (n : ℕ) (value : Fp2) : OC (QB L) Dig (Option (Tr × Fp2)) :=
  (SiteSumJ.scSiteOC Q D s hist acc t n).bind fun o => .ret (o.map fun a => (a.1, value))

theorem prefixRoundOC_run (G : QB L → Dig) (Q : BlockParams) (D : SlotData Q) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (n : ℕ) (value : Fp2) :
    (prefixRoundOC Q D s hist acc t n value).run G =
      (scSiteAt (ZK60.Exec.liftH G) Q D s hist acc t n).map fun tr => (tr, value) := by
  unfold prefixRoundOC
  rw [OC.run_bind, SiteSumJ.scSiteOC_run]
  cases scSiteAt (ZK60.Exec.liftH G) Q D s hist acc t n <;> rfl

theorem prefixRoundOC_bounded (Q : BlockParams) (D : SlotData Q) (s : ℕ) (hist : Hist)
    (acc : Acc) (t : Tr) (n : ℕ) (value : Fp2) :
    (prefixRoundOC (L := L) Q D s hist acc t n value).Bounded (ZK60.Lib.SegmentRun.JPrivacy.QLSlot.jStPB Q s) := by
  unfold prefixRoundOC
  have h := OC.Bounded.bind (SiteSumJ.scSiteOC_bounded (L := L) Q D s hist acc t n)
    (fun o => ZK60.Lib.SegmentRun.JPrivacy.QLBase.ret_bounded (I := QB L) (O := Dig) (o.map fun a => (a.1, value)) 0)
  exact h.mono (by omega)

theorem prefixRoundOC_disc (G : QB L → Dig) (key : Option Dig) (h47 : 47 ≤ L)
    (Q : BlockParams) (D : SlotData Q) (s : ℕ) (hist : Hist) (acc : Acc) (t : Tr) (n : ℕ) (value : Fp2) :
    Disc key G t.counter.toNat 0 (oC fun a : Tr × Fp2 => a.1.counter.toNat)
      (prefixRoundOC Q D s hist acc t n value) := by
  exact SiteInCurJ.disc_omap (fun a : Tr × Unit => (a.1, value)) (fun _ => rfl)
    (SiteSumJ.disc_scSiteOC G key h47 Q D s hist acc t n)
end Model

/-! A prefix exists even when an extension challenge later refuses. -/
private def exampleDigest (b : UInt8) : Dig := ⟨b :: List.replicate 31 0, by simp⟩

private def futureRefusalHash (q : HIn) : Dig :=
  if q.msg.length = 47 ∧ q.msg.drop 39 = le64 2 then exampleDigest 0 else exampleDigest 2

private def exampleParams : BlockParams :=
  { StageSlot.fixtureParams with geom := { StageSlot.fixtureParams.geom with slots := [(1, 1, 1)] } }

private def exampleRounds : (n : ℕ) → WProver n
  | 0 => PUnit.unit
  | n + 1 => ([Fp2.zero, Fp2.zero], fun _ => exampleRounds n)

private def exampleData : SlotData exampleParams where
  scalar _ _ _ _ _ := Fp2.zero
  strat s _ _ _ _ := exampleRounds (slotN exampleParams s)
  terms _ _ _ _ _ _ := [Fp2.zero]

private def exampleHistory := histOf Fp2.zero Fp2.zero Fp2.zero []
private def exampleStart := Tr.new futureRefusalHash []

private def prefixProbe (valid : Bool) : Option Tr :=
  scSiteAt futureRefusalHash exampleParams exampleData 0 exampleHistory {} exampleStart (if valid then 0 else 2)

private def laterRefuses : Bool :=
  match slotProve futureRefusalHash exampleParams exampleData 0 exampleHistory {} exampleStart with
  | .error _ => true
  | .ok _ => false

set_option maxRecDepth 8192 in
theorem prefixBeforeLaterRefusal_fixture :
    (prefixProbe true).isSome = true ∧ (prefixProbe false).isSome = false ∧ laterRefuses = true := by
  decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b := (prefixProbe b).isSome = true

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, prefixBeforeLaterRefusal_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.SolCollCoreJ
