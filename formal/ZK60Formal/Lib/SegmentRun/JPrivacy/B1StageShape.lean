/-
Route (b1), D110: structural shadow invariants and `.res` shape-independence theorems for all
Profile J v2 stage primitives (`slotProveFixedProg`, `ownedSlotsFixedProg`, `zkBMaskFixedProg`,
`openingAuditFixedProg`, `openMAHFixedProg`).

Proves that at any fixed answer vector `v : ℕ → Dig`:
* All slot, claim, census, cursor, and stage-opening acceptance predicates depend only on public
  geometry, canonicality invariants (satisfied by every honest sample), and `v`;
* `outcDefine` at two different verdicts produces shape-equivalent `SlotDef`s (`SlotDefShapeEq`);
* `slotProveFixedProg`, `ownedSlotStepProg`, `ownedSlotsFixedProg`, `zkBMaskFixedProg`,
  `openingAuditFixedProg`, and `openMAHFixedProg` produce shape-equivalent results and identical
  opened positions across any two shape-equivalent instances.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1PackRes
import ZK60Formal.Lib.SegmentRun.JHonest.SlotCanonLaw

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 1024

namespace ZK60.Lib.SegmentRun.JPrivacy.B1StageShape

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestShield hiding scProveFixedProg_ptLen
  trChallengeFp2VecKeyed_res trChallengeFp2Keyed_res trSqueezeVecKeyed_res trAbsorbVecsFixed_res
open ZK60.Circuit (GF gP)
open ZK60.Exec.Link (idxOf idxVals idxVals_length)
open ZK60.Exec.StageCheck (gTab liveTab supp)
open ZK60.HonestOpen (Table MTable pGroups combVec combVec_length mCol mCol_length mCol_canon ofOCol
  polyWords polyWords_length)
open ZK60.HonestClassify (SlotData WProver polySlotData slotN slotD)
open ZK60.B6b.TowerExec (canon)
open ZK60.ProtocolClassify (stgPrivVals)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.ProverTower (Committed)
open ZK60.Lib.SegmentRun.JHonest.OwnedSlot (selectedPrivate terminalFor ownSlotData checkSelected sourcePlane)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon ownSlotData_canon)
open ZK60.Lib.SegmentRun.JPrivacy.QLSlot (jStRouteX jStTail)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.B1PackRes hiding nonVacuitySpec nonVacuity

open private appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
open private oneSite dataPart from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources
open private orRefuse from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSlot

/-! ## 1. Structural Shadow Relations and Pure Shape Preservation -/

section ShadowRels

/-- Two `BlockParams` agree on all schedule/geometry/kind/row-log fields used by slot proving. -/
structure BlockParamsShapeEq (P₁ P₂ : BlockParams) : Prop where
  slots : P₁.geom.slots = P₂.geom.slots
  terms : P₁.geom.terms = P₂.geom.terms
  draws : P₁.draws = P₂.draws
  kind : P₁.kind = P₂.kind
  logCols : P₁.logCols = P₂.logCols
  endpointLogN : P₁.endpointLogN = P₂.endpointLogN

theorem blockParamsShapeEq_refl (P : BlockParams) : BlockParamsShapeEq P P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem blockParamsShapeEq_atLog {P₁ P₂ : BlockParams} (h : BlockParamsShapeEq P₁ P₂) (e : ℕ) :
    BlockParamsShapeEq (atLog P₁ e) (atLog P₂ e) :=
  ⟨h.slots, h.terms, h.draws, h.kind, h.logCols, rfl⟩

theorem blockParamsShapeEq_rowLog {P₁ P₂ : BlockParams} (h : BlockParamsShapeEq P₁ P₂) (cm : Cm) :
    rowLog P₁ cm = rowLog P₂ cm := by
  cases cm <;> simp [rowLog, h.logCols, h.endpointLogN]

/-- Two `ZClaim`s agree on `parts` and both carry canonical values. -/
def ZClaimShapeEq (c₁ c₂ : Exec.Block.ZClaim) : Prop :=
  c₁.parts = c₂.parts ∧ canon c₁.value = true ∧ canon c₂.value = true

/-- Two `Claims4` bundles are pairwise `ZClaimShapeEq` across all 4 commitment lanes. -/
structure Claims4ShapeEq (cl₁ cl₂ : Claims4) : Prop where
  a : List.Forall₂ ZClaimShapeEq cl₁.a cl₂.a
  h : List.Forall₂ ZClaimShapeEq cl₁.h cl₂.h
  inp : List.Forall₂ ZClaimShapeEq cl₁.inp cl₂.inp
  out : List.Forall₂ ZClaimShapeEq cl₁.out cl₂.out

/-- Two slot accumulators have matching list lengths and shape-equivalent claims. -/
structure AccShapeEq (a₁ a₂ : Acc) : Prop where
  cs : a₁.cs.length = a₂.cs.length
  scalars : a₁.scalars.length = a₂.scalars.length
  fs : a₁.fs.length = a₂.fs.length
  hostFs : a₁.hostFs.length = a₂.hostFs.length
  claims : Claims4ShapeEq a₁.claims a₂.claims

/-- Two census `TermClaim`s agree on everything except `.value`, with both values canonical. -/
def TermClaimShapeEq (t₁ t₂ : TermClaim) : Prop :=
  t₁.offset = t₂.offset ∧ t₁.logSize = t₂.logSize ∧ t₁.coef = t₂.coef ∧
    t₁.point = t₂.point ∧ t₁.mask = t₂.mask ∧ canonical t₁.value ∧ canonical t₂.value

/-- Two censuses are pairwise `TermClaimShapeEq` at identical site ordinals. -/
def CensusShapeEq (c₁ c₂ : Census) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ TermClaimShapeEq x.2 y.2) c₁ c₂

/-- Two `LivePairs` cursors are at the same `next` ordinal with equal unread count. -/
def LivePairsShapeEq (p₁ p₂ : LivePairs) : Prop :=
  p₁.next = p₂.next ∧ p₁.unread.length = p₂.unread.length

/-- Two `SlotCursor`s have identical history draws, shape-equivalent accumulators/pairs/census,
and matching transcript counter & key. -/
structure CursorShapeEq (cur₁ cur₂ : SlotCursor) : Prop where
  draws : cur₁.recs.map SlotRec.draws = cur₂.recs.map SlotRec.draws
  acc : AccShapeEq cur₁.acc cur₂.acc
  ctr : cur₁.tr.counter = cur₂.tr.counter
  key : cur₁.tr.key = cur₂.tr.key
  pairs : LivePairsShapeEq cur₁.pairs cur₂.pairs
  census : CensusShapeEq cur₁.census cur₂.census

/-- Two `Tab` descriptors agree except possibly on `.pub` table values (which must have equal length). -/
def TabShapeEq : Tab → Tab → Prop
  | .eq p₁ s₁, .eq p₂ s₂ => p₁ = p₂ ∧ s₁ = s₂
  | .pub v₁, .pub v₂ => v₁.length = v₂.length
  | .priv p₁, .priv p₂ => p₁ = p₂
  | _, _ => False

theorem tabShapeEq_refl : ∀ t : Tab, TabShapeEq t t
  | .eq _ _ => ⟨rfl, rfl⟩
  | .pub _ => rfl
  | .priv _ => rfl

/-- Two `SlotDef`s have identical hosted slot indices and pairwise `TabShapeEq` tables. -/
def SlotDefShapeEq (d₁ d₂ : SlotDef) : Prop :=
  d₁.hosted.map Prod.fst = d₂.hosted.map Prod.fst ∧ List.Forall₂ TabShapeEq d₁.tabs d₂.tabs

theorem slotDefShapeEq_refl (d : SlotDef) : SlotDefShapeEq d d :=
  ⟨rfl, List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => tabShapeEq_refl _⟩⟩

/-- Exact wire shape of a single `SlotProof` against its `(n, e, deg), terms` spec. -/
def SlotProofShape (spec : (ℕ × ℕ × ℕ) × ℕ) (p : SlotProof) : Prop :=
  p.rounds.length = spec.1.1 + spec.1.2.1 ∧
    (∀ r ∈ p.rounds, r.length = spec.1.2.2 + 1) ∧
    p.terms.length = spec.2

/-- Exact wire shape + canonicality of a `Block.MaskOpening` at opened positions `pos`. -/
def MaskOpenShape (g : Geom) (m : Block.MaskOpening) (pos : List ℕ) : Prop :=
  m.q.length = g.maskVec ∧ m.prox.length = g.maskVec ∧ m.columns.length = g.maskChecks ∧
    m.columns.map Column.j = pos ∧
    ∀ c ∈ m.columns, c.j < 2 ^ g.maskPath ∧ c.col.length = g.mRows ∧ c.path.length = g.maskPath ∧
      ∀ w ∈ c.col, w.v < P64

/-- Exact wire shape + canonicality of a `Block.OpeningZk` at opened positions `pos`. -/
def OpenZkShape (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk) (pos : List ℕ) : Prop :=
  o.groupVecs.length = groups ∧ (∀ v ∈ o.groupVecs, v.length = d.vec) ∧
    o.proxVec.length = d.vec ∧ o.columns.length = d.checks ∧
    o.columns.map Column.j = pos ∧
    ∀ c ∈ o.columns, c.j < d.encCols ∧ c.col.length = rows ∧ c.path.length = d.path ∧
      ∀ w ∈ c.col, w.v < P64

/-- Two `WireRun.RunState Committed` states agree on all shape/control fields across the run. -/
structure RunStateShapeEq (st₁ st₂ : WireRun.RunState Committed) : Prop where
  cursor : st₁.cursor = st₂.cursor
  ctr : st₁.transcript.counter = st₂.transcript.counter
  key : st₁.transcript.key = st₂.transcript.key
  rootIsSome : st₁.root.isSome = st₂.root.isSome
  rootEqSeal : st₁.root = some st₁.owner.sourceSeal.root ↔ st₂.root = some st₂.owner.sourceSeal.root
  nextPair : st₁.joint.nextPair = st₂.joint.nextPair
  census : CensusShapeEq st₁.joint.census st₂.joint.census
  pairs : LivePairsShapeEq st₁.owner.pairs st₂.owner.pairs
  msgLen : st₁.owner.sourceSeal.prepared.message.length = st₂.owner.sourceSeal.prepared.message.length
  pairLen : st₁.owner.sourceSeal.prepared.pairs.length = st₂.owner.sourceSeal.prepared.pairs.length

theorem claims4ShapeEq_empty : Claims4ShapeEq {} {} :=
  ⟨.nil, .nil, .nil, .nil⟩

theorem accShapeEq_empty : AccShapeEq {} {} :=
  ⟨rfl, rfl, rfl, rfl, claims4ShapeEq_empty⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 ht1, h2 => .cons h1 (forall₂_append ht1 h2)

theorem claims4ShapeEq_push {cl₁ cl₂ : Claims4} (hcl : Claims4ShapeEq cl₁ cl₂) (cm : Cm)
    {c₁ c₂ : Exec.Block.ZClaim} (hc : ZClaimShapeEq c₁ c₂) :
    Claims4ShapeEq (cl₁.push cm c₁) (cl₂.push cm c₂) := by
  cases cm with
  | a => exact ⟨forall₂_append hcl.a (.cons hc .nil), hcl.h, hcl.inp, hcl.out⟩
  | h => exact ⟨hcl.a, forall₂_append hcl.h (.cons hc .nil), hcl.inp, hcl.out⟩
  | inp => exact ⟨hcl.a, hcl.h, forall₂_append hcl.inp (.cons hc .nil), hcl.out⟩
  | out => exact ⟨hcl.a, hcl.h, hcl.inp, forall₂_append hcl.out (.cons hc .nil)⟩

theorem zclaimShapeEq_map_parts {l₁ l₂ : List Exec.Block.ZClaim}
    (h : List.Forall₂ ZClaimShapeEq l₁ l₂) :
    l₁.map Exec.Block.ZClaim.parts = l₂.map Exec.Block.ZClaim.parts := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => exact congrArg₂ List.cons h1.1 ih

theorem zclaimShapeEq_isEmpty {l₁ l₂ : List Exec.Block.ZClaim}
    (h : List.Forall₂ ZClaimShapeEq l₁ l₂) : l₁.isEmpty = l₂.isEmpty := by
  cases h <;> rfl

theorem canon_iff_fp2Canon (x : Fp2) : canon x = true ↔ x.Canon := by
  unfold canon Fp2.Canon Fp.Canon
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hp : P64.toNat = gP := by decide
  rw [hp]

theorem canonical_w2_of_canon (x : Fp2) (h : canon x = true) : canonical (ZK60.J.Blk.w2 x) := by
  have hx := (canon_iff_fp2Canon x).mp h
  exact ⟨hx.1, hx.2⟩

theorem idxOf_length (bound n : ℕ) (ds : List Dig) (h : n ≤ 4 * ds.length) :
    (idxOf bound n ds).length = n := by
  have hflat : ∀ l : List Dig, (l.flatMap (idxVals bound)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons d rest ih =>
      simp only [List.flatMap_cons, List.length_append, idxVals_length, ih, List.length_cons]
      omega
  unfold idxOf
  rw [List.length_take, hflat]
  omega

theorem idxOf_lt_pow (d n : ℕ) (ds : List Dig) (j : ℕ) (hj : j ∈ idxOf (2 ^ d) n ds) :
    j < 2 ^ d := by
  unfold idxOf at hj
  have hmem := List.mem_of_mem_take hj
  obtain ⟨dig, _, hvals⟩ := List.mem_flatMap.mp hmem
  unfold idxVals at hvals
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hvals
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem siteClaimOk_of_shapeEq {next s : ℕ} {t₁ t₂ : TermClaim} (h : TermClaimShapeEq t₁ t₂) :
    SiteClaimOk next s t₁ ↔ SiteClaimOk next s t₂ := by
  rcases h with ⟨ho, hl, hc, hp, hm, hv₁, hv₂⟩
  unfold SiteClaimOk SiteClaimGeometryAndEncodingOk
  rw [ho, hl, hc, hp, hm]
  simp only [hv₁, hv₂]

theorem censusPush_of_shapeEq {c₁ c₂ : Census} (hc : CensusShapeEq c₁ c₂) (st : Stage) (ln : Lane)
    {t₁ t₂ : TermClaim} (ht : TermClaimShapeEq t₁ t₂) :
    match censusPush c₁ st ln t₁, censusPush c₂ st ln t₂ with
    | none, none => True
    | some c₁', some c₂' => CensusShapeEq c₁' c₂'
    | _, _ => False := by
  unfold censusPush
  cases hs : st.site ln with
  | none => trivial
  | some s =>
    dsimp only
    have hlen : c₁.length = c₂.length := hc.length_eq
    have hiff : SiteClaimOk c₁.length s t₁ ↔ SiteClaimOk c₂.length s t₂ := by
      rw [hlen]; exact siteClaimOk_of_shapeEq ht
    by_cases h1 : SiteClaimOk c₁.length s t₁
    · have h2 : SiteClaimOk c₂.length s t₂ := hiff.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
      exact forall₂_append hc (.cons ⟨rfl, ht⟩ .nil)
    · have h2 : ¬ SiteClaimOk c₂.length s t₂ := fun h => h1 (hiff.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
      trivial

theorem pushAll_of_shapeEq (st : Stage) :
    ∀ {c₁ c₂ : Census} {rs₁ rs₂ : List (Lane × TermClaim)},
      CensusShapeEq c₁ c₂ →
      List.Forall₂ (fun x y => x.1 = y.1 ∧ TermClaimShapeEq x.2 y.2) rs₁ rs₂ →
      match pushAll c₁ st rs₁, pushAll c₂ st rs₂ with
      | none, none => True
      | some c₁', some c₂' => CensusShapeEq c₁' c₂'
      | _, _ => False
  | _, _, [], [], hc, .nil => hc
  | c₁, c₂, r₁ :: rs₁, r₂ :: rs₂, hc, .cons hr hrest => by
    simp only [pushAll, List.foldlM_cons]
    have hstep := censusPush_of_shapeEq hc st r₁.1 hr.2
    rw [hr.1] at hstep
    cases h1 : censusPush c₁ st r₂.1 r₁.2 <;> cases h2 : censusPush c₂ st r₂.1 r₂.2
    · simp only [hr.1, h1, Bind.bind, Option.bind_none]
    · rw [h1, h2] at hstep; exact False.elim hstep
    · rw [h1, h2] at hstep; exact False.elim hstep
    · rw [h1, h2] at hstep
      simp only [hr.1, h1, Bind.bind, Option.bind_some]
      exact pushAll_of_shapeEq st hstep hrest

theorem finishCensusProjection_of_shapeEq {n₁ n₂ : ℕ} {c₁ c₂ : Census}
    (hn : n₁ = n₂) (hc : CensusShapeEq c₁ c₂) :
    match finishCensusProjection ⟨n₁, c₁⟩, finishCensusProjection ⟨n₂, c₂⟩ with
    | none, none => True
    | some f₁, some f₂ => CensusShapeEq f₁ f₂
    | _, _ => False := by
  unfold finishCensusProjection censusFinish
  have hlen : c₁.length = c₂.length := hc.length_eq
  dsimp only
  rw [hn, hlen]
  by_cases h1 : n₂ = sites
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : c₂.length = sites
    · rw [ite_eq_left h2, ite_eq_left h2]; exact hc
    · rw [ite_eq_right h2, ite_eq_right h2]; trivial
  · rw [ite_eq_right h1, ite_eq_right h1]; trivial

theorem projectWide_of_shapeEq {c₁ c₂ : Census} (hc : CensusShapeEq c₁ c₂) :
    (WideExec.projectWide c₁).isSome = (WideExec.projectWide c₂).isSome := by
  have hlen : c₁.length = c₂.length := hc.length_eq
  have hidx : WideExec.censusIsIndexed c₁ = WideExec.censusIsIndexed c₂ := by
    apply Bool.eq_iff_iff.mpr
    rw [WideExec.censusIsIndexed_iff, WideExec.censusIsIndexed_iff]
    unfold CensusInv
    have hget := List.forall₂_iff_get.mp hc
    constructor
    · intro h j hj
      have hj1 : j < c₁.length := by omega
      have hpair := hget.2 j hj1 hj
      simp only [List.get_eq_getElem] at hpair
      rw [← hpair.1]
      exact (siteClaimOk_of_shapeEq hpair.2).mp (h j hj1)
    · intro h j hj
      have hj2 : j < c₂.length := by omega
      have hpair := hget.2 j hj hj2
      simp only [List.get_eq_getElem] at hpair
      rw [hpair.1]
      exact (siteClaimOk_of_shapeEq hpair.2).mpr (h j hj2)
  unfold WideExec.projectWide
  rw [hlen, hidx]
  split_ifs <;> rfl

/-! ### `outcDefine` Verdict Shape-Equivalence & Slot Checks -/

private theorem gTab_length (n base limbs v : ℕ) : (gTab n base limbs v).length = n := by
  unfold gTab; simp

private theorem sbm_bind {α β : Type} (m : SBM α) (k : α → SBM β) (s : SBS) :
    (m >>= k).run s = match m.run s with | .error e => .error e | .ok (a, s') => (k a).run s' := by
  change (Except.bind (m.run s) fun p => (k p.1).run p.2) = _
  cases m.run s <;> rfl

private theorem sbm_get_bind {α : Type} (k : SBS → SBM α) (s : SBS) :
    (get >>= k).run s = (k s).run s := rfl

private theorem sbm_lift_bind {α β : Type} (e : Except String α) (k : α → SBM β) (s : SBS) :
    (liftM e >>= k).run s = match e with | .error err => .error err | .ok a => (k a).run s := by
  change (Except.bind (e.map fun a => (a, s)) fun p => (k p.1).run p.2) = _
  cases e <;> rfl

private theorem pushT_run (t : Tab) (s : SBS) :
    (pushT t).run s = .ok (s.tabs.length, { s with tabs := s.tabs ++ [t] }) := rfl

private theorem aSliceT_run (L : Lay) (slot off log : ℕ) (coords : List Coord) (s : SBS) :
    (aSliceT L slot off log coords).run s = match L.aSite slot s.ak with
      | .error e => .error e
      | .ok r => .ok (s.tabs.length, { s with
          tabs := s.tabs ++ [.priv ⟨.a, [(off, Fp2.one)], log, coords, r, 0⟩], ak := s.ak + 1 }) := by
  unfold aSliceT
  rw [sbm_get_bind, sbm_lift_bind]
  cases L.aSite slot s.ak <;> rfl

private theorem hT_run (L : Lay) (slot p : ℕ) (s : SBS) :
    (hT L slot p).run s = match L.hSite slot s.hk with
      | .error e => .error e
      | .ok r => .ok (s.tabs.length, { s with
          tabs := s.tabs ++ [.priv ⟨.h, [((L.hOff p).1, Fp2.one), ((L.hOff p).2, fp2U)],
            L.hLog.getD p 0, rhoC 0 (L.hLog.getD p 0), r, 0⟩], hk := s.hk + 1 }) := by
  unfold hT
  rw [sbm_get_bind, sbm_lift_bind]
  cases L.hSite slot s.hk <;> rfl

private theorem finishT_run (L : Lay) (slot : ℕ) (f : List Fp2 → Fp2) (hosted : List (ℕ × Fp2)) (s : SBS) :
    ((finishT L slot f hosted).run s).map Prod.fst =
      if s.ak ≠ (L.spec slot).aSites ∨ s.hk ≠ (L.spec slot).hSites ∨ s.iok ≠ (L.spec slot).ioSites then
        .error s!"token I/O {L.sched.label}: slot {slot} uses {s.ak} A / {s.hk} H / {s.iok} IO sites, the schedule declares {(L.spec slot).aSites} / {(L.spec slot).hSites} / {(L.spec slot).ioSites}"
      else .ok ⟨s.tabs, f, hosted⟩ := by
  unfold finishT
  rw [sbm_get_bind]
  dsimp only
  split_ifs <;> rfl

private theorem sb_lzc_shape (L : Lay) (tau live g₁ g₂ sp : List Fp2) (hg : g₁.length = g₂.length)
    (f₁ f₂ : List Fp2 → Fp2) (nu : Fp2) :
    match build (do
      let _ ← eqT tau 0
      let _ ← pubT live
      let _ ← pubT g₁
      let _ ← pubT sp
      let _ ← aT L 4 ocC_LIMB
      let _ ← hT L 4 ocH_LO
      finishT L 4 f₁ [(3, nu)]),
      build (do
      let _ ← eqT tau 0
      let _ ← pubT live
      let _ ← pubT g₂
      let _ ← pubT sp
      let _ ← aT L 4 ocC_LIMB
      let _ ← hT L 4 ocH_LO
      finishT L 4 f₂ [(3, nu)]) with
    | .error _, .error _ => True
    | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂
    | _, _ => False := by
  have heval : ∀ (g : List Fp2) (f : List Fp2 → Fp2),
      build (do
        let _ ← eqT tau 0
        let _ ← pubT live
        let _ ← pubT g
        let _ ← pubT sp
        let _ ← aT L 4 ocC_LIMB
        let _ ← hT L 4 ocH_LO
        finishT L 4 f [(3, nu)]) =
      (match L.aSite 4 0 with
      | .error e => .error e
      | .ok rA =>
        match L.hSite 4 0 with
        | .error e => .error e
        | .ok rH =>
          ((finishT L 4 f [(3, nu)]).run
            { tabs := [.eq tau 0, .pub live, .pub g, .pub sp,
                .priv ⟨.a, [(L.aOff ocC_LIMB, Fp2.one)], L.aLog.getD ocC_LIMB 0, rhoC 0 (L.aLog.getD ocC_LIMB 0), rA, 0⟩,
                .priv ⟨.h, [((L.hOff ocH_LO).1, Fp2.one), ((L.hOff ocH_LO).2, fp2U)],
                  L.hLog.getD ocH_LO 0, rhoC 0 (L.hLog.getD ocH_LO 0), rH, 0⟩],
              ak := 1, hk := 1, iok := 0 }).map Prod.fst) := by
    intro g f
    unfold build eqT pubT aT aAtT
    rw [sbm_bind, pushT_run]; dsimp only
    rw [sbm_bind, pushT_run]; dsimp only
    rw [sbm_bind, pushT_run]; dsimp only
    rw [sbm_bind, pushT_run]; dsimp only
    rw [sbm_bind, aSliceT_run]; dsimp only
    cases L.aSite 4 0 with
    | error _ => rfl
    | ok rA =>
      dsimp only
      rw [sbm_bind, hT_run]; dsimp only
      cases L.hSite 4 0 with
      | error _ => rfl
      | ok rH => rfl
  rw [heval g₁ f₁, heval g₂ f₂]
  cases L.aSite 4 0 with
  | error _ => trivial
  | ok rA =>
    dsimp only
    cases L.hSite 4 0 with
    | error _ => trivial
    | ok rH =>
      dsimp only
      rw [finishT_run, finishT_run]
      dsimp only
      split_ifs
      · trivial
      · exact ⟨rfl, .cons ⟨rfl, rfl⟩ (.cons rfl (.cons hg (.cons rfl (.cons rfl (.cons rfl .nil)))))⟩

theorem outcDefine_verdict_shapeEq (O₁ O₂ : OutcPub) (G : OutcGeo)
    (hEq : O₂ = { O₁ with verdict := O₂.verdict }) (s : ℕ) (hist : Hist) (dr : List Fp2) :
    match outcDefine O₁ G s hist dr, outcDefine O₂ G s hist dr with
    | .error _, .error _ => True
    | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂
    | _, _ => False := by
  have hd : O₂.d = O₁.d := by rw [hEq]
  have hdPad : O₂.dPad = O₁.dPad := by rw [hEq]
  have htPad : O₂.tPad = O₁.tPad := by rw [hEq]
  have hlt : O₂.lt = O₁.lt := by rw [hEq]
  have hlimbs : O₂.limbs = O₁.limbs := by rw [hEq]
  have hceps : O₂.ceps = O₁.ceps := by rw [hEq]
  have hg0 : O₂.g0 = O₁.g0 := by rw [hEq]
  have hcn : O₂.cn = O₁.cn := by rw [hEq]
  have htn : O₂.tn = O₁.tn := by rw [hEq]
  have hwDelta : O₂.wDelta = O₁.wDelta := by rw [hEq]
  have hvr : O₂.verdictRow = O₁.verdictRow := by rw [hEq]
  have hllo : O₂.llo = O₁.llo := by unfold OutcPub.llo; rw [hlt]
  have hldo : O₂.ldo = O₁.ldo := by unfold OutcPub.ldo; rw [hdPad, hlt]
  have hltab : O₂.ltab = O₁.ltab := by unfold OutcPub.ltab; rw [hlt]
  have hdBits : O₂.dBits = O₁.dBits := by unfold OutcPub.dBits; rw [hdPad]
  have htBits : O₂.tBits = O₁.tBits := by unfold OutcPub.tBits; rw [htPad]
  have hlift : O₂.lift = O₁.lift := by unfold OutcPub.lift; rw [hldo, hdBits]
  have hbOutLog : O₂.bOutLog = O₁.bOutLog := by unfold OutcPub.bOutLog; rw [htPad, hdPad]
  have hsched : outcSched O₂ G.bLogN = outcSched O₁ G.bLogN := by
    unfold outcSched; rw [hdBits, hldo, hllo, hltab, hlt]
  have hlay : outcLay O₂ G.bLogN = outcLay O₁ G.bLogN := by
    unfold outcLay; rw [hlt, hllo, hldo, hltab, hsched]
  cases s with
  | zero =>
    have h0 : outcDefine O₁ G 0 hist dr = outcDefine O₂ G 0 hist dr := by
      change outcDefIO O₁ G dr = outcDefIO O₂ G dr
      unfold outcDefIO; rw [hlay, hdBits, hlift, hbOutLog, hvr, htBits]
    rw [h0]; cases outcDefine O₂ G 0 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s1 => cases s1 with
  | zero =>
    have h1 : outcDefine O₁ G 1 hist dr = outcDefine O₂ G 1 hist dr := by
      change outcDefSS O₁ G = outcDefSS O₂ G
      unfold outcDefSS; rw [hlay, hd, hldo]
    rw [h1]; cases outcDefine O₂ G 1 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s2 => cases s2 with
  | zero =>
    have h2 : outcDefine O₁ G 2 hist dr = outcDefine O₂ G 2 hist dr := by
      change outcDefTZC O₁ G dr = outcDefTZC O₂ G dr
      unfold outcDefTZC; rw [hlay, hceps]
    rw [h2]; cases outcDefine O₂ G 2 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s3 => cases s3 with
  | zero =>
    have h3 : outcDefine O₁ G 3 hist dr = outcDefine O₂ G 3 hist dr := by
      change outcDefPD O₁ G = outcDefPD O₂ G
      unfold outcDefPD; rw [hlay, hlift, hdBits, hdPad, hwDelta, hd]
    rw [h3]; cases outcDefine O₂ G 3 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s4 => cases s4 with
  | zero =>
    have hL4 : outcDefine O₁ G 4 hist dr = outcDefLZC O₁ G hist dr := rfl
    have hR4 : outcDefine O₂ G 4 hist dr = outcDefLZC O₂ G hist dr := rfl
    rw [hL4, hR4]; unfold outcDefLZC
    rw [hlay, hllo, hlimbs]
    cases hmu : nonzeroE ((dr.drop O₁.llo).take 2) with
    | error _ => simp [Bind.bind, Except.bind]
    | ok mu =>
      cases hnu : nz1 dr (O₁.llo + 2) with
      | error _ => simp [Bind.bind, Except.bind]
      | ok nu =>
        dsimp only [Bind.bind, Except.bind]
        exact sb_lzc_shape (outcLay O₁ G.bLogN) (dr.take O₁.llo)
          (liveTab (2 ^ O₁.llo) OutcPub.lamBase O₁.limbs)
          (gTab (2 ^ O₁.llo) OutcPub.lamBase O₁.limbs O₁.verdict)
          (gTab (2 ^ O₁.llo) OutcPub.lamBase O₁.limbs O₂.verdict)
          (supp 1 (2 ^ O₁.llo))
          (by rw [gTab_length, gTab_length]) _ _ nu
  | succ s5 => cases s5 with
  | zero =>
    have h5 : outcDefine O₁ G 5 hist dr = outcDefine O₂ G 5 hist dr := by
      change outcDefDZC O₁ G hist dr = outcDefDZC O₂ G hist dr
      unfold outcDefDZC; rw [hlay, hldo, hd, hg0, hcn, htn]
    rw [h5]; cases outcDefine O₂ G 5 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s6 => cases s6 with
  | zero =>
    have h6 : outcDefine O₁ G 6 hist dr = outcDefine O₂ G 6 hist dr := by
      change outcDefTAB O₁ G hist dr = outcDefTAB O₂ G hist dr
      unfold outcDefTAB; rw [hlay, hltab]
    rw [h6]; cases outcDefine O₂ G 6 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ s7 => cases s7 with
  | zero =>
    have h7 : outcDefine O₁ G 7 hist dr = outcDefine O₂ G 7 hist dr := by
      change outcDefZS O₁ G = outcDefZS O₂ G
      unfold outcDefZS; rw [hlay]
    rw [h7]; cases outcDefine O₂ G 7 hist dr <;> first | trivial | exact slotDefShapeEq_refl _
  | succ _ => trivial

theorem tabShapeEq_isPriv {t₁ t₂ : Tab} (h : TabShapeEq t₁ t₂) : t₁.isPriv = t₂.isPriv := by
  cases t₁ <;> cases t₂ <;> first | rfl | exact False.elim h

theorem tabs_filter_isPriv_len_of_shapeEq {ts₁ ts₂ : List Tab} (h : List.Forall₂ TabShapeEq ts₁ ts₂) :
    (ts₁.filter Tab.isPriv).length = (ts₂.filter Tab.isPriv).length := by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.filter_cons, tabShapeEq_isPriv h1]
    split_ifs <;> simp [ih]

private theorem any_of_tabShapeEq (P : Tab → Bool) (hP : ∀ {t₁ t₂}, TabShapeEq t₁ t₂ → P t₁ = P t₂) :
    ∀ {ts₁ ts₂ : List Tab}, List.Forall₂ TabShapeEq ts₁ ts₂ → ts₁.any P = ts₂.any P
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h1 hrest => by simp only [List.any_cons, hP h1, any_of_tabShapeEq P hP hrest]

private theorem filter_len_of_tabShapeEq (P : Tab → Bool) (hP : ∀ {t₁ t₂}, TabShapeEq t₁ t₂ → P t₁ = P t₂) :
    ∀ {ts₁ ts₂ : List Tab}, List.Forall₂ TabShapeEq ts₁ ts₂ → (ts₁.filter P).length = (ts₂.filter P).length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h1 hrest => by
    simp only [List.filter_cons, hP h1]
    split_ifs <;> simp [filter_len_of_tabShapeEq P hP hrest]

private theorem ite_ex_isOk {a b : Bool} (h : a = b) (e₁ e₂ : String) {x y : Except String Unit}
    (hxy : x.isOk = y.isOk) :
    (if a = true then Except.error e₁ else x).isOk = (if b = true then Except.error e₂ else y).isOk := by
  subst h; cases a
  · exact hxy
  · rfl

theorem slotDefChecks_of_shapeEq {P₁ P₂ : BlockParams} (hBP : BlockParamsShapeEq P₁ P₂) (s : ℕ)
    {a₁ a₂ : Acc} (ha : AccShapeEq a₁ a₂) {d₁ d₂ : SlotDef} (hd : SlotDefShapeEq d₁ d₂) :
    (slotDefChecks P₁ s a₁ d₁).isOk = (slotDefChecks P₂ s a₂ d₂).isOk := by
  have hsh : slotShape P₁ s = slotShape P₂ s := by unfold slotShape; rw [hBP.slots]
  have htm : slotTerms P₁ s = slotTerms P₂ s := by unfold slotTerms; rw [hBP.terms]
  have hkd : P₁.kind s = P₂.kind s := congrFun hBP.kind s
  have hpriv : (d₁.tabs.filter Tab.isPriv).length = (d₂.tabs.filter Tab.isPriv).length :=
    tabs_filter_isPriv_len_of_shapeEq hd.2
  have hhostE : d₁.hosted.isEmpty = d₂.hosted.isEmpty := by
    have hlen : d₁.hosted.length = d₂.hosted.length := by
      have := congrArg List.length hd.1; simpa using this
    cases h1 : d₁.hosted <;> cases h2 : d₂.hosted <;> simp_all
  unfold slotDefChecks
  dsimp only
  rw [hsh, ha.cs, hpriv, htm, hkd, hhostE]
  refine ite_ex_isOk rfl _ _ (ite_ex_isOk ?_ _ _ (ite_ex_isOk ?_ _ _ rfl))
  · exact any_of_tabShapeEq _ (fun {t₁ t₂} h => by
      cases t₁ <;> cases t₂ <;> first | rfl | exact False.elim h | (rcases h with rfl; rfl)) hd.2
  · exact any_of_tabShapeEq _ (fun {t₁ t₂} h => by
      cases t₁ <;> cases t₂ <;> first | rfl | exact False.elim h | (dsimp [TabShapeEq] at h; simp [h])) hd.2

theorem hostedSum_isOk_of_shapeEq :
    ∀ {sc₁ sc₂ : List Fp2} {s₁ s₂ : Fp2} {h₁ h₂ : List (ℕ × Fp2)},
      sc₁.length = sc₂.length → h₁.map Prod.fst = h₂.map Prod.fst →
      (hostedSum sc₁ s₁ h₁).isOk = (hostedSum sc₂ s₂ h₂).isOk
  | _, _, _, _, [], [], _, _ => rfl
  | sc₁, sc₂, s₁, s₂, (i₁, c₁) :: r₁, (i₂, c₂) :: r₂, hlen, hmap => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨rfl, hrest⟩ := hmap
    unfold hostedSum
    rw [hlen]
    split_ifs
    · exact hostedSum_isOk_of_shapeEq hlen hrest
    · rfl
  | _, _, _, _, [], _ :: _, _, hmap => by cases hmap
  | _, _, _, _, _ :: _, [], _, hmap => by cases hmap

theorem tabVal_isOk_of_shapeEq (sel₁ sel₂ : Fp2) (rho terms₁ terms₂ : List Fp2)
    {t₁ t₂ : Tab} (ht : TabShapeEq t₁ t₂) (k : ℕ) :
    match tabVal sel₁ rho terms₁ t₁ k, tabVal sel₂ rho terms₂ t₂ k with
    | .error _, .error _ => True
    | .ok (_, k₁), .ok (_, k₂) => k₁ = k₂
    | _, _ => False := by
  cases t₁ with
  | eq p₁ s₁ =>
    cases t₂ with
    | eq p₂ s₂ =>
      obtain ⟨rfl, rfl⟩ := ht
      unfold tabVal; dsimp only
      split_ifs
      · cases eqPoint p₁ ((rho.drop s₁).take p₁.length) <;> trivial
      · trivial
    | pub _ => exact False.elim ht
    | priv _ => exact False.elim ht
  | pub v₁ =>
    cases t₂ with
    | eq _ _ => exact False.elim ht
    | pub v₂ =>
      unfold tabVal evalMleExt; dsimp only
      have hl : v₁.length = v₂.length := ht
      rw [hl]
      split_ifs <;> trivial
    | priv _ => exact False.elim ht
  | priv p₁ =>
    cases t₂ with
    | eq _ _ => exact False.elim ht
    | pub _ => exact False.elim ht
    | priv p₂ => rfl

theorem tabVals_isOk_of_shapeEq (sel₁ sel₂ : Fp2) (rho terms₁ terms₂ : List Fp2) :
    ∀ {ts₁ ts₂ : List Tab} (k : ℕ), List.Forall₂ TabShapeEq ts₁ ts₂ →
      (tabVals sel₁ rho terms₁ ts₁ k).isOk = (tabVals sel₂ rho terms₂ ts₂ k).isOk
  | [], [], _, .nil => rfl
  | t₁ :: ts₁, t₂ :: ts₂, k, .cons h1 hrest => by
    unfold tabVals
    have hv := tabVal_isOk_of_shapeEq sel₁ sel₂ rho terms₁ terms₂ h1 k
    cases htv1 : tabVal sel₁ rho terms₁ t₁ k with
    | error _ =>
      cases htv2 : tabVal sel₂ rho terms₂ t₂ k with
      | error _ => rfl
      | ok _ => rw [htv1, htv2] at hv; exact False.elim hv
    | ok vk1 =>
      cases htv2 : tabVal sel₂ rho terms₂ t₂ k with
      | error _ => rw [htv1, htv2] at hv; exact False.elim hv
      | ok vk2 =>
        obtain ⟨v1, k1⟩ := vk1
        obtain ⟨v2, k2⟩ := vk2
        rw [htv1, htv2] at hv
        dsimp only at hv ⊢
        rw [hv]
        have ih := tabVals_isOk_of_shapeEq sel₁ sel₂ rho terms₁ terms₂ k2 hrest
        cases h1' : tabVals sel₁ rho terms₁ ts₁ k2 <;> cases h2' : tabVals sel₂ rho terms₂ ts₂ k2 <;>
          simp [Except.isOk, Except.toBool, h1', h2'] at ih ⊢

theorem selectedPrivate_of_shapeEq (lane : Lane) :
    ∀ {ts₁ ts₂ : List Tab} (i : ℕ), List.Forall₂ TabShapeEq ts₁ ts₂ →
      selectedPrivate lane i ts₁ = selectedPrivate lane i ts₂
  | [], [], _, .nil => rfl
  | .eq _ _ :: _, .eq _ _ :: _, i, .cons _ hrest => by
    unfold selectedPrivate; exact selectedPrivate_of_shapeEq lane i hrest
  | .pub _ :: _, .pub _ :: _, i, .cons _ hrest => by
    unfold selectedPrivate; exact selectedPrivate_of_shapeEq lane i hrest
  | .priv p₁ :: ts₁, .priv p₂ :: ts₂, i, .cons h1 hrest => by
    rcases h1 with rfl
    unfold selectedPrivate
    split_ifs
    · rfl
    · exact selectedPrivate_of_shapeEq lane (i + 1) hrest
  | .eq _ _ :: _, .pub _ :: _, _, .cons h1 _ => False.elim h1
  | .eq _ _ :: _, .priv _ :: _, _, .cons h1 _ => False.elim h1
  | .pub _ :: _, .eq _ _ :: _, _, .cons h1 _ => False.elim h1
  | .pub _ :: _, .priv _ :: _, _, .cons h1 _ => False.elim h1
  | .priv _ :: _, .eq _ _ :: _, _, .cons h1 _ => False.elim h1
  | .priv _ :: _, .pub _ :: _, _, .cons h1 _ => False.elim h1

theorem routeOk_of_shapeEq (lane : Lane) {ts₁ ts₂ : List Tab} (h : List.Forall₂ TabShapeEq ts₁ ts₂) :
    ZK60.J.Blk.routeOk lane ts₁ = ZK60.J.Blk.routeOk lane ts₂ := by
  unfold ZK60.J.Blk.routeOk
  congr 1
  · congr 1; congr 1
    exact filter_len_of_tabShapeEq _ (fun {t₁ t₂} ht => by
      cases t₁ <;> cases t₂ <;> first | rfl | exact False.elim ht | (rcases ht with rfl; rfl)) h
  · congr 1
    exact any_of_tabShapeEq _ (fun {t₁ t₂} ht => by
      cases t₁ <;> cases t₂ <;> first | rfl | exact False.elim ht | (rcases ht with rfl; rfl)) h

theorem jSlotClaims_of_shapeEq {P₁ P₂ : BlockParams} (hBP : BlockParamsShapeEq P₁ P₂)
    (sel : Option Lane) (rho es terms₁ terms₂ : List Fp2)
    (ht₁ : ∀ x ∈ terms₁, canon x = true) (ht₂ : ∀ x ∈ terms₂, canon x = true) :
    ∀ {ts₁ ts₂ : List Tab} (k : ℕ) {cl₁ cl₂ : Claims4} {rs₁ rs₂ : List (Lane × TermClaim)},
      List.Forall₂ TabShapeEq ts₁ ts₂ →
      Claims4ShapeEq cl₁ cl₂ →
      List.Forall₂ (fun x y => x.1 = y.1 ∧ TermClaimShapeEq x.2 y.2) rs₁ rs₂ →
      match ZK60.J.Blk.jSlotClaims P₁ sel rho es terms₁ ts₁ k cl₁ rs₁,
            ZK60.J.Blk.jSlotClaims P₂ sel rho es terms₂ ts₂ k cl₂ rs₂ with
      | .error _, .error _ => True
      | .ok (cl₁', rs₁'), .ok (cl₂', rs₂') =>
          Claims4ShapeEq cl₁' cl₂' ∧ List.Forall₂ (fun x y => x.1 = y.1 ∧ TermClaimShapeEq x.2 y.2) rs₁' rs₂'
      | _, _ => False
  | [], [], _, _, _, _, _, .nil, hcl, hrs => ⟨hcl, hrs⟩
  | .eq _ _ :: _, .eq _ _ :: _, k, _, _, _, _, .cons _ hrest, hcl, hrs => by
    unfold ZK60.J.Blk.jSlotClaims
    exact jSlotClaims_of_shapeEq hBP sel rho es terms₁ terms₂ ht₁ ht₂ k hrest hcl hrs
  | .pub _ :: _, .pub _ :: _, k, _, _, _, _, .cons _ hrest, hcl, hrs => by
    unfold ZK60.J.Blk.jSlotClaims
    exact jSlotClaims_of_shapeEq hBP sel rho es terms₁ terms₂ ht₁ ht₂ k hrest hcl hrs
  | .priv p₁ :: ts₁, .priv p₂ :: ts₂, k, cl₁, cl₂, rs₁, rs₂, .cons h1 hrest, hcl, hrs => by
    rcases h1 with rfl
    have hcanonGetD : ∀ (tms : List Fp2), (∀ x ∈ tms, canon x = true) → canon (tms.getD k Fp2.zero) = true := by
      intro tms ht
      rw [List.getD_eq_getElem?_getD]
      cases hg : tms[k]? with
      | none => decide
      | some v => exact ht v (List.mem_of_getElem? hg)
    have hc1 : canon (terms₁.getD k Fp2.zero) = true := hcanonGetD terms₁ ht₁
    have hc2 : canon (terms₂.getD k Fp2.zero) = true := hcanonGetD terms₂ ht₂
    have hbuild : ∀ v₁ v₂, canon v₁ = true → canon v₂ = true →
        ZClaimShapeEq (buildClaim P₁ p₁ (claimPoint p₁ rho) (oneMinusProd es) (maskCoef es p₁.extRound) v₁)
          (buildClaim P₂ p₁ (claimPoint p₁ rho) (oneMinusProd es) (maskCoef es p₁.extRound) v₂) := by
      intro v₁ v₂ hv₁ hv₂
      unfold ZClaimShapeEq buildClaim
      rw [blockParamsShapeEq_rowLog hBP p₁.cm]
      exact ⟨rfl, hv₁, hv₂⟩
    unfold ZK60.J.Blk.jSlotClaims
    cases sel with
    | none =>
      dsimp only
      exact jSlotClaims_of_shapeEq hBP none rho es terms₁ terms₂ ht₁ ht₂ (k + 1) hrest
        (claims4ShapeEq_push hcl p₁.cm (hbuild _ _ hc1 hc2)) hrs
    | some ln =>
      dsimp only
      split_ifs with hio
      · unfold ZK60.J.Blk.recordOf ZK60.J.record
        cases hs : p₁.slices with
        | nil => trivial
        | cons s0 rest0 =>
          cases rest0 with
          | cons _ _ => trivial
          | nil =>
            split_ifs with hlt
            · have htc : TermClaimShapeEq
                  ⟨s0.1, p₁.log, ZK60.J.Blk.mulW (ZK60.J.Blk.w2 s0.2) (ZK60.J.Blk.w2 (oneMinusProd es)),
                    (claimPoint p₁ rho).map ZK60.J.Blk.w2, ZK60.J.Blk.w2 (maskCoef es p₁.extRound),
                    ZK60.J.Blk.w2 (terms₁.getD k Fp2.zero)⟩
                  ⟨s0.1, p₁.log, ZK60.J.Blk.mulW (ZK60.J.Blk.w2 s0.2) (ZK60.J.Blk.w2 (oneMinusProd es)),
                    (claimPoint p₁ rho).map ZK60.J.Blk.w2, ZK60.J.Blk.w2 (maskCoef es p₁.extRound),
                    ZK60.J.Blk.w2 (terms₂.getD k Fp2.zero)⟩ :=
                ⟨rfl, rfl, rfl, rfl, rfl, canonical_w2_of_canon _ hc1, canonical_w2_of_canon _ hc2⟩
              exact jSlotClaims_of_shapeEq hBP (some ln) rho es terms₁ terms₂ ht₁ ht₂ (k + 1) hrest
                hcl (forall₂_append hrs (.cons ⟨rfl, htc⟩ .nil))
            · trivial
      · exact jSlotClaims_of_shapeEq hBP (some ln) rho es terms₁ terms₂ ht₁ ht₂ (k + 1) hrest
          (claims4ShapeEq_push hcl p₁.cm (hbuild _ _ hc1 hc2)) hrs
  | .eq _ _ :: _, .pub _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1
  | .eq _ _ :: _, .priv _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1
  | .pub _ :: _, .eq _ _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1
  | .pub _ :: _, .priv _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1
  | .priv _ :: _, .eq _ _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1
  | .priv _ :: _, .pub _ :: _, _, _, _, _, _, .cons h1 _, _, _ => False.elim h1

theorem slotClaims_of_shapeEq {P₁ P₂ : BlockParams} (hBP : BlockParamsShapeEq P₁ P₂)
    (rho es terms₁ terms₂ : List Fp2)
    (ht₁ : ∀ x ∈ terms₁, canon x = true) (ht₂ : ∀ x ∈ terms₂, canon x = true) :
    ∀ {ts₁ ts₂ : List Tab} (k : ℕ) {cl₁ cl₂ : Claims4},
      List.Forall₂ TabShapeEq ts₁ ts₂ →
      Claims4ShapeEq cl₁ cl₂ →
      Claims4ShapeEq (slotClaims P₁ rho es terms₁ ts₁ k cl₁) (slotClaims P₂ rho es terms₂ ts₂ k cl₂)
  | [], [], _, _, _, .nil, hcl => hcl
  | .eq _ _ :: _, .eq _ _ :: _, k, _, _, .cons _ hrest, hcl => by
    unfold slotClaims; exact slotClaims_of_shapeEq hBP rho es terms₁ terms₂ ht₁ ht₂ k hrest hcl
  | .pub _ :: _, .pub _ :: _, k, _, _, .cons _ hrest, hcl => by
    unfold slotClaims; exact slotClaims_of_shapeEq hBP rho es terms₁ terms₂ ht₁ ht₂ k hrest hcl
  | .priv p₁ :: ts₁, .priv p₂ :: ts₂, k, cl₁, cl₂, .cons h1 hrest, hcl => by
    rcases h1 with rfl
    have hcanonGetD : ∀ (tms : List Fp2), (∀ x ∈ tms, canon x = true) → canon (tms.getD k Fp2.zero) = true := by
      intro tms ht
      rw [List.getD_eq_getElem?_getD]
      cases hg : tms[k]? with
      | none => decide
      | some v => exact ht v (List.mem_of_getElem? hg)
    have hz : ZClaimShapeEq
        (buildClaim P₁ p₁ (claimPoint p₁ rho) (oneMinusProd es) (maskCoef es p₁.extRound) (terms₁.getD k Fp2.zero))
        (buildClaim P₂ p₁ (claimPoint p₁ rho) (oneMinusProd es) (maskCoef es p₁.extRound) (terms₂.getD k Fp2.zero)) := by
      unfold ZClaimShapeEq buildClaim
      rw [blockParamsShapeEq_rowLog hBP p₁.cm]
      exact ⟨rfl, hcanonGetD terms₁ ht₁, hcanonGetD terms₂ ht₂⟩
    exact slotClaims_of_shapeEq hBP rho es terms₁ terms₂ ht₁ ht₂ (k + 1) hrest
      (claims4ShapeEq_push hcl p₁.cm hz)
  | .eq _ _ :: _, .pub _ :: _, _, _, _, .cons h1 _, _ => False.elim h1
  | .eq _ _ :: _, .priv _ :: _, _, _, _, .cons h1 _, _ => False.elim h1
  | .pub _ :: _, .eq _ _ :: _, _, _, _, .cons h1 _, _ => False.elim h1
  | .pub _ :: _, .priv _ :: _, _, _, _, .cons h1 _, _ => False.elim h1
  | .priv _ :: _, .eq _ _ :: _, _, _, _, .cons h1 _, _ => False.elim h1
  | .priv _ :: _, .pub _ :: _, _, _, _, .cons h1 _, _ => False.elim h1

theorem slotAcc_of_shapeEq {P₁ P₂ : BlockParams} (hBP : BlockParamsShapeEq P₁ P₂)
    (s : ℕ) {a₁ a₂ : Acc} (ha : AccShapeEq a₁ a₂) {d₁ d₂ : SlotDef} (hd : SlotDefShapeEq d₁ d₂)
    (c sc₁ sc₂ g₁ g₂ : Fp2) (rhoFull terms₁ terms₂ : List Fp2)
    (ht₁ : ∀ x ∈ terms₁, canon x = true) (ht₂ : ∀ x ∈ terms₂, canon x = true) :
    AccShapeEq (slotAcc P₁ s a₁ d₁ c sc₁ g₁ rhoFull terms₁) (slotAcc P₂ s a₂ d₂ c sc₂ g₂ rhoFull terms₂) := by
  have hkd : P₁.kind s = P₂.kind s := congrFun hBP.kind s
  have hsh : slotShape P₁ s = slotShape P₂ s := by unfold slotShape; rw [hBP.slots]
  unfold slotAcc
  rw [hsh]
  refine ⟨by simp [ha.cs], by simp [ha.scalars], ?_, ?_,
    slotClaims_of_shapeEq hBP _ _ terms₁ terms₂ ht₁ ht₂ 0 hd.2 ha.claims⟩
  · rw [hkd]; cases P₂.kind s <;> simp [ha.fs]
  · rw [hkd]; cases P₂.kind s <;> simp [ha.hostFs]

theorem evalPlaneTable_isSome_of_len {pl₁ pl₂ : List Fp} (hpl : pl₁.length = pl₂.length)
    (p : Priv) (point : List Fp2) :
    (OwnedSlot.evalPlaneTable pl₁ p point).isSome = (OwnedSlot.evalPlaneTable pl₂ p point).isSome := by
  have hite : ∀ (b : Bool) (x y : Fp2),
      (if b = true then (none : Option Fp2) else some x).isSome =
      (if b = true then (none : Option Fp2) else some y).isSome := by
    intro b _ _; cases b <;> rfl
  unfold OwnedSlot.evalPlaneTable
  dsimp only
  rw [hpl]
  exact hite _ _ _

private theorem option_bind_some_isSome {α β : Type} (o : Option α) (f : α → β) :
    (Option.bind o (fun a => some (f a))).isSome = o.isSome := by
  cases o <;> rfl

private theorem terminalFor_isSome_eq (pl : List Fp) (p : Priv) (rho es : List Fp2) :
    (terminalFor pl p rho es).isSome =
      match es[p.extRound]? with
      | none => false
      | some _ => (OwnedSlot.evalPlaneTable pl p (claimPoint p rho)).isSome := by
  unfold terminalFor
  cases he : es[p.extRound]? with
  | none => simp only [Bind.bind, Option.bind_none, Option.isSome_none]
  | some e =>
    simp only [Bind.bind, Option.bind_some]
    exact option_bind_some_isSome (OwnedSlot.evalPlaneTable pl p (claimPoint p rho)) _

theorem terminalFor_isSome_of_len {pl₁ pl₂ : List Fp} (hpl : pl₁.length = pl₂.length)
    (p : Priv) (rho es : List Fp2) :
    (terminalFor pl₁ p rho es).isSome = (terminalFor pl₂ p rho es).isSome := by
  rw [terminalFor_isSome_eq, terminalFor_isSome_eq]
  cases es[p.extRound]? with
  | none => rfl
  | some _ => exact evalPlaneTable_isSome_of_len hpl p (claimPoint p rho)

theorem terminalFor_challenges_eq {pl : List Fp} {p : Priv} {rho es : List Fp2}
    {tm : SelectedTerminal} (h : terminalFor pl p rho es = some tm) :
    tm.challenges = es := by
  unfold terminalFor at h
  cases he : es[p.extRound]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h; simp only [Bind.bind, Option.bind_some] at h
    cases hev : OwnedSlot.evalPlaneTable pl p (claimPoint p rho) with
    | none => rw [hev] at h; cases h
    | some ev =>
      rw [hev] at h; simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      unfold SelectedTerminal.challenges
      have hlt : p.extRound < es.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at he; cases he
      have heEq : es[p.extRound]'hlt = e := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans he)
      rw [← heEq, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]

theorem jSlotClaims_single_eq (P : BlockParams) (lane : Lane) (rho es terms : List Fp2)
    (ts : List Tab) (k idx : ℕ) (p : Priv) (cl cl' : Claims4) (rs : List (Lane × TermClaim))
    (hsel : selectedPrivate lane k ts = some (idx, p))
    (hrt : ZK60.J.Blk.routeOk lane ts = true)
    (hrec : ZK60.J.Blk.jSlotClaims P (some lane) rho es terms ts k cl [] = .ok (cl', rs)) :
    ∃ tc, ZK60.J.Blk.recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD idx Fp2.zero) = some tc ∧
      rs = [(lane, tc)] := by
  have hgen : ∀ (ts : List Tab) (k : ℕ) (cl : Claims4) (acc : List (Lane × TermClaim)),
      selectedPrivate lane k ts = some (idx, p) →
      ZK60.J.Blk.routeOk lane ts = true →
      ZK60.J.Blk.jSlotClaims P (some lane) rho es terms ts k cl acc = .ok (cl', rs) →
      ∃ tc, ZK60.J.Blk.recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD idx Fp2.zero) = some tc ∧
        rs = acc ++ [(lane, tc)] := by
    intro ts; induction ts with
    | nil => intro _ _ _ hs; cases hs
    | cons t rest ih =>
      intro k cl acc hs hr hj
      have hnone : ∀ (l : List Tab) (k0 : ℕ) (cl0 : Claims4) (acc0 : List (Lane × TermClaim)),
          (l.filter fun tb => match tb with | .priv q => decide (ZK60.J.Blk.ioLane q.cm = some lane) | _ => false).length = 0 →
          ZK60.J.Blk.jSlotClaims P (some lane) rho es terms l k0 cl0 acc0 = .ok (cl', rs) →
          rs = acc0 := by
        intro l; induction l with
        | nil => intro _ _ _ _ h; cases h; rfl
        | cons u us ihu =>
          intro k0 cl0 acc0 hc h
          cases u with
          | eq _ _ => exact ihu k0 cl0 acc0 hc h
          | pub _ => exact ihu k0 cl0 acc0 hc h
          | priv q =>
            simp only [List.filter_cons] at hc
            have hne : ¬ (ZK60.J.Blk.ioLane q.cm = some lane) := by
              intro heq; simp [heq] at hc
            unfold ZK60.J.Blk.jSlotClaims at h; dsimp only at h
            rw [ite_eq_right hne] at h
            exact ihu (k0 + 1) _ acc0 (by simpa [hne] using hc) h
      cases t with
      | eq _ _ =>
        exact ih k cl acc hs (by simpa [ZK60.J.Blk.routeOk] using hr) hj
      | pub _ =>
        exact ih k cl acc hs (by simpa [ZK60.J.Blk.routeOk] using hr) hj
      | priv q =>
        unfold selectedPrivate at hs
        unfold ZK60.J.Blk.routeOk at hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.filter_cons, List.any_cons, Bool.not_eq_true',
          Bool.or_eq_false_iff] at hr
        unfold ZK60.J.Blk.jSlotClaims at hj; dsimp only at hj
        by_cases hio : ZK60.J.Blk.ioLane q.cm = some lane
        · rw [ite_eq_left hio] at hs hj
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          cases hrc : ZK60.J.Blk.recordOf q (claimPoint q rho) (oneMinusProd es) (maskCoef es q.extRound) (terms.getD k Fp2.zero) with
          | none => rw [hrc] at hj; cases hj
          | some tc =>
            rw [hrc] at hj
            have hzero : (rest.filter fun tb => match tb with | .priv q => decide (ZK60.J.Blk.ioLane q.cm = some lane) | _ => false).length = 0 := by
              simp only [hio, ↓reduceIte, List.length_cons, Nat.add_eq_right] at hr
              exact hr.1
            exact ⟨tc, rfl, hnone rest (k + 1) cl (acc ++ [(lane, tc)]) hzero hj⟩
        · rw [ite_eq_right hio] at hs hj
          have hr' : ZK60.J.Blk.routeOk lane rest = true := by
            unfold ZK60.J.Blk.routeOk
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
            simp only [hio, ↓reduceIte] at hr
            exact ⟨hr.1, hr.2.2⟩
          exact ih (k + 1) _ acc hs hr' hj
  simpa using hgen ts k cl [] hsel hrt hrec

/-! ### Opening Audit, `pGroups`, and `openingInput` Shape-Invariance -/

theorem auditClaims_of_parts {cl₁ cl₂ : List Exec.Block.ZClaim}
    (h : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts)
    (n rows : ℕ) (siteRows : List ℕ) (sumRows : Option (ℕ × ℕ)) (prox : ℕ) :
    auditClaims cl₁ n rows siteRows sumRows prox = auditClaims cl₂ n rows siteRows sumRows prox := by
  have hlen : cl₁.length = cl₂.length := by have := congrArg List.length h; simpa using this
  have hloop : ∀ (ci : ℕ) {a b : List Exec.Block.ZClaim} (uses : List ℕ),
      a.map Exec.Block.ZClaim.parts = b.map Exec.Block.ZClaim.parts →
      auditLoop n rows prox siteRows sumRows cl₁.length ci a uses =
        auditLoop n rows prox siteRows sumRows cl₁.length ci b uses := by
    intro ci a b uses hm
    induction a generalizing b ci uses with
    | nil => cases b with | nil => rfl | cons _ _ => cases hm
    | cons x xs ih =>
      cases b with | nil => cases hm | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hone : auditOne n rows prox siteRows sumRows cl₁.length ci x uses =
          auditOne n rows prox siteRows sumRows cl₁.length ci y uses := by
        cases x; cases y; dsimp only at hm; rw [hm.1]; unfold auditOne claimTouched claimWeight; rfl
      unfold auditLoop
      rw [hone]
      cases auditOne n rows prox siteRows sumRows cl₁.length ci y uses with
      | error _ => rfl
      | ok u => exact ih (ci + 1) u hm.2
  unfold auditClaims
  rw [← hlen, hloop 0 (List.replicate rows 0) h]

theorem openingGroupsAt_of_parts {cl₁ cl₂ : List Exec.Block.ZClaim}
    (h : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) (logN : ℕ) :
    openingGroupsAt cl₁ logN = openingGroupsAt cl₂ logN := by
  suffices hgen : ∀ {a b : List Exec.Block.ZClaim} (acc : List ((List Fp2 × ℕ × ℕ) × ℕ)),
      a.map Exec.Block.ZClaim.parts = b.map Exec.Block.ZClaim.parts →
      (a.foldlM (m := Except String) (fun gs c =>
        let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN
        if c.parts.any (fun p => partKeyAt p logN ≠ key) then
          throw "private block: claim parts with different column weights"
        else pure (bumpKey key gs)) acc) =
      (b.foldlM (m := Except String) (fun gs c =>
        let key := partKeyAt (c.parts.headD ⟨0, 0, Fp2.zero, []⟩) logN
        if c.parts.any (fun p => partKeyAt p logN ≠ key) then
          throw "private block: claim parts with different column weights"
        else pure (bumpKey key gs)) acc) from hgen [] h
  intro a b acc hm
  induction a generalizing b acc with
  | nil => cases b with | nil => rfl | cons _ _ => cases hm
  | cons x xs ih =>
    cases b with | nil => cases hm | cons y ys =>
    simp only [List.map_cons, List.cons.injEq] at hm
    simp only [List.foldlM_cons, hm.1]
    split_ifs
    · rfl
    · exact ih _ hm.2

theorem openingHdrOk_of_parts (g : OpenGeom) (logCols : ℕ) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (h : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) :
    openingHdrOk g logCols cl₁ = openingHdrOk g logCols cl₂ := by
  unfold openingHdrOk
  rw [auditClaims_of_parts h, openingGroupsAt_of_parts h]

theorem tokenEpHdrOk_of_parts (data n : ℕ) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (h : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) :
    tokenEpHdrOk cl₁ data n = tokenEpHdrOk cl₂ data n := by
  cases cl₁ with
  | nil => cases cl₂ with | nil => rfl | cons _ _ => cases h
  | cons c₁ r₁ =>
    cases cl₂ with
    | nil => cases h
    | cons c₂ r₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases r₁ with
      | cons _ _ => cases r₂ with | nil => cases h.2 | cons _ _ => rfl
      | nil =>
        cases r₂ with
        | cons _ _ => cases h.2
        | nil => unfold tokenEpHdrOk; dsimp only; rw [h.1]

theorem groupZclaims_lens_of_parts (rows logCols : ℕ) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (h : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts) :
    (groupZclaims (cl₁.map toZClaim) rows logCols).map (fun x => x.2.length) =
      (groupZclaims (cl₂.map toZClaim) rows logCols).map (fun x => x.2.length) := by
  have hpushAt : ∀ (gs₁ gs₂ : List (List Fp2 × List (List Fp2 × Fp2))) (gi : ℕ)
      (m₁ m₂ : List Fp2 × Fp2),
      gs₁.map (fun x => x.2.length) = gs₂.map (fun x => x.2.length) →
      (pushAt gs₁ gi m₁).map (fun x => x.2.length) = (pushAt gs₂ gi m₂).map (fun x => x.2.length) := by
    intro gs₁; induction gs₁ with
    | nil => intro gs₂ _ _ _ hm; cases gs₂ with | nil => rfl | cons _ _ => cases hm
    | cons g₁ r₁ ih =>
      intro gs₂ gi m₁ m₂ hm
      cases gs₂ with | nil => cases hm | cons g₂ r₂ =>
      simp only [List.map_cons, List.cons.injEq] at hm
      cases gi with
      | zero => simp [pushAt, hm.1, hm.2]
      | succ j => simp [pushAt, hm.1, ih r₂ j m₁ m₂ hm.2]
  have hfold : ∀ {a b : List Exec.Block.ZClaim}
      (ks : List ZKey) (gs₁ gs₂ : List (List Fp2 × List (List Fp2 × Fp2))),
      a.map Exec.Block.ZClaim.parts = b.map Exec.Block.ZClaim.parts →
      gs₁.map (fun x => x.2.length) = gs₂.map (fun x => x.2.length) →
      ((a.map toZClaim).foldl (groupStep rows logCols) (ks, gs₁)).1 =
        ((b.map toZClaim).foldl (groupStep rows logCols) (ks, gs₂)).1 ∧
      ((a.map toZClaim).foldl (groupStep rows logCols) (ks, gs₁)).2.map (fun x => x.2.length) =
        ((b.map toZClaim).foldl (groupStep rows logCols) (ks, gs₂)).2.map (fun x => x.2.length) := by
    intro a; induction a with
    | nil =>
      intro b ks gs₁ gs₂ hm hgs
      cases b with | nil => exact ⟨rfl, hgs⟩ | cons _ _ => cases hm
    | cons x xs ih =>
      intro b ks gs₁ gs₂ hm hgs
      cases b with | nil => cases hm | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hw : claimWeights (toZClaim x) rows logCols = claimWeights (toZClaim y) rows logCols := by
        unfold claimWeights toZClaim; rw [hm.1]
      simp only [List.map_cons, List.foldl_cons, groupStep, hw]
      cases keyIdx ks (claimWeights (toZClaim y) rows logCols).2 with
      | some gi => exact ih ks _ _ hm.2 (hpushAt gs₁ gs₂ gi _ _ hgs)
      | none => exact ih _ _ _ hm.2 (by simp [hgs])
  exact (hfold [] [] [] h rfl).2

theorem openingInput_mapShieldClaims_of_shapeEq
    {a₁ a₂ h₁ h₂ : List Exec.Block.ZClaim}
    (ha : List.Forall₂ ZClaimShapeEq a₁ a₂) (hh : List.Forall₂ ZClaimShapeEq h₁ h₂)
    (logup : Exec.Block.ZClaim) :
    (openingInput BlockSources.mapShieldClaims a₁ (h₁ ++ [logup])).isOk =
      (openingInput BlockSources.mapShieldClaims a₂ (h₂ ++ [logup])).isOk := by
  have hone : ∀ (g : BlockSources.SourceLayout) {c₁ c₂ : Exec.Block.ZClaim},
      ZClaimShapeEq c₁ c₂ →
      match oneSite g c₁, oneSite g c₂ with
      | none, none => True
      | some (o₁, t₁, _), some (o₂, t₂, _) => o₁ = o₂ ∧ t₁ = t₂
      | _, _ => False := by
    intro g c₁ c₂ hc
    unfold oneSite
    simp only [hc.2.1, hc.2.2, hc.1]
    cases (c₂.parts.take (c₂.parts.length - 2)).head? with
    | none => trivial
    | some main =>
      simp only [Bind.bind, Option.bind_some, guard, ↓reduceIte, Option.pure_def]
      cases c₂.parts.drop (c₂.parts.length - 2) with
      | nil => trivial
      | cons re r1 =>
        cases r1 with
        | nil => trivial
        | cons im r2 =>
          cases r2 with
          | cons _ _ => trivial
          | nil =>
            dsimp only
            split_ifs
            all_goals simp only [Option.bind_some, failure, Option.bind_none]
            all_goals first
              | trivial
              | (cases (c₂.parts.take (c₂.parts.length - 2)).mapM (fun p => dataPart g p true) with
                  | none => trivial
                  | some _ => exact ⟨rfl, rfl⟩)
  have hsites : ∀ (g : BlockSources.SourceLayout) {l₁ l₂ : List Exec.Block.ZClaim},
      List.Forall₂ ZClaimShapeEq l₁ l₂ →
      (BlockSources.siteClaims g l₁).isSome = (BlockSources.siteClaims g l₂).isSome := by
    intro g l₁ l₂ hl
    have hmap : ∀ {x₁ x₂ : List Exec.Block.ZClaim}, List.Forall₂ ZClaimShapeEq x₁ x₂ →
        match x₁.mapM (oneSite g), x₂.mapM (oneSite g) with
        | none, none => True
        | some m₁, some m₂ => m₁.map Prod.fst = m₂.map Prod.fst
        | _, _ => False := by
      intro x₁ x₂ hx; induction hx with
      | nil => rfl
      | cons h1 _ ih =>
        simp only [List.mapM_cons]
        have ho := hone g h1
        cases hs1 : oneSite g _ <;> cases hs2 : oneSite g _
        · trivial
        · rw [hs1, hs2] at ho; exact False.elim ho
        · rw [hs1, hs2] at ho; exact False.elim ho
        · rw [hs1, hs2] at ho
          simp only [Bind.bind, Option.bind_some]
          cases hm1 : List.mapM (oneSite g) _ <;> cases hm2 : List.mapM (oneSite g) _
          · trivial
          · rw [hm1, hm2] at ih; exact False.elim ih
          · rw [hm1, hm2] at ih; exact False.elim ih
          · rw [hm1, hm2] at ih
            simp only [Option.bind_some, Option.pure_def, List.map_cons, ho.1, ih]
    unfold BlockSources.siteClaims
    rw [hl.length_eq]
    simp only [Bind.bind, guard]
    split_ifs
    · simp only [Option.pure_def, Option.bind_some]
      have hm := hmap hl
      cases hm1 : l₁.mapM (oneSite g) <;> cases hm2 : l₂.mapM (oneSite g)
      · rfl
      · rw [hm1, hm2] at hm; exact False.elim hm
      · rw [hm1, hm2] at hm; exact False.elim hm
      · rw [hm1, hm2] at hm
        simp only [Option.bind_some, hm]
        split_ifs <;> rfl
    · rfl
  have hsplit : ∀ (xs : List Exec.Block.ZClaim), ZK60.J.Blk.splitLast (xs ++ [logup]) = some (xs, logup) := by
    intro xs; unfold ZK60.J.Blk.splitLast
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [List.dropLast_append_of_ne_nil]
  unfold openingInput BlockSources.mapShieldClaims BlockSources.mapBlockClaims
  rw [hsplit h₁, hsplit h₂]
  simp only [Bind.bind, Except.bind]
  split_ifs with hb
  · rfl
  · have hA := hsites BlockSources.shieldA ha
    have hH := hsites BlockSources.shieldH hh
    cases h1 : BlockSources.siteClaims BlockSources.shieldA a₁ <;>
      cases h2 : BlockSources.siteClaims BlockSources.shieldA a₂ <;> simp [h1, h2] at hA
    · rfl
    · cases h3 : BlockSources.siteClaims BlockSources.shieldH h₁ <;>
        cases h4 : BlockSources.siteClaims BlockSources.shieldH h₂ <;> simp [h3, h4] at hH
      · rfl
      · simp only [Option.bind_some, guard]
        split_ifs
        · simp only [Option.pure_def, Option.bind_some]
          cases logup.parts.mapM (fun p => dataPart BlockSources.shieldH p false) <;> rfl
        · rfl

end ShadowRels

/-! ## 2. Primitive Stage `PProg.res` Shape-Independence -/

section StagePrims

private theorem ptLen_andThen_ret' {Q D α β : Type} {p : PProg Q D α} {f : α → β} {n : ℕ}
    (hp : p.PtLen n) : (p.andThen fun a => .ret (f a)).PtLen n :=
  (Nat.add_zero n) ▸ PProg.PtLen.andThen hp fun _ => rfl

theorem trAbsorbVecsFixed_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) :
    ∀ (k : ℕ) (vs : List (List Fp2)) (t : Tr), (trAbsorbVecsFixed Lq hL20 key k vs t).PtLen k
  | 0, _, _ => rfl
  | k + 1, vs, t => by
    unfold trAbsorbVecsFixed
    rw [show k + 1 = 1 + k by omega]
    exact PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key t pcsVecLabel _ _)
      fun t1 => trAbsorbVecsFixed_ptLen Lq hL20 key k vs.tail t1

theorem slotProveFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (t : Tr) :
    (slotProveFixedProg Lq hL20 key P D s active hist acc t).PtLen (slotFixedLen P s) := by
  unfold slotProveFixedProg slotFixedLen
  rw [show P.draws s + 4 + 2 * slotN P s = P.draws s + (1 + (1 + (1 + (2 * slotN P s + 1)))) by omega]
  exact PProg.PtLen.andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (P.draws s) t) fun dr =>
    PProg.PtLen.andThen (trAbsorbKeyed_ptLen Lq hL20 key dr.2 labPbSlot _ _) fun t2 =>
      PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key t2) fun ct =>
        PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key ct.2 labPbScalar _ _) fun t4 =>
          PProg.PtLen.andThen (B1PackRes.scProveFixedProg_ptLen Lq hL20 key (slotN P s) _ _ t4) fun scr =>
            ptLen_andThen_ret' (trAbsorbFp2Keyed_ptLen Lq hL20 key scr.2.2 labPbTerm _ _)

theorem ownedSlotStepProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) :
    (ownedSlotStepProg Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur).PtLen (slotFixedLen P s) := by
  unfold ownedSlotStepProg
  rw [← slotFixedLen_atLog P (elog s) s]
  exact ptLen_andThen_ret' (slotProveFixedProg_ptLen Lq hL20 JTrTag.stage.key (atLog P (elog s)) _ s _ _ cur.acc cur.tr)

theorem ownedSlotsFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) :
    ∀ (m : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor),
      (ownedSlotsFixedProg Lq hL20 P elog sel D prepared stage beta gamma alpha m active s cur).PtLen (slotsFixedLen P s m)
  | 0, _, _, _ => rfl
  | m + 1, active, s, cur => by
    unfold ownedSlotsFixedProg slotsFixedLen
    refine PProg.PtLen.andThen (ownedSlotStepProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha s active cur) fun r => ?_
    cases r.1 with
    | none => exact ptLen_andThen_ret' (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m false (s + 1) _)
    | some p =>
      obtain ⟨sp, cur'⟩ := p
      rw [← Nat.add_zero (slotsFixedLen P (s + 1) m)]
      exact PProg.PtLen.andThen
        (ownedSlotsFixedProg_ptLen Lq hL20 P elog sel D prepared stage beta gamma alpha m true (s + 1) cur')
        (fun rest => by cases rest.1 <;> exact rfl)

theorem zkBMaskFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr) :
    (zkBMaskFixedProg Lq hL20 key U hbij active M S tree fs t).PtLen (zkBMaskFixedLen S) := by
  unfold zkBMaskFixedProg zkBMaskFixedLen
  rw [show 2 * S + 69 = 1 + (1 + ((2 * S + 2) + (1 + (mQ + 3) / 4))) by unfold mQ; omega]
  exact PProg.PtLen.andThen (trChallengeFp2Keyed_ptLen Lq (by omega) key t) fun th =>
    PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key th.2 maskQLabel _ _) fun t1 =>
      PProg.PtLen.andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key (2 * S + 2) t1) fun rs =>
        PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key rs.2 maskProxLabel _ _) fun t2 =>
          ptLen_andThen_ret' (trSqueezeVecKeyed_ptLen Lq (by omega) key ((mQ + 3) / 4) t2)

theorem openingAuditFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (active hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr) :
    (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree active hdrOk cl t).PtLen
      (openingAuditFixedLen nClaims rows nGroups prm.nQ) := by
  unfold openingAuditFixedProg openingAuditFixedLen
  rw [show nClaims + rows + nGroups + 1 + (prm.nQ + 3) / 4 =
      nClaims + (rows + (nGroups + (1 + (prm.nQ + 3) / 4))) by omega]
  exact PProg.PtLen.andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t) fun lams =>
    PProg.PtLen.andThen (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows lams.2) fun proxR =>
      PProg.PtLen.andThen (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ proxR.2) fun t1 =>
        PProg.PtLen.andThen (trAbsorbFp2Keyed_ptLen Lq hL20 key t1 pcsProxLabel _ _) fun t2 =>
          ptLen_andThen_ret' (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) t2)

theorem openMAHFixedProg_ptLen (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table) (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor) :
    (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
        gA gH M TA TH treeM treeA treeH nF outStage logup active st).PtLen
      (openMAHFixedLen S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH prm.nQ) := by
  unfold openMAHFixedProg openMAHFixedLen
  rw [Nat.add_assoc]
  exact PProg.PtLen.andThen (zkBMaskFixedProg_ptLen Lq hL20 JTrTag.stage.key U hbij _ M S treeM _ st.tr) fun rM =>
    PProg.PtLen.andThen (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA treeA _ _ _ rM.2) fun rA =>
      ptLen_andThen_ret' (openingAuditFixedProg_ptLen Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH treeH _ _ _ rA.2)

/-- `ConcreteSlots.privateWords` has length equal to the number of `.priv` tables in `df.tabs`. -/
theorem stgPrivVals_length {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (P : BlockParams) (assign : Cm → Exec.Block.ZClaim → K) (rho es : List Fp2) :
    ∀ ts : List Tab, (stgPrivVals U hbij P assign rho es ts).length = (ts.filter Tab.isPriv).length
  | [] => rfl
  | .eq _ _ :: ts => stgPrivVals_length U hbij P assign rho es ts
  | .pub _ :: ts => stgPrivVals_length U hbij P assign rho es ts
  | .priv _ :: ts => by
    simp only [stgPrivVals, List.filter_cons, Tab.isPriv, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (stgPrivVals_length U hbij P assign rho es ts)

theorem concreteSlotData_terms_length {K : Type} [Field K] [Algebra GF K] (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (P : BlockParams) (assign : Hist → Cm → Exec.Block.ZClaim → K)
    (select : ℕ → Option Lane) (plane : Lane → List Fp) (M : MTable) (pair : Fp2)
    (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (full : List Fp2) :
    ((ConcreteSlots.slotData U hbij P assign select plane M pair).terms s hist acc df c full).length =
      (df.tabs.filter Tab.isPriv).length := by
  unfold ConcreteSlots.slotData polySlotData ConcreteSlots.privateWords ConcreteSlots.patchSelected
  dsimp only
  cases select s with
  | none => exact stgPrivVals_length U hbij P (assign hist) _ _ df.tabs
  | some ln =>
    dsimp only
    cases selectedPrivate ln 0 df.tabs with
    | none => exact stgPrivVals_length U hbij P (assign hist) _ _ df.tabs
    | some ip =>
      dsimp only
      cases terminalFor (plane ln) ip.2 (full.take (slotShape P s).1) (full.drop (slotShape P s).1) with
      | none => exact stgPrivVals_length U hbij P (assign hist) _ _ df.tabs
      | some _ => rw [List.length_set]; exact stgPrivVals_length U hbij P (assign hist) _ _ df.tabs

/-- Pure post-processor of `slotProveFixedProg` given the evaluated `scProveFixedProg` output `scr`. -/
private def slotProvePost (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist)
    (acc : Acc) (drV : List Fp2) (cV : Fp2) (scr : List (List Fp2) × List Fp2 × Tr) :
    Option (SlotProof × SlotRec × Acc) :=
  let defRes := if active then P.define s hist drV else .error "inactive"
  let cOk := active && !cV.isZero
  match defRes with
  | .error _ => none
  | .ok df =>
    if !cOk then none
    else
      let scalar := D.scalar s hist acc df cV
      let rhoFull := scr.2.1
      let rho := rhoFull.take (Exec.Block.slotShape P s).1
      let es := rhoFull.drop (Exec.Block.slotShape P s).1
      if es.any (fun x => x.isZero || decide (x = Fp2.one)) then none
      else
        let tms := D.terms s hist acc df cV rhoFull
        match Exec.Block.slotDefChecks P s acc df with
        | .error _ => none
        | .ok _ =>
          match Exec.Block.hostedSum acc.scalars scalar df.hosted with
          | .error _ => none
          | .ok claimed =>
            match Exec.Block.tabVals (Exec.Block.oneMinusProd es) rho tms df.tabs 0 with
            | .error _ => none
            | .ok vals =>
              let fin := scFinalExec scr.1 rhoFull claimed
              let sp : SlotProof := ⟨scalar, scr.1, tms⟩
              let rec_ : SlotRec := ⟨drV, cV, scalar, claimed, rho, es, tms, fin⟩
              let acc' := Exec.Block.slotAcc P s acc df cV scalar
                ((fin.sub (df.poly vals)).mul cV.inv) rhoFull tms
              some (sp, rec_, acc')

private def slotProveStratTup (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist)
    (acc : Acc) (drV : List Fp2) (cV : Fp2) : Bool × Fp2 × WProver (slotN P s) :=
  let defRes := if active then P.define s hist drV else .error "inactive"
  let cOk := active && !cV.isZero
  match defRes with
  | .ok df =>
    if cOk then (true, D.scalar s hist acc df cV, D.strat s hist acc df cV)
    else (false, Fp2.zero, D.strat s hist acc df cV)
  | .error _ => (false, Fp2.zero, dummyWP (slotN P s))

private theorem slotProveFixedProg_res_one {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P : BlockParams) (D : SlotData P) (s : ℕ) (active : Bool) (hist : Hist) (acc : Acc) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let drV := (List.range (P.draws s)).map (fun k => challengeFp2Of (v (base + k)))
    let t1 := if P.draws s = 0 then t else ⟨v (base + P.draws s - 1), t.counter + UInt64.ofNat (P.draws s), key⟩
    let cV := challengeFp2Of (v (base + P.draws s + 1))
    let trSc : Tr := ⟨v (base + P.draws s + 1 + 1), t1.counter + 1, key⟩
    let bSc := base + P.draws s + 1 + 1 + 1
    let tup := slotProveStratTup P D s active hist acc drV cV
    let scr := (scProveFixedProg Lq hL20 key (slotN P s) tup.1 tup.2.2 trSc).res H v bSc
    (slotProveFixedProg Lq hL20 key P D s active hist acc t).res H v base =
      (slotProvePost P D s active hist acc drV cV scr, ⟨v (bSc + 2 * slotN P s), scr.2.2.counter, key⟩) := by
  unfold slotProveFixedProg
  rw [PProg.res_andThen H v _ _ (P.draws s) base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v (P.draws s) t base]
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s) (trAbsorbKeyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbKeyed_res Lq hL20 key _ _ _ _ H v (base + P.draws s)]
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1) (trChallengeFp2Keyed_ptLen Lq (by omega) key _)]
  rw [trChallengeFp2Keyed_res Lq (by omega) key _ H v (base + P.draws s + 1)]
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + P.draws s + 1 + 1)]
  rw [PProg.res_andThen H v _ _ (2 * slotN P s) (base + P.draws s + 1 + 1 + 1) (B1PackRes.scProveFixedProg_ptLen Lq hL20 key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + P.draws s + 1 + 1 + 1 + 2 * slotN P s)]
  dsimp only [PProg.res]
  refine Prod.ext ?_ rfl
  unfold slotProvePost slotProveStratTup
  dsimp only
  set drV := (List.range (P.draws s)).map (fun k => challengeFp2Of (v (base + k)))
  set cV := challengeFp2Of (v (base + P.draws s + 1))
  cases active with
  | false => rfl
  | true =>
    cases hdef : P.define s hist drV with
    | error _ => rfl
    | ok df =>
      by_cases hc0 : cV.isZero = true
      · simp only [hc0, Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte]
      · simp only [hc0, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set scr := (scProveFixedProg Lq hL20 key (slotN P s) true (D.strat s hist acc df cV) _).res H v (base + P.draws s + 1 + 1 + 1)
        by_cases hes : (scr.2.1.drop (slotShape P s).1).any (fun x => x.isZero || decide (x = Fp2.one)) = true
        · simp only [hes, ↓reduceIte]
        · simp only [hes, Bool.false_eq_true, ↓reduceIte]
          cases slotDefChecks P s acc df with
          | error _ => rfl
          | ok _ =>
            cases hostedSum acc.scalars (D.scalar s hist acc df cV) df.hosted with
            | error _ => rfl
            | ok _ =>
              cases tabVals (oneMinusProd (scr.2.1.drop (slotShape P s).1)) (scr.2.1.take (slotShape P s).1)
                  (D.terms s hist acc df cV scr.2.1) df.tabs 0 <;> rfl

private theorem slotProvePost_shape (P₁ P₂ : BlockParams) (hBP : BlockParamsShapeEq P₁ P₂)
    (D₁ : SlotData P₁) (D₂ : SlotData P₂) (s : ℕ)
    (hdef : ∀ hist dr, match P₁.define s hist dr, P₂.define s hist dr with
      | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False)
    (hCan₁ : DataCanon D₁) (hCan₂ : DataCanon D₂)
    (hTL₁ : ∀ hist acc df c full, (D₁.terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (hTL₂ : ∀ hist acc df c full, (D₂.terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (active : Bool) (hist : Hist) {acc₁ acc₂ : Acc} (hacc : AccShapeEq acc₁ acc₂)
    (drV : List Fp2) (cV : Fp2) (scr₁ scr₂ : List (List Fp2) × List Fp2 × Tr)
    (hrhoEq : scr₁.2.1 = scr₂.2.1) (hrhoLen : scr₁.2.1.length = slotN P₁ s)
    (hlen₁ : scr₁.1.length = slotN P₁ s) (hlen₂ : scr₂.1.length = slotN P₂ s)
    (hrds₁ : ∀ df₁, active = true → P₁.define s hist drV = .ok df₁ → ¬cV.isZero = true →
      ∀ r ∈ scr₁.1, r.length = slotD P₁ s + 1)
    (hrds₂ : ∀ df₂, active = true → P₂.define s hist drV = .ok df₂ → ¬cV.isZero = true →
      ∀ r ∈ scr₂.1, r.length = slotD P₂ s + 1) :
    match slotProvePost P₁ D₁ s active hist acc₁ drV cV scr₁,
          slotProvePost P₂ D₂ s active hist acc₂ drV cV scr₂ with
    | none, none => True
    | some (sp₁, rec₁, acc₁'), some (sp₂, rec₂, acc₂') =>
        SlotProofShape (slotShape P₁ s, slotTerms P₁ s) sp₁ ∧
        SlotProofShape (slotShape P₂ s, slotTerms P₂ s) sp₂ ∧
        rec₁.draws = rec₂.draws ∧ rec₁.rho = rec₂.rho ∧ rec₁.es = rec₂.es ∧
        rec₁.rho.length = (slotShape P₁ s).1 ∧ rec₂.rho.length = (slotShape P₂ s).1 ∧
        sp₁.terms = rec₁.terms ∧ sp₂.terms = rec₂.terms ∧
        (∀ x ∈ rec₁.terms, canon x = true) ∧ (∀ x ∈ rec₂.terms, canon x = true) ∧
        AccShapeEq acc₁' acc₂' ∧
        (∃ df₁ df₂, P₁.define s hist rec₁.draws = .ok df₁ ∧ P₂.define s hist rec₂.draws = .ok df₂ ∧
          SlotDefShapeEq df₁ df₂ ∧ sp₁.terms.length = (df₁.tabs.filter Tab.isPriv).length ∧
          sp₂.terms.length = (df₂.tabs.filter Tab.isPriv).length ∧
          rec₁.terms = D₁.terms s hist acc₁ df₁ rec₁.c (rec₁.rho ++ rec₁.es) ∧
          rec₂.terms = D₂.terms s hist acc₂ df₂ rec₂.c (rec₂.rho ++ rec₂.es))
    | _, _ => False := by
  have hsh : slotShape P₁ s = slotShape P₂ s := by unfold slotShape; rw [hBP.slots]
  have htm : slotTerms P₁ s = slotTerms P₂ s := by unfold slotTerms; rw [hBP.terms]
  unfold slotProvePost
  cases active with
  | false => trivial
  | true =>
    dsimp only
    have hd := hdef hist drV
    cases hd1 : P₁.define s hist drV <;> cases hd2 : P₂.define s hist drV
    · trivial
    · rw [hd1, hd2] at hd; exact False.elim hd
    · rw [hd1, hd2] at hd; exact False.elim hd
    · rename_i df₁ df₂
      rw [hd1, hd2] at hd
      by_cases hc0 : cV.isZero = true
      · simp only [hc0, Bool.not_true, Bool.and_false, Bool.not_false, ↓reduceIte]
      · simp only [hc0, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← hrhoEq, ← hsh]
        by_cases hes : (scr₁.2.1.drop (slotShape P₁ s).1).any (fun x => x.isZero || decide (x = Fp2.one)) = true
        · simp only [hes, ↓reduceIte]
        · simp only [hes, Bool.false_eq_true, ↓reduceIte]
          have hchkEq := slotDefChecks_of_shapeEq hBP s hacc hd
          cases hchk1 : slotDefChecks P₁ s acc₁ df₁ <;> cases hchk2 : slotDefChecks P₂ s acc₂ df₂
          · trivial
          · rw [hchk1, hchk2] at hchkEq; cases hchkEq
          · rw [hchk1, hchk2] at hchkEq; cases hchkEq
          · have hprivEq : (df₁.tabs.filter Tab.isPriv).length = slotTerms P₁ s := by
              unfold slotDefChecks at hchk1
              dsimp only at hchk1
              split_ifs at hchk1 with h1 h2 h3
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_ne_iff] at h1; exact h1.1.2
            have hhostEq := hostedSum_isOk_of_shapeEq hacc.scalars (s₁ := D₁.scalar s hist acc₁ df₁ cV)
              (s₂ := D₂.scalar s hist acc₂ df₂ cV) hd.1
            cases hh1 : hostedSum acc₁.scalars (D₁.scalar s hist acc₁ df₁ cV) df₁.hosted <;>
              cases hh2 : hostedSum acc₂.scalars (D₂.scalar s hist acc₂ df₂ cV) df₂.hosted
            · trivial
            · rw [hh1, hh2] at hhostEq; cases hhostEq
            · rw [hh1, hh2] at hhostEq; cases hhostEq
            · have htvEq := tabVals_isOk_of_shapeEq (oneMinusProd (scr₁.2.1.drop (slotShape P₁ s).1))
                (oneMinusProd (scr₁.2.1.drop (slotShape P₁ s).1)) (scr₁.2.1.take (slotShape P₁ s).1)
                (D₁.terms s hist acc₁ df₁ cV scr₁.2.1) (D₂.terms s hist acc₂ df₂ cV scr₁.2.1) 0 hd.2
              cases htv1 : tabVals (oneMinusProd (scr₁.2.1.drop (slotShape P₁ s).1))
                  (scr₁.2.1.take (slotShape P₁ s).1) (D₁.terms s hist acc₁ df₁ cV scr₁.2.1) df₁.tabs 0 <;>
                cases htv2 : tabVals (oneMinusProd (scr₁.2.1.drop (slotShape P₁ s).1))
                  (scr₁.2.1.take (slotShape P₁ s).1) (D₂.terms s hist acc₂ df₂ cV scr₁.2.1) df₂.tabs 0
              · trivial
              · rw [htv1, htv2] at htvEq; cases htvEq
              · rw [htv1, htv2] at htvEq; cases htvEq
              · have hrhoLen1 : (scr₁.2.1.take (slotShape P₁ s).1).length = (slotShape P₁ s).1 := by
                  rw [List.length_take, hrhoLen]; unfold slotN; omega
                have hct1 : ∀ x ∈ D₁.terms s hist acc₁ df₁ cV scr₁.2.1, canon x = true := fun x hx =>
                  (canon_iff_fp2Canon x).mpr (hCan₁.terms s hist acc₁ df₁ cV scr₁.2.1 x hx)
                have hct2 : ∀ x ∈ D₂.terms s hist acc₂ df₂ cV scr₁.2.1, canon x = true := fun x hx =>
                  (canon_iff_fp2Canon x).mpr (hCan₂.terms s hist acc₂ df₂ cV scr₁.2.1 x hx)
                have htl1 : (D₁.terms s hist acc₁ df₁ cV scr₁.2.1).length = slotTerms P₁ s :=
                  (hTL₁ hist acc₁ df₁ cV scr₁.2.1).trans hprivEq
                have htl2 : (D₂.terms s hist acc₂ df₂ cV scr₁.2.1).length = slotTerms P₂ s :=
                  (hTL₂ hist acc₂ df₂ cV scr₁.2.1).trans ((tabs_filter_isPriv_len_of_shapeEq hd.2).symm.trans (hprivEq.trans htm))
                have hsp1 : SlotProofShape (slotShape P₁ s, slotTerms P₁ s)
                    ⟨D₁.scalar s hist acc₁ df₁ cV, scr₁.1, D₁.terms s hist acc₁ df₁ cV scr₁.2.1⟩ :=
                  ⟨by simpa [slotN] using hlen₁, hrds₁ df₁ rfl hd1 hc0, htl1⟩
                have hsp2 : SlotProofShape (slotShape P₁ s, slotTerms P₂ s)
                    ⟨D₂.scalar s hist acc₂ df₂ cV, scr₂.1, D₂.terms s hist acc₂ df₂ cV scr₁.2.1⟩ :=
                  ⟨by rw [hsh]; simpa [slotN] using hlen₂, fun r hr => by rw [hsh]; exact hrds₂ df₂ rfl hd2 hc0 r hr, htl2⟩
                dsimp only
                refine ⟨hsp1, hsp2, rfl, rfl, rfl, hrhoLen1, hrhoLen1,
                  rfl, rfl, hct1, hct2,
                  slotAcc_of_shapeEq hBP s hacc hd cV _ _ _ _ scr₁.2.1 _ _ hct1 hct2,
                  df₁, df₂, hd1, hd2, hd, hTL₁ _ _ _ _ _, hTL₂ _ _ _ _ _,
                  by rw [List.take_append_drop], by rw [List.take_append_drop]⟩

/-- Exact `slotProveFixedProg.res` shape-independence across two shape-equivalent instances. -/
theorem slotProveFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (P₁ P₂ : BlockParams) (hBP : BlockParamsShapeEq P₁ P₂)
    (D₁ : SlotData P₁) (D₂ : SlotData P₂) (s : ℕ)
    (hdef : ∀ hist dr, match P₁.define s hist dr, P₂.define s hist dr with
      | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False)
    (hCan₁ : DataCanon D₁) (hCan₂ : DataCanon D₂)
    (hW₁ : ∀ hist acc df c, WLenCanon (slotD P₁ s) (slotN P₁ s) (D₁.strat s hist acc df c))
    (hW₂ : ∀ hist acc df c, WLenCanon (slotD P₂ s) (slotN P₂ s) (D₂.strat s hist acc df c))
    (hTL₁ : ∀ hist acc df c full, (D₁.terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (hTL₂ : ∀ hist acc df c full, (D₂.terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (active : Bool) (hist : Hist) {acc₁ acc₂ : Acc} (hacc : AccShapeEq acc₁ acc₂)
    (t₁ t₂ : Tr) (hctr : t₁.counter = t₂.counter) (_hkey : t₁.key = t₂.key)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (slotProveFixedProg Lq hL20 key P₁ D₁ s active hist acc₁ t₁).res H v base
    let r₂ := (slotProveFixedProg Lq hL20 key P₂ D₂ s active hist acc₂ t₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
    match r₁.1, r₂.1 with
    | none, none => True
    | some (sp₁, rec₁, acc₁'), some (sp₂, rec₂, acc₂') =>
        SlotProofShape (slotShape P₁ s, slotTerms P₁ s) sp₁ ∧
        SlotProofShape (slotShape P₂ s, slotTerms P₂ s) sp₂ ∧
        rec₁.draws = rec₂.draws ∧ rec₁.rho = rec₂.rho ∧ rec₁.es = rec₂.es ∧
        rec₁.rho.length = (slotShape P₁ s).1 ∧ rec₂.rho.length = (slotShape P₂ s).1 ∧
        sp₁.terms = rec₁.terms ∧ sp₂.terms = rec₂.terms ∧
        (∀ x ∈ rec₁.terms, canon x = true) ∧ (∀ x ∈ rec₂.terms, canon x = true) ∧
        AccShapeEq acc₁' acc₂' ∧
        (∃ df₁ df₂, P₁.define s hist rec₁.draws = .ok df₁ ∧ P₂.define s hist rec₂.draws = .ok df₂ ∧
          SlotDefShapeEq df₁ df₂ ∧ sp₁.terms.length = (df₁.tabs.filter Tab.isPriv).length ∧
          sp₂.terms.length = (df₂.tabs.filter Tab.isPriv).length ∧
          rec₁.terms = D₁.terms s hist acc₁ df₁ rec₁.c (rec₁.rho ++ rec₁.es) ∧
          rec₂.terms = D₂.terms s hist acc₂ df₂ rec₂.c (rec₂.rho ++ rec₂.es))
    | _, _ => False := by
  have hsh : slotShape P₁ s = slotShape P₂ s := by unfold slotShape; rw [hBP.slots]
  have hsn : slotN P₁ s = slotN P₂ s := by unfold slotN; rw [hsh]
  have hdr : P₁.draws s = P₂.draws s := congrFun hBP.draws s
  dsimp only
  rw [slotProveFixedProg_res_one hL20 key P₁ D₁ s active hist acc₁ t₁ H v base,
      slotProveFixedProg_res_one hL20 key P₂ D₂ s active hist acc₂ t₂ H v base]
  dsimp only
  set drV := (List.range (P₁.draws s)).map (fun k => challengeFp2Of (v (base + k)))
  set cV := challengeFp2Of (v (base + P₁.draws s + 1))
  set bSc := base + P₁.draws s + 1 + 1 + 1
  have hdrEq : (List.range (P₂.draws s)).map (fun k => challengeFp2Of (v (base + k))) = drV := by rw [← hdr]
  have hcEq : challengeFp2Of (v (base + P₂.draws s + 1)) = cV := by rw [← hdr]
  have hbSc2 : base + P₂.draws s + 1 + 1 + 1 = bSc := by rw [← hdr]
  set trSc₁ : Tr := ⟨v (base + P₁.draws s + 1 + 1), (if P₁.draws s = 0 then t₁ else ⟨v (base + P₁.draws s - 1), t₁.counter + UInt64.ofNat (P₁.draws s), key⟩).counter + 1, key⟩
  set trSc₂ : Tr := ⟨v (base + P₂.draws s + 1 + 1), (if P₂.draws s = 0 then t₂ else ⟨v (base + P₂.draws s - 1), t₂.counter + UInt64.ofNat (P₂.draws s), key⟩).counter + 1, key⟩
  have ht4Ctr : trSc₁.counter = trSc₂.counter := by
    dsimp only [trSc₁, trSc₂]; rw [← hdr]; split_ifs <;> simp [hctr]
  set tup₁ := slotProveStratTup P₁ D₁ s active hist acc₁ drV cV
  set tup₂ := slotProveStratTup P₂ D₂ s active hist acc₂ ((List.range (P₂.draws s)).map (fun k => challengeFp2Of (v (base + k)))) (challengeFp2Of (v (base + P₂.draws s + 1)))
  have hs1 := scProveFixedProg_res_shape Lq hL20 key H v (slotN P₁ s) tup₁.1 tup₁.2.2 trSc₁ bSc
  have hs2 := scProveFixedProg_res_shape Lq hL20 key H v (slotN P₂ s) tup₂.1 tup₂.2.2 trSc₂ (base + P₂.draws s + 1 + 1 + 1)
  have hctrEq : ((scProveFixedProg Lq hL20 key (slotN P₁ s) tup₁.1 tup₁.2.2 trSc₁).res H v bSc).2.2.counter =
      ((scProveFixedProg Lq hL20 key (slotN P₂ s) tup₂.1 tup₂.2.2 trSc₂).res H v (base + P₂.draws s + 1 + 1 + 1)).2.2.counter := by
    rw [hs1.2.2.1, hs2.2.2.1, hbSc2, ← hsn]; split_ifs <;> simp [ht4Ctr]
  have hrhoEq : ((scProveFixedProg Lq hL20 key (slotN P₁ s) tup₁.1 tup₁.2.2 trSc₁).res H v bSc).2.1 =
      ((scProveFixedProg Lq hL20 key (slotN P₂ s) tup₂.1 tup₂.2.2 trSc₂).res H v (base + P₂.draws s + 1 + 1 + 1)).2.1 := by
    rw [hs1.2.1, hs2.2.1, hbSc2, ← hsn]
  have hrhoLen : ((scProveFixedProg Lq hL20 key (slotN P₁ s) tup₁.1 tup₁.2.2 trSc₁).res H v bSc).2.1.length = slotN P₁ s := by
    rw [hs1.2.1, List.length_map, List.length_range]
  have hrds1 : ∀ df₁, active = true → P₁.define s hist drV = .ok df₁ → ¬cV.isZero = true →
      ∀ r ∈ ((scProveFixedProg Lq hL20 key (slotN P₁ s) tup₁.1 tup₁.2.2 trSc₁).res H v bSc).1, r.length = slotD P₁ s + 1 := by
    intro df₁ hact hd1 hc0 r hr
    have ht1 : tup₁ = (true, D₁.scalar s hist acc₁ df₁ cV, D₁.strat s hist acc₁ df₁ cV) := by
      dsimp only [tup₁, slotProveStratTup]
      simp only [hact, hd1, hc0, Bool.not_false, Bool.and_true, ↓reduceIte]
    exact (hs1.2.2.2 (slotD P₁ s) (by rw [ht1]) (by rw [ht1]; exact hW₁ hist acc₁ df₁ cV) r hr).1
  have hrds2 : ∀ df₂, active = true → P₂.define s hist drV = .ok df₂ → ¬cV.isZero = true →
      ∀ r ∈ ((scProveFixedProg Lq hL20 key (slotN P₂ s) tup₂.1 tup₂.2.2 trSc₂).res H v (base + P₂.draws s + 1 + 1 + 1)).1, r.length = slotD P₂ s + 1 := by
    intro df₂ hact hd2 hc0 r hr
    have ht2 : tup₂ = (true, D₂.scalar s hist acc₂ df₂ cV, D₂.strat s hist acc₂ df₂ cV) := by
      dsimp only [tup₂, slotProveStratTup]
      rw [hdrEq, hcEq]
      simp only [hact, hd2, hc0, Bool.not_false, Bool.and_true, ↓reduceIte]
    exact (hs2.2.2.2 (slotD P₂ s) (by rw [ht2]) (by rw [ht2]; exact hW₂ hist acc₂ df₂ cV) r hr).1
  refine ⟨hctrEq, rfl, ?_⟩
  rw [hdrEq, hcEq]
  exact slotProvePost_shape P₁ P₂ hBP D₁ D₂ s hdef hCan₁ hCan₂ hTL₁ hTL₂ active hist hacc drV cV
    _ _ hrhoEq hrhoLen hs1.1 hs2.1 hrds1 hrds2

/-- Helper: if `terminalFor` succeeds and `ownSlotData` wrote the selected term, `checkSelected` ALWAYS returns `.ok`. -/
private theorem checkSelected_isOk_of_ownSlotData (P : BlockParams) (D : Fp2 → SlotData P)
    (pl : List Fp) (pr : Fp2) (lane : Lane) (s : ℕ) (hist : Hist) (acc0 : Acc)
    (df : SlotDef) (idx : ℕ) (p : Priv) (tm : SelectedTerminal)
    (sp : SlotProof) (rc : SlotRec) (ac : Acc) (cl' : Claims4) (rs : List (Lane × TermClaim)) (tr : Tr)
    (hdf : P.define s hist rc.draws = .ok df)
    (hsel : selectedPrivate lane 0 df.tabs = some (idx, p))
    (hrt : ZK60.J.Blk.routeOk lane df.tabs = true)
    (htf : terminalFor pl p rc.rho rc.es = some tm)
    (hcl : ZK60.J.Blk.jSlotClaims P (some lane) rc.rho rc.es rc.terms df.tabs 0 acc0.claims [] = .ok (cl', rs))
    (hspT : sp.terms = rc.terms)
    (hrtm : rc.terms = (ownSlotData P D lane pl pr).terms s hist acc0 df rc.c (rc.rho ++ rc.es))
    (hTL : ((D pr).terms s hist acc0 df rc.c (rc.rho ++ rc.es)).length = (df.tabs.filter Tab.isPriv).length)
    (hrhoLen : rc.rho.length = (slotShape P s).1) :
    (checkSelected P pl pr lane s hist (sp, rc, { ac with claims := cl' }, rs, tr)).isOk = true := by
  have hselLt : ∀ (ts : List Tab) (k i : ℕ) (q : Priv),
      selectedPrivate lane k ts = some (i, q) → i < k + (ts.filter Tab.isPriv).length := by
    intro ts; induction ts with
    | nil => intro _ _ _ h; cases h
    | cons t rest ih =>
      intro k i q h
      cases t with
      | eq _ _ => exact ih k i q h
      | pub _ => exact ih k i q h
      | priv q0 =>
        unfold selectedPrivate at h
        simp only [List.filter_cons, Tab.isPriv, ↓reduceIte, List.length_cons]
        split_ifs at h with hq
        · cases h; omega
        · have := ih (k + 1) i q h; omega
  have hidxLt : idx < ((D pr).terms s hist acc0 df rc.c (rc.rho ++ rc.es)).length := by
    rw [hTL]; simpa using hselLt df.tabs 0 idx p hsel
  have htake : (rc.rho ++ rc.es).take (slotShape P s).1 = rc.rho := by
    rw [← hrhoLen]; exact List.take_left
  have hdrop : (rc.rho ++ rc.es).drop (slotShape P s).1 = rc.es := by
    rw [← hrhoLen]; exact List.drop_left
  have htermAt : sp.terms[idx]? = some (tm.value pr) := by
    rw [hspT, hrtm]; unfold ownSlotData; dsimp only
    rw [hsel]; dsimp only
    rw [htake, hdrop, htf]; dsimp only
    exact List.getElem?_set_self hidxLt
  have htermGetD : rc.terms.getD idx Fp2.zero = tm.value pr := by
    rw [List.getD_eq_getElem?_getD, ← hspT, htermAt]; rfl
  have hchal : tm.challenges = rc.es := terminalFor_challenges_eq htf
  obtain ⟨tc, htc, hrs⟩ := jSlotClaims_single_eq P lane rc.rho rc.es rc.terms df.tabs 0 idx p acc0.claims cl' rs hsel hrt hcl
  rw [htermGetD] at htc
  unfold checkSelected
  simp only [hdf, Except.mapError, Bind.bind, Except.bind, hsel, htf, htermAt, hchal, ne_eq, not_true_eq_false,
    or_self, ↓reduceIte, htc, hrs, orRefuse, Except.isOk, Except.toBool]

/-- Exact `ownedSlotStepProg.res` shape-independence across two shape-equivalent instances. -/
theorem ownedSlotStepProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (P₁ P₂ : BlockParams) (hBP : BlockParamsShapeEq P₁ P₂)
    (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D₁ : (s : ℕ) → Fp2 → SlotData (atLog P₁ (elog s)))
    (D₂ : (s : ℕ) → Fp2 → SlotData (atLog P₂ (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2) (s : ℕ)
    (hdef : ∀ hist dr, match (atLog P₁ (elog s)).define s hist dr, (atLog P₂ (elog s)).define s hist dr with
      | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False)
    (hCan₁ : ∀ pr, DataCanon (D₁ s pr)) (hCan₂ : ∀ pr, DataCanon (D₂ s pr))
    (hW₁ : ∀ pr hist acc df c, WLenCanon (slotD (atLog P₁ (elog s)) s) (slotN (atLog P₁ (elog s)) s) ((D₁ s pr).strat s hist acc df c))
    (hW₂ : ∀ pr hist acc df c, WLenCanon (slotD (atLog P₂ (elog s)) s) (slotN (atLog P₂ (elog s)) s) ((D₂ s pr).strat s hist acc df c))
    (hTL₁ : ∀ pr hist acc df c full, ((D₁ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (hTL₂ : ∀ pr hist acc df c full, ((D₂ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (active : Bool) {cur₁ cur₂ : SlotCursor} (hcur : CursorShapeEq cur₁ cur₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (ownedSlotStepProg Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha s active cur₁).res H v base
    let r₂ := (ownedSlotStepProg Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha s active cur₂).res H v base
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
    match r₁.1, r₂.1 with
    | none, none => True
    | some (sp₁, cur₁'), some (sp₂, cur₂') =>
        SlotProofShape (slotShape P₁ s, slotTerms P₁ s) sp₁ ∧
        SlotProofShape (slotShape P₂ s, slotTerms P₂ s) sp₂ ∧
        CursorShapeEq cur₁' cur₂'
    | _, _ => False := by
  have hBPL : BlockParamsShapeEq (atLog P₁ (elog s)) (atLog P₂ (elog s)) := blockParamsShapeEq_atLog hBP (elog s)
  have hhist : histOf beta gamma alpha cur₁.recs = histOf beta gamma alpha cur₂.recs := by
    unfold histOf; rw [hcur.draws]
  have htakeSel : ∀ ln, match cur₁.pairs.take stage ln, cur₂.pairs.take stage ln with
      | none, none => True | some (_, n₁), some (_, n₂) => LivePairsShapeEq n₁ n₂ | _, _ => False := by
    intro ln; unfold LivePairs.take; rw [hcur.pairs.1]
    cases pairTake cur₂.pairs.next stage ln with
    | none => trivial
    | some nxt =>
      have hlen := hcur.pairs.2
      cases hu1 : cur₁.pairs.unread with
      | nil =>
        cases hu2 : cur₂.pairs.unread with
        | nil => trivial
        | cons _ _ => simp [hu1, hu2] at hlen
      | cons _ _ =>
        cases hu2 : cur₂.pairs.unread with
        | nil => simp [hu1, hu2] at hlen
        | cons _ _ => exact ⟨rfl, by simp [hu1, hu2] at hlen; exact hlen⟩
  have hplLen : (sourcePlane prep₁ cur₁.pairs.next).length = (sourcePlane prep₂ cur₂.pairs.next).length := by
    unfold sourcePlane
    rw [hcur.pairs.1, List.length_take, List.length_take, List.length_drop, List.length_drop,
      prep₁.messageLength, prep₂.messageLength]
  unfold ownedSlotStepProg
  rw [PProg.res_andThen H v _ _ (slotFixedLen (atLog P₁ (elog s)) s) base (slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (slotFixedLen (atLog P₂ (elog s)) s) base (slotProveFixedProg_ptLen Lq hL20 _ _ _ _ _ _ _ _)]
  dsimp only [PProg.res]
  cases hsel : sel s with
  | none =>
    simp only [Bool.and_true]
    rw [hhist]
    have hstep := slotProveFixedProg_res_shape hL20 JTrTag.stage.key (atLog P₁ (elog s)) (atLog P₂ (elog s))
      hBPL (D₁ s Fp2.zero) (D₂ s Fp2.zero) s hdef (hCan₁ Fp2.zero) (hCan₂ Fp2.zero)
      (hW₁ Fp2.zero) (hW₂ Fp2.zero) (hTL₁ Fp2.zero) (hTL₂ Fp2.zero)
      active (histOf beta gamma alpha cur₂.recs) hcur.acc cur₁.tr cur₂.tr hcur.ctr hcur.key H v base
    refine ⟨hstep.1, hstep.2.1, ?_⟩
    cases active with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      have hs := hstep.2.2
      unfold ownedSlotPost
      cases hr1 : (slotProveFixedProg Lq hL20 JTrTag.stage.key (atLog P₁ (elog s)) (D₁ s Fp2.zero) s true
          (histOf beta gamma alpha cur₂.recs) cur₁.acc cur₁.tr).res H v base with | mk o1 tr1 =>
      cases hr2 : (slotProveFixedProg Lq hL20 JTrTag.stage.key (atLog P₂ (elog s)) (D₂ s Fp2.zero) s true
          (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).res H v base with | mk o2 tr2 =>
      rw [hr1, hr2] at hs hstep
      cases o1 with
      | none =>
        cases o2 with
        | none => trivial
        | some _ => exact False.elim hs
      | some v1 =>
        cases o2 with
        | none => exact False.elim hs
        | some v2 =>
          rcases v1 with ⟨sp1, rec1, acc1'⟩
          rcases v2 with ⟨sp2, rec2, acc2'⟩
          obtain ⟨hsp1, hsp2, hdraw, hrho, hes, _, _, _, _, hct1, hct2, hacc', df1, df2, hdf1, hdf2, hdfS, _, _, _, _⟩ := hs
          have hdf1' : P₁.define s (histOf beta gamma alpha cur₂.recs) rec2.draws = .ok df1 := hdraw ▸ hdf1
          have hdf2' : P₂.define s (histOf beta gamma alpha cur₂.recs) rec2.draws = .ok df2 := hdf2
          simp only [jStRouteX, jStTail, hhist, hdraw, hdf1', hdf2', hrho, hes]
          have hjcl := jSlotClaims_of_shapeEq hBPL none rec1.rho rec1.es rec1.terms rec2.terms hct1 hct2 0
            hdfS.2 hcur.acc.claims .nil
          rw [hrho, hes] at hjcl
          cases hcl1 : ZK60.J.Blk.jSlotClaims (atLog P₁ (elog s)) none rec2.rho rec2.es rec1.terms df1.tabs 0 cur₁.acc.claims [] <;>
            cases hcl2 : ZK60.J.Blk.jSlotClaims (atLog P₂ (elog s)) none rec2.rho rec2.es rec2.terms df2.tabs 0 cur₂.acc.claims []
          · trivial
          · rw [hcl1, hcl2] at hjcl; exact False.elim hjcl
          · rw [hcl1, hcl2] at hjcl; exact False.elim hjcl
          · rw [hcl1, hcl2] at hjcl
            refine ⟨hsp1, hsp2, ⟨by simp [hcur.draws, hdraw],
              ⟨hacc'.cs, hacc'.scalars, hacc'.fs, hacc'.hostFs, hjcl.1⟩,
              hstep.1, hstep.2.1, hcur.pairs, hcur.census⟩⟩
  | some lane =>
    simp only
    rw [hhist]
    have hts := htakeSel lane
    cases ht1 : cur₁.pairs.take stage lane <;> cases ht2 : cur₂.pairs.take stage lane
    · simp only [Option.map_none, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hstep := slotProveFixedProg_res_shape hL20 JTrTag.stage.key (atLog P₁ (elog s)) (atLog P₂ (elog s))
        hBPL (D₁ s Fp2.zero) (D₂ s Fp2.zero) s hdef (hCan₁ Fp2.zero) (hCan₂ Fp2.zero)
        (hW₁ Fp2.zero) (hW₂ Fp2.zero) (hTL₁ Fp2.zero) (hTL₂ Fp2.zero)
        false (histOf beta gamma alpha cur₂.recs) hcur.acc cur₁.tr cur₂.tr hcur.ctr hcur.key H v base
      exact ⟨hstep.1, hstep.2.1, trivial⟩
    · rw [ht1, ht2] at hts; exact False.elim hts
    · rw [ht1, ht2] at hts; exact False.elim hts
    · rename_i pn1 pn2
      obtain ⟨pair1, next1⟩ := pn1
      obtain ⟨pair2, next2⟩ := pn2
      rw [ht1, ht2] at hts
      simp only [Option.map_some, Option.isSome_some, Bool.and_true]
      have hOwnCan1 : DataCanon (ownSlotData (atLog P₁ (elog s)) (D₁ s) lane (sourcePlane prep₁ cur₁.pairs.next) pair1) :=
        ownSlotData_canon (D₁ s) lane (sourcePlane prep₁ cur₁.pairs.next) pair1 (hCan₁ pair1)
      have hOwnCan2 : DataCanon (ownSlotData (atLog P₂ (elog s)) (D₂ s) lane (sourcePlane prep₂ cur₂.pairs.next) pair2) :=
        ownSlotData_canon (D₂ s) lane (sourcePlane prep₂ cur₂.pairs.next) pair2 (hCan₂ pair2)
      have hOwnTL1 : ∀ hist acc df c full,
          ((ownSlotData (atLog P₁ (elog s)) (D₁ s) lane (sourcePlane prep₁ cur₁.pairs.next) pair1).terms s hist acc df c full).length =
            (df.tabs.filter Tab.isPriv).length := by
        intro hist acc df c full
        unfold ownSlotData; dsimp only
        cases selectedPrivate lane 0 df.tabs with
        | none => exact hTL₁ pair1 hist acc df c full
        | some ip =>
          dsimp only
          cases terminalFor (sourcePlane prep₁ cur₁.pairs.next) ip.2 _ _ with
          | none => exact hTL₁ pair1 hist acc df c full
          | some _ => rw [List.length_set]; exact hTL₁ pair1 hist acc df c full
      have hOwnTL2 : ∀ hist acc df c full,
          ((ownSlotData (atLog P₂ (elog s)) (D₂ s) lane (sourcePlane prep₂ cur₂.pairs.next) pair2).terms s hist acc df c full).length =
            (df.tabs.filter Tab.isPriv).length := by
        intro hist acc df c full
        unfold ownSlotData; dsimp only
        cases selectedPrivate lane 0 df.tabs with
        | none => exact hTL₂ pair2 hist acc df c full
        | some ip =>
          dsimp only
          cases terminalFor (sourcePlane prep₂ cur₂.pairs.next) ip.2 _ _ with
          | none => exact hTL₂ pair2 hist acc df c full
          | some _ => rw [List.length_set]; exact hTL₂ pair2 hist acc df c full
      have hstep := slotProveFixedProg_res_shape hL20 JTrTag.stage.key (atLog P₁ (elog s)) (atLog P₂ (elog s))
        hBPL
        (ownSlotData (atLog P₁ (elog s)) (D₁ s) lane (sourcePlane prep₁ cur₁.pairs.next) pair1)
        (ownSlotData (atLog P₂ (elog s)) (D₂ s) lane (sourcePlane prep₂ cur₂.pairs.next) pair2)
        s hdef hOwnCan1 hOwnCan2 (hW₁ pair1) (hW₂ pair2) hOwnTL1 hOwnTL2
        active (histOf beta gamma alpha cur₂.recs) hcur.acc cur₁.tr cur₂.tr hcur.ctr hcur.key H v base
      refine ⟨hstep.1, hstep.2.1, ?_⟩
      cases active with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        simp only [↓reduceIte]
        have hs := hstep.2.2
        unfold ownedSlotPost
        cases hr1 : (slotProveFixedProg Lq hL20 JTrTag.stage.key (atLog P₁ (elog s))
            (ownSlotData (atLog P₁ (elog s)) (D₁ s) lane (sourcePlane prep₁ cur₁.pairs.next) pair1) s true
            (histOf beta gamma alpha cur₂.recs) cur₁.acc cur₁.tr).res H v base with | mk o1 tr1 =>
        cases hr2 : (slotProveFixedProg Lq hL20 JTrTag.stage.key (atLog P₂ (elog s))
            (ownSlotData (atLog P₂ (elog s)) (D₂ s) lane (sourcePlane prep₂ cur₂.pairs.next) pair2) s true
            (histOf beta gamma alpha cur₂.recs) cur₂.acc cur₂.tr).res H v base with | mk o2 tr2 =>
        rw [hr1, hr2] at hs hstep
        cases o1 with
        | none =>
          cases o2 with
          | none => trivial
          | some _ => exact False.elim hs
        | some v1 =>
          cases o2 with
          | none => exact False.elim hs
          | some v2 =>
            rcases v1 with ⟨sp1, rec1, acc1'⟩
            rcases v2 with ⟨sp2, rec2, acc2'⟩
            obtain ⟨hsp1, hsp2, hdraw, hrho, hes, hrhoL1, hrhoL2, hspT1, hspT2, hct1, hct2, hacc',
              df1, df2, hdf1, hdf2, hdfS, _, _, hrtm1, hrtm2⟩ := hs
            have hdf1' : P₁.define s (histOf beta gamma alpha cur₂.recs) rec2.draws = .ok df1 := hdraw ▸ hdf1
            have hdf2' : P₂.define s (histOf beta gamma alpha cur₂.recs) rec2.draws = .ok df2 := hdf2
            have hrtEq := routeOk_of_shapeEq lane hdfS.2
            simp only [jStRouteX, hhist, hdraw, hdf1', hdf2', hrtEq]
            by_cases hrt : ZK60.J.Blk.routeOk lane df2.tabs = true
            · have hrt1 : ZK60.J.Blk.routeOk lane df1.tabs = true := hrtEq.trans hrt
              simp only [hrt, ↓reduceIte, jStTail, hdraw, hdf1', hdf2', hrho, hes]
              have hjcl := jSlotClaims_of_shapeEq hBPL (some lane) rec1.rho rec1.es rec1.terms rec2.terms
                hct1 hct2 0 hdfS.2 hcur.acc.claims .nil
              rw [hrho, hes] at hjcl
              cases hcl1 : ZK60.J.Blk.jSlotClaims (atLog P₁ (elog s)) (some lane) rec2.rho rec2.es rec1.terms df1.tabs 0 cur₁.acc.claims [] <;>
                cases hcl2 : ZK60.J.Blk.jSlotClaims (atLog P₂ (elog s)) (some lane) rec2.rho rec2.es rec2.terms df2.tabs 0 cur₂.acc.claims []
              · trivial
              · rw [hcl1, hcl2] at hjcl; exact False.elim hjcl
              · rw [hcl1, hcl2] at hjcl; exact False.elim hjcl
              · rename_i cn1 cn2
                rw [hcl1, hcl2] at hjcl
                simp only [ht1, ht2]
                have hselEq := selectedPrivate_of_shapeEq lane 0 hdfS.2
                have hcsBoth : (checkSelected (atLog P₁ (elog s)) (sourcePlane prep₁ cur₁.pairs.next) pair1 lane s
                    (histOf beta gamma alpha cur₂.recs) (sp1, rec1, { acc1' with claims := cn1.1 }, cn1.2, tr1)).isOk =
                  (checkSelected (atLog P₂ (elog s)) (sourcePlane prep₂ cur₂.pairs.next) pair2 lane s
                    (histOf beta gamma alpha cur₂.recs) (sp2, rec2, { acc2' with claims := cn2.1 }, cn2.2, tr2)).isOk := by
                  cases hsel2 : selectedPrivate lane 0 df2.tabs with
                  | none =>
                    have hsel1 : selectedPrivate lane 0 df1.tabs = none := hselEq.trans hsel2
                    unfold checkSelected
                    simp only [hdraw, hdf1', hdf2', Except.mapError, Bind.bind, Except.bind, hsel1, hsel2, orRefuse]
                  | some ip =>
                    obtain ⟨idx, p⟩ := ip
                    have hsel1 : selectedPrivate lane 0 df1.tabs = some (idx, p) := hselEq.trans hsel2
                    have htfEq := terminalFor_isSome_of_len hplLen p rec2.rho rec2.es
                    cases htf1 : terminalFor (sourcePlane prep₁ cur₁.pairs.next) p rec2.rho rec2.es with
                    | none =>
                      have htf2 : terminalFor (sourcePlane prep₂ cur₂.pairs.next) p rec2.rho rec2.es = none := by
                        cases h2 : terminalFor (sourcePlane prep₂ cur₂.pairs.next) p rec2.rho rec2.es
                        · rfl
                        · simp [htf1, h2] at htfEq
                      unfold checkSelected
                      simp only [hdraw, hdf1', hdf2', Except.mapError, Bind.bind, Except.bind, hsel1, hsel2, hrho, hes, htf1, htf2, orRefuse]
                    | some tm1 =>
                      cases htf2 : terminalFor (sourcePlane prep₂ cur₂.pairs.next) p rec2.rho rec2.es with
                      | none => simp [htf1, htf2] at htfEq
                      | some tm2 =>
                        have hok1 := checkSelected_isOk_of_ownSlotData (atLog P₁ (elog s)) (D₁ s)
                          (sourcePlane prep₁ cur₁.pairs.next) pair1 lane s (histOf beta gamma alpha cur₂.recs)
                          cur₁.acc df1 idx p tm1 sp1 rec1 acc1' cn1.1 cn1.2 tr1
                          (hdraw.symm ▸ hdf1) hsel1 hrt1 (hrho.symm ▸ hes.symm ▸ htf1)
                          (hrho.symm ▸ hes.symm ▸ hcl1) hspT1 hrtm1 (hTL₁ pair1 _ _ _ _ _) hrhoL1
                        have hok2 := checkSelected_isOk_of_ownSlotData (atLog P₂ (elog s)) (D₂ s)
                          (sourcePlane prep₂ cur₂.pairs.next) pair2 lane s (histOf beta gamma alpha cur₂.recs)
                          cur₂.acc df2 idx p tm2 sp2 rec2 acc2' cn2.1 cn2.2 tr2
                          hdf2 hsel2 hrt htf2 hcl2 hspT2 hrtm2 (hTL₂ pair2 _ _ _ _ _) hrhoL2
                        rw [hok1, hok2]
                cases hck1 : checkSelected (atLog P₁ (elog s)) (sourcePlane prep₁ cur₁.pairs.next) pair1 lane s
                    (histOf beta gamma alpha cur₂.recs) (sp1, rec1, { acc1' with claims := cn1.1 }, cn1.2, tr1) <;>
                  cases hck2 : checkSelected (atLog P₂ (elog s)) (sourcePlane prep₂ cur₂.pairs.next) pair2 lane s
                    (histOf beta gamma alpha cur₂.recs) (sp2, rec2, { acc2' with claims := cn2.1 }, cn2.2, tr2)
                · trivial
                · rw [hck1, hck2] at hcsBoth; cases hcsBoth
                · rw [hck1, hck2] at hcsBoth; cases hcsBoth
                · have hpu := pushAll_of_shapeEq stage hcur.census hjcl.2
                  cases hp1 : pushAll cur₁.census stage cn1.2 <;> cases hp2 : pushAll cur₂.census stage cn2.2
                  · trivial
                  · rw [hp1, hp2] at hpu; exact False.elim hpu
                  · rw [hp1, hp2] at hpu; exact False.elim hpu
                  · rw [hp1, hp2] at hpu
                    refine ⟨hsp1, hsp2, ⟨by simp [hcur.draws, hdraw],
                      ⟨hacc'.cs, hacc'.scalars, hacc'.fs, hacc'.hostFs, hjcl.1⟩,
                      hstep.1, hstep.2.1, hts, hpu⟩⟩
            · simp only [hrt, Bool.false_eq_true, ↓reduceIte]

/-- Exact `ownedSlotsFixedProg.res` shape-independence by induction on slot count `m`. -/
theorem ownedSlotsFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (P₁ P₂ : BlockParams) (hBP : BlockParamsShapeEq P₁ P₂)
    (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
    (D₁ : (s : ℕ) → Fp2 → SlotData (atLog P₁ (elog s)))
    (D₂ : (s : ℕ) → Fp2 → SlotData (atLog P₂ (elog s)))
    (prep₁ prep₂ : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (hdef : ∀ s hist dr, match (atLog P₁ (elog s)).define s hist dr, (atLog P₂ (elog s)).define s hist dr with
      | .error _, .error _ => True | .ok df₁, .ok df₂ => SlotDefShapeEq df₁ df₂ | _, _ => False)
    (hCan₁ : ∀ s pr, DataCanon (D₁ s pr)) (hCan₂ : ∀ s pr, DataCanon (D₂ s pr))
    (hW₁ : ∀ s pr hist acc df c, WLenCanon (slotD (atLog P₁ (elog s)) s) (slotN (atLog P₁ (elog s)) s) ((D₁ s pr).strat s hist acc df c))
    (hW₂ : ∀ s pr hist acc df c, WLenCanon (slotD (atLog P₂ (elog s)) s) (slotN (atLog P₂ (elog s)) s) ((D₂ s pr).strat s hist acc df c))
    (hTL₁ : ∀ s pr hist acc df c full, ((D₁ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (hTL₂ : ∀ s pr hist acc df c full, ((D₂ s pr).terms s hist acc df c full).length = (df.tabs.filter Tab.isPriv).length)
    (H : QB Lq → Dig) (v : ℕ → Dig) :
    ∀ (m s base : ℕ) (active : Bool) {cur₁ cur₂ : SlotCursor}, CursorShapeEq cur₁ cur₂ →
      let r₁ := (ownedSlotsFixedProg Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha m active s cur₁).res H v base
      let r₂ := (ownedSlotsFixedProg Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha m active s cur₂).res H v base
      r₁.2.counter = r₂.2.counter ∧ r₁.2.key = r₂.2.key ∧
      match r₁.1, r₂.1 with
      | none, none => True
      | some (sps₁, cur₁'), some (sps₂, cur₂') =>
          sps₁.length = m ∧ sps₂.length = m ∧
          (∀ j (hj : j < sps₁.length), SlotProofShape (slotShape P₁ (s + j), slotTerms P₁ (s + j)) sps₁[j]) ∧
          (∀ j (hj : j < sps₂.length), SlotProofShape (slotShape P₂ (s + j), slotTerms P₂ (s + j)) sps₂[j]) ∧
          CursorShapeEq cur₁' cur₂'
      | _, _ => False
  | 0, _, _, active, cur₁, cur₂, hcur => by
    dsimp only [ownedSlotsFixedProg, PProg.res]
    refine ⟨hcur.ctr, hcur.key, ?_⟩
    cases active with
    | false => trivial
    | true => exact ⟨rfl, rfl, fun _ hj => by simp at hj, fun _ hj => by simp at hj, hcur⟩
  | m + 1, s, base, active, cur₁, cur₂, hcur => by
    dsimp only
    unfold ownedSlotsFixedProg
    have hlenEq : slotFixedLen P₁ s = slotFixedLen P₂ s := by
      unfold slotFixedLen slotN slotShape; rw [hBP.slots, congrFun hBP.draws s]
    rw [PProg.res_andThen H v _ _ (slotFixedLen P₁ s) base (ownedSlotStepProg_ptLen Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha s active cur₁)]
    rw [PProg.res_andThen H v _ _ (slotFixedLen P₂ s) base (ownedSlotStepProg_ptLen Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha s active cur₂)]
    rw [← hlenEq]
    have hstep := ownedSlotStepProg_res_shape hL20 P₁ P₂ hBP elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha s
      (hdef s) (hCan₁ s) (hCan₂ s) (hW₁ s) (hW₂ s) (hTL₁ s) (hTL₂ s) active hcur H v base
    cases hr1 : (ownedSlotStepProg Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha s active cur₁).res H v base with
    | mk o1 tr1 =>
    cases hr2 : (ownedSlotStepProg Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha s active cur₂).res H v base with
    | mk o2 tr2 =>
    rw [hr1, hr2] at hstep
    dsimp only at hstep ⊢
    cases o1 with
    | none =>
      cases o2 with
      | some _ => exact False.elim hstep.2.2
      | none =>
        rw [PProg.res_andThen H v _ _ (slotsFixedLen P₁ (s + 1) m) (base + slotFixedLen P₁ s)
          (ownedSlotsFixedProg_ptLen Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha m false (s + 1) _)]
        rw [PProg.res_andThen H v _ _ (slotsFixedLen P₂ (s + 1) m) (base + slotFixedLen P₁ s)
          (ownedSlotsFixedProg_ptLen Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha m false (s + 1) _)]
        dsimp only [PProg.res]
        have ih := ownedSlotsFixedProg_res_shape hL20 P₁ P₂ hBP elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha
          hdef hCan₁ hCan₂ hW₁ hW₂ hTL₁ hTL₂ H v m (s + 1) (base + slotFixedLen P₁ s) false
          (cur₁ := { cur₁ with tr := tr1 }) (cur₂ := { cur₂ with tr := tr2 })
          ⟨hcur.draws, hcur.acc, hstep.1, hstep.2.1, hcur.pairs, hcur.census⟩
        exact ⟨ih.1, ih.2.1, trivial⟩
    | some p1 =>
      cases o2 with
      | none => exact False.elim hstep.2.2
      | some p2 =>
        obtain ⟨sp1, cur1'⟩ := p1
        obtain ⟨sp2, cur2'⟩ := p2
        obtain ⟨hsp1, hsp2, hcur'⟩ := hstep.2.2
        rw [PProg.res_andThen H v _ _ (slotsFixedLen P₁ (s + 1) m) (base + slotFixedLen P₁ s)
          (ownedSlotsFixedProg_ptLen Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha m true (s + 1) cur1')]
        rw [PProg.res_andThen H v _ _ (slotsFixedLen P₂ (s + 1) m) (base + slotFixedLen P₁ s)
          (ownedSlotsFixedProg_ptLen Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha m true (s + 1) cur2')]
        have ih := ownedSlotsFixedProg_res_shape hL20 P₁ P₂ hBP elog sel D₁ D₂ prep₁ prep₂ stage beta gamma alpha
          hdef hCan₁ hCan₂ hW₁ hW₂ hTL₁ hTL₂ H v m (s + 1) (base + slotFixedLen P₁ s) true hcur'
        cases hrest1 : (ownedSlotsFixedProg Lq hL20 P₁ elog sel D₁ prep₁ stage beta gamma alpha m true (s + 1) cur1').res H v (base + slotFixedLen P₁ s) with
        | mk ro1 rtr1 =>
        cases hrest2 : (ownedSlotsFixedProg Lq hL20 P₂ elog sel D₂ prep₂ stage beta gamma alpha m true (s + 1) cur2').res H v (base + slotFixedLen P₁ s) with
        | mk ro2 rtr2 =>
        rw [hrest1, hrest2] at ih
        dsimp only at ih ⊢
        cases ro1 with
        | none =>
          cases ro2 with
          | none => exact ⟨ih.1, ih.2.1, trivial⟩
          | some _ => exact False.elim ih.2.2
        | some q1 =>
          cases ro2 with
          | none => exact False.elim ih.2.2
          | some q2 =>
            obtain ⟨sps1, cur1''⟩ := q1
            obtain ⟨sps2, cur2''⟩ := q2
            obtain ⟨hl1, hl2, hsh1, hsh2, hcur''⟩ := ih.2.2
            refine ⟨ih.1, ih.2.1, by simp [hl1], by simp [hl2], ?_, ?_, hcur''⟩
            · intro j hj
              cases j with
              | zero => simpa using hsp1
              | succ j' =>
                simpa [show s + (j' + 1) = s + 1 + j' by omega] using hsh1 j' (Nat.lt_of_succ_lt_succ hj)
            · intro j hj
              cases j with
              | zero => simpa using hsp2
              | succ j' =>
                simpa [show s + (j' + 1) = s + 1 + j' by omega] using hsh2 j' (Nat.lt_of_succ_lt_succ hj)

theorem merkleLevels_pathD_length {d : ℕ} (tr : MerkleLevels d) (j : ℕ) (hj : j < 2 ^ d) :
    (tr.pathD j).length = d := by
  unfold MerkleLevels.pathD
  rw [dite_eq_left hj]
  induction d generalizing j with
  | zero => cases tr; rfl
  | succ d ih =>
    cases tr with
    | layer lv up =>
      simp only [MerkleLevels.path, List.length_cons]
      exact congrArg Nat.succ (ih up (j / 2) (by rw [pow_succ'] at hj; omega))

theorem zkBMaskFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (g : Geom) (S : ℕ) (hvec : g.maskVec = 2 * mMsg) (hchk : g.maskChecks = mQ)
    (hpath : g.maskPath = 12) (hrows : g.mRows = 2 * S + 4)
    (active : Bool) (M : MTable) (tree : MerkleLevels 12) (fs : List Exec.Block.MaskFunctional) (t : Tr)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r := (zkBMaskFixedProg Lq hL20 key U hbij active M S tree fs t).res H v base
    let pos := idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)))
    r.2.counter = t.counter + 1 + UInt64.ofNat (2 * S + 2) + UInt64.ofNat ((mQ + 3) / 4) ∧
    r.2.key = key ∧
    r.1.columns.map Column.j = pos ∧
    (active = true → MaskOpenShape g r.1 pos) := by
  unfold zkBMaskFixedProg
  rw [PProg.res_andThen H v _ _ 1 base (trChallengeFp2Keyed_ptLen Lq (by omega) key t)]
  rw [trChallengeFp2Keyed_res Lq (by omega) key t H v base]
  rw [PProg.res_andThen H v _ _ 1 (base + 1) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + 1)]
  rw [PProg.res_andThen H v _ _ (2 * S + 2) (base + 1 + 1) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key _ _)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v (2 * S + 2) _ (base + 1 + 1)]
  rw [PProg.res_andThen H v _ _ 1 (base + 1 + 1 + (2 * S + 2)) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + 1 + 1 + (2 * S + 2))]
  rw [PProg.res_andThen H v _ _ ((mQ + 3) / 4) (base + 1 + 1 + (2 * S + 2) + 1) (trSqueezeVecKeyed_ptLen Lq (by omega) key _ _)]
  rw [trSqueezeVecKeyed_res Lq (by omega) key H v ((mQ + 3) / 4) _ (base + 1 + 1 + (2 * S + 2) + 1)]
  dsimp only [PProg.res]
  have hnz1 : 2 * S + 2 ≠ 0 := by omega
  have hnz2 : (mQ + 3) / 4 ≠ 0 := by decide
  simp only [hnz1, hnz2, ↓reduceIte]
  have hmapJ : ((idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)))).map
      (fun j => ofOCol (j, mCol S (cosetPt (rootFp 12)) M j, M.salts j, tree.pathD j))).map Column.j =
      idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k))) := by
    rw [List.map_map]
    exact List.map_id' _
  refine ⟨trivial, trivial, hmapJ, fun hact => ?_⟩
  rw [ite_eq_left hact, ite_eq_left hact]
  have hposLen : (idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)))).length = mQ := by
    rw [idxOf_length]; simp; decide
  refine ⟨by rw [polyWords_length, hvec], by rw [polyWords_length, hvec],
    by rw [List.length_map, hposLen, hchk], hmapJ, fun c hc => ?_⟩
  obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hc
  have hj2 : j < 2 ^ 12 := idxOf_lt_pow 12 mQ _ j (by simpa [mDom] using hjMem)
  refine ⟨by rw [hpath]; exact hj2, by rw [hrows]; exact mCol_length S _ M j,
    by rw [hpath]; exact merkleLevels_pathD_length tree j hj2, fun w hw => ?_⟩
  have hcW := mCol_canon S (cosetPt (rootFp 12)) M j w hw
  have hp : P64.toNat = gP := by decide
  exact UInt64.lt_iff_toNat_lt.mpr (hp.symm ▸ hcW)

private theorem groupRhosAux_length (rows : ℕ) :
    ∀ (gs : List (List Fp2 × List (List Fp2 × Fp2))) (lams : List Fp2),
      (groupRhosAux rows gs lams).length = gs.length
  | [], _ => rfl
  | _ :: rest, _ => congrArg Nat.succ (groupRhosAux_length rows rest _)

theorem openingAuditFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (d : Dim)
    (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (hdVec : d.vec = prm.n + prm.qPad) (hdChk : d.checks = prm.nQ)
    (hdEnc : d.encCols = prm.nn) (hdPath : d.path = depth)
    (T₁ T₂ : Table) (hTrows : T₁.rows.length = rows ∧ T₂.rows.length = rows)
    (hTcols₁ : ∀ j < prm.nn, (T₁.cols j).length = rows ∧ ∀ w ∈ T₁.cols j, w.v < P64)
    (hTcols₂ : ∀ j < prm.nn, (T₂.cols j).length = rows ∧ ∀ w ∈ T₂.cols j, w.v < P64)
    (tree₁ tree₂ : MerkleLevels depth)
    (active hdrOk : Bool) {cl₁ cl₂ : List Exec.Block.ZClaim}
    (hcl : cl₁.map Exec.Block.ZClaim.parts = cl₂.map Exec.Block.ZClaim.parts)
    (t₁ t₂ : Tr) (hctr : t₁.counter = t₂.counter)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₁ tree₁ active hdrOk cl₁ t₁).res H v base
    let r₂ := (openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T₂ tree₂ active hdrOk cl₂ t₂).res H v base
    let pos := idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map (fun k => v (base + nClaims + rows + nGroups + 1 + k)))
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = key ∧ r₂.2.key = key ∧
    match r₁.1, r₂.1 with
    | none, none => True
    | some o₁, some o₂ => OpenZkShape d nGroups rows o₁ pos ∧ OpenZkShape d nGroups rows o₂ pos
    | _, _ => False := by
  have hpg : (pGroups prm T₁ (cl₁.map toZClaim)).map (fun x => x.2.length) =
      (pGroups prm T₂ (cl₂.map toZClaim)).map (fun x => x.2.length) := by
    unfold pGroups; rw [hTrows.1, hTrows.2]; exact groupZclaims_lens_of_parts rows prm.logCols hcl
  have hpgLen : (pGroups prm T₁ (cl₁.map toZClaim)).length = (pGroups prm T₂ (cl₂.map toZClaim)).length := by
    have := congrArg List.length hpg; simpa using this
  unfold openingAuditFixedProg
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t₁)]
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t₂)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v nClaims t₁ base]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v nClaims t₂ base]
  rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows _)]
  rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows _)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v rows _ (base + nClaims)]
  rw [trChallengeFp2VecKeyed_res Lq (by omega) key H v rows _ (base + nClaims)]
  rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ _)]
  rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ _)]
  rw [trAbsorbVecsFixed_res Lq hL20 key H v nGroups _ _ (base + nClaims + rows)]
  rw [trAbsorbVecsFixed_res Lq hL20 key H v nGroups _ _ (base + nClaims + rows)]
  rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + nClaims + rows + nGroups)]
  rw [trAbsorbFp2Keyed_res Lq hL20 key _ _ _ _ H v (base + nClaims + rows + nGroups)]
  rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
    (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)]
  rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
    (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)]
  rw [trSqueezeVecKeyed_res Lq (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)]
  rw [trSqueezeVecKeyed_res Lq (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)]
  dsimp only [PProg.res]
  have hqNz : (prm.nQ + 3) / 4 ≠ 0 := by omega
  simp only [hqNz, ↓reduceIte]
  have hctrEq : ((if nGroups = 0 then (if rows = 0 then (if nClaims = 0 then t₁ else ⟨v (base + nClaims - 1), t₁.counter + UInt64.ofNat nClaims, key⟩)
        else ⟨v (base + nClaims + rows - 1), (if nClaims = 0 then t₁ else ⟨v (base + nClaims - 1), t₁.counter + UInt64.ofNat nClaims, key⟩).counter + UInt64.ofNat rows, key⟩)
      else ⟨v (base + nClaims + rows + nGroups - 1), (if rows = 0 then (if nClaims = 0 then t₁ else ⟨v (base + nClaims - 1), t₁.counter + UInt64.ofNat nClaims, key⟩)
        else ⟨v (base + nClaims + rows - 1), (if nClaims = 0 then t₁ else ⟨v (base + nClaims - 1), t₁.counter + UInt64.ofNat nClaims, key⟩).counter + UInt64.ofNat rows, key⟩).counter, key⟩).counter) =
      ((if nGroups = 0 then (if rows = 0 then (if nClaims = 0 then t₂ else ⟨v (base + nClaims - 1), t₂.counter + UInt64.ofNat nClaims, key⟩)
        else ⟨v (base + nClaims + rows - 1), (if nClaims = 0 then t₂ else ⟨v (base + nClaims - 1), t₂.counter + UInt64.ofNat nClaims, key⟩).counter + UInt64.ofNat rows, key⟩)
      else ⟨v (base + nClaims + rows + nGroups - 1), (if rows = 0 then (if nClaims = 0 then t₂ else ⟨v (base + nClaims - 1), t₂.counter + UInt64.ofNat nClaims, key⟩)
        else ⟨v (base + nClaims + rows - 1), (if nClaims = 0 then t₂ else ⟨v (base + nClaims - 1), t₂.counter + UInt64.ofNat nClaims, key⟩).counter + UInt64.ofNat rows, key⟩).counter, key⟩).counter) := by
    split_ifs <;> simp [hctr]
  refine ⟨congrArg (· + UInt64.ofNat ((prm.nQ + 3) / 4)) hctrEq, trivial, trivial, ?_⟩
  rw [hpg, hpgLen]
  set pass := (active && hdrOk && decide (((pGroups prm T₂ (cl₂.map toZClaim)).map fun x => x.2.length).sum = nClaims) &&
    decide ((pGroups prm T₂ (cl₂.map toZClaim)).length = nGroups)) &&
    openingAuditOk ((List.range nClaims).map fun k => challengeFp2Of (v (base + k)))
      ((List.range rows).map fun k => challengeFp2Of (v (base + nClaims + k))) g.rows g.prox
  cases hp : pass with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte]
    have hgn2 : (pGroups prm T₂ (cl₂.map toZClaim)).length = nGroups := by
      have hp' := hp; unfold pass at hp'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'; exact hp'.1.2
    have hgn1 : (pGroups prm T₁ (cl₁.map toZClaim)).length = nGroups := hpgLen.trans hgn2
    set pos := idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map (fun k => v (base + nClaims + rows + nGroups + 1 + k)))
    have hposLen : pos.length = prm.nQ := by
      rw [idxOf_length]; simp; omega
    have hmk : ∀ (T : Table) (tr : MerkleLevels depth) (cl : List Exec.Block.ZClaim),
        (pGroups prm T (cl.map toZClaim)).length = nGroups →
        (∀ j < prm.nn, (T.cols j).length = rows ∧ ∀ w ∈ T.cols j, w.v < P64) →
        OpenZkShape d nGroups rows
          ⟨(groupRhosAux rows (pGroups prm T (cl.map toZClaim)) ((List.range nClaims).map fun k => challengeFp2Of (v (base + k)))).map
            (fun rho => combVec (prm.n + prm.qPad) rho T.rows),
           combVec (prm.n + prm.qPad) ((List.range rows).map fun k => challengeFp2Of (v (base + nClaims + k))) T.rows,
           pos.map (fun j => ofOCol (j, T.cols j, T.salts j, tr.pathD j))⟩ pos := by
      intro T tr cl hgl hTc
      refine ⟨by rw [List.length_map, groupRhosAux_length, hgl], ?_, by rw [combVec_length, hdVec],
        by rw [List.length_map, hposLen, hdChk], by rw [List.map_map]; exact List.map_id' _, fun c hc => ?_⟩
      · intro vec hvec
        obtain ⟨rho, _, rfl⟩ := List.mem_map.mp hvec
        rw [combVec_length, hdVec]
      · obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hc
        have hj2 : j < 2 ^ depth := idxOf_lt_pow depth prm.nQ _ j (by dsimp only [pos] at hjMem; rwa [← hnn])
        have hjLt : j < prm.nn := hnn.symm ▸ hj2
        exact ⟨by rw [hdEnc]; exact hjLt, (hTc j hjLt).1, by rw [hdPath]; exact merkleLevels_pathD_length tr j hj2, (hTc j hjLt).2⟩
    exact ⟨hmk T₁ tree₁ cl₁ hgn1 hTcols₁, hmk T₂ tree₂ cl₂ hgn2 hTcols₂⟩

private theorem openingAuditFixedProg_res_false {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom) (T : Table) (tree : MerkleLevels depth)
    (hdrOk : Bool) (cl : List Exec.Block.ZClaim) (t : Tr) (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((openingAuditFixedProg Lq hL20 key prm depth nClaims rows nGroups g T tree false hdrOk cl t).res H v base).1 = none := by
  unfold openingAuditFixedProg
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen Lq (by omega) key nClaims t)]
  rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen Lq (by omega) key rows _)]
  rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen Lq hL20 key nGroups _ _)]
  rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen Lq hL20 key _ _ _ _)]
  rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
    (trSqueezeVecKeyed_ptLen Lq (by omega) key ((prm.nQ + 3) / 4) _)]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, PProg.res]

theorem openMAHFixedProg_res_shape {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (g : Geom)
    (hnn : prm.nn = 2 ^ depth) (hnQ : 0 < prm.nQ)
    (hMvec : g.maskVec = 2 * mMsg) (hMchk : g.maskChecks = mQ) (hMpath : g.maskPath = 12) (hMrows : g.mRows = 2 * S + 4)
    (hAvec : g.blk.vec = prm.n + prm.qPad) (hAchk : g.blk.checks = prm.nQ)
    (hAenc : g.blk.encCols = prm.nn) (hApath : g.blk.path = depth)
    (M₁ M₂ : MTable) (TA₁ TA₂ TH₁ TH₂ : Table)
    (hTArows : TA₁.rows.length = rowsA ∧ TA₂.rows.length = rowsA)
    (hTHrows : TH₁.rows.length = rowsH ∧ TH₂.rows.length = rowsH)
    (hTAc₁ : ∀ j < prm.nn, (TA₁.cols j).length = rowsA ∧ ∀ w ∈ TA₁.cols j, w.v < P64)
    (hTAc₂ : ∀ j < prm.nn, (TA₂.cols j).length = rowsA ∧ ∀ w ∈ TA₂.cols j, w.v < P64)
    (hTHc₁ : ∀ j < prm.nn, (TH₁.cols j).length = rowsH ∧ ∀ w ∈ TH₁.cols j, w.v < P64)
    (hTHc₂ : ∀ j < prm.nn, (TH₂.cols j).length = rowsH ∧ ∀ w ∈ TH₂.cols j, w.v < P64)
    (treeM₁ treeM₂ : MerkleLevels 12) (treeA₁ treeA₂ treeH₁ treeH₂ : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool)
    {st₁ st₂ : SlotCursor} (hst : CursorShapeEq st₁ st₂)
    (H : QB Lq → Dig) (v : ℕ → Dig) (base : ℕ) :
    let r₁ := (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₁ TA₁ TH₁ treeM₁ treeA₁ treeH₁ nF outStage logup active st₁).res H v base
    let r₂ := (openMAHFixedProg Lq hL20 U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M₂ TA₂ TH₂ treeM₂ treeA₂ treeH₂ nF outStage logup active st₂).res H v base
    let bA := base + zkBMaskFixedLen S
    let bH := bA + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ
    let posM := idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)))
    let posA := idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map (fun k => v (bA + nClaimsA + rowsA + nGroupsA + 1 + k)))
    let posH := idxOf prm.nn prm.nQ ((List.range ((prm.nQ + 3) / 4)).map (fun k => v (bH + nClaimsH + rowsH + nGroupsH + 1 + k)))
    r₁.2.counter = r₂.2.counter ∧ r₁.2.key = JTrTag.stage.key ∧ r₂.2.key = JTrTag.stage.key ∧
    match r₁.1, r₂.1 with
    | none, none => True
    | some o₁, some o₂ =>
        MaskOpenShape g o₁.maskProof posM ∧ MaskOpenShape g o₂.maskProof posM ∧
        OpenZkShape g.blk nGroupsA rowsA o₁.aProof posA ∧ OpenZkShape g.blk nGroupsA rowsA o₂.aProof posA ∧
        OpenZkShape g.blk nGroupsH rowsH o₁.hProof posH ∧ OpenZkShape g.blk nGroupsH rowsH o₂.hProof posH ∧
        o₁.afterH.counter = o₂.afterH.counter ∧ o₁.afterH.key = JTrTag.stage.key ∧ o₂.afterH.key = JTrTag.stage.key
    | _, _ => False := by
  have hmOkEq : (active && decide ((st₁.acc.fs ++ st₁.acc.hostFs).length = nF)) =
      (active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) := by
    simp only [List.length_append, hst.acc.fs, hst.acc.hostFs]
  have haOkEq : ((active && decide ((st₁.acc.fs ++ st₁.acc.hostFs).length = nF)) && !(outStage && !st₁.acc.claims.out.isEmpty)) =
      ((active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) && !(outStage && !st₂.acc.claims.out.isEmpty)) := by
    rw [hmOkEq, zclaimShapeEq_isEmpty hst.acc.claims.out]
  have hPartsA : st₁.acc.claims.a.map Exec.Block.ZClaim.parts = st₂.acc.claims.a.map Exec.Block.ZClaim.parts :=
    zclaimShapeEq_map_parts hst.acc.claims.a
  have hPartsH : (st₁.acc.claims.h ++ [logup]).map Exec.Block.ZClaim.parts =
      (st₂.acc.claims.h ++ [logup]).map Exec.Block.ZClaim.parts := by
    simp only [List.map_append, zclaimShapeEq_map_parts hst.acc.claims.h]
  have hHdrA := openingHdrOk_of_parts gA prm.logCols hPartsA
  have hHdrH := openingHdrOk_of_parts gH prm.logCols hPartsH
  unfold openMAHFixedProg
  rw [PProg.res_andThen H v _ _ (zkBMaskFixedLen S) base (zkBMaskFixedProg_ptLen Lq hL20 _ U hbij _ M₁ S treeM₁ _ st₁.tr)]
  rw [PProg.res_andThen H v _ _ (zkBMaskFixedLen S) base (zkBMaskFixedProg_ptLen Lq hL20 _ U hbij _ M₂ S treeM₂ _ st₂.tr)]
  rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) (base + zkBMaskFixedLen S)
    (openingAuditFixedProg_ptLen Lq hL20 _ prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) (base + zkBMaskFixedLen S)
    (openingAuditFixedProg_ptLen Lq hL20 _ prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ)
    (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ)
    (openingAuditFixedProg_ptLen Lq hL20 _ prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH₁ _ _ _ _)]
  rw [PProg.res_andThen H v _ _ (openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ)
    (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ)
    (openingAuditFixedProg_ptLen Lq hL20 _ prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH₂ _ _ _ _)]
  dsimp only [PProg.res]
  have hM1 := zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key U hbij g S hMvec hMchk hMpath hMrows
    (active && decide ((st₁.acc.fs ++ st₁.acc.hostFs).length = nF)) M₁ treeM₁ (st₁.acc.fs ++ st₁.acc.hostFs) st₁.tr H v base
  have hM2 := zkBMaskFixedProg_res_shape hL20 JTrTag.stage.key U hbij g S hMvec hMchk hMpath hMrows
    (active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) M₂ treeM₂ (st₂.acc.fs ++ st₂.acc.hostFs) st₂.tr H v base
  set rM₁ := (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st₁.acc.fs ++ st₁.acc.hostFs).length = nF)) M₁ S treeM₁ (st₁.acc.fs ++ st₁.acc.hostFs) st₁.tr).res H v base
  set rM₂ := (zkBMaskFixedProg Lq hL20 JTrTag.stage.key U hbij
    (active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) M₂ S treeM₂ (st₂.acc.fs ++ st₂.acc.hostFs) st₂.tr).res H v base
  have hMctr : rM₁.2.counter = rM₂.2.counter := by
    rw [hM1.1, hM2.1, hst.ctr]
  rw [haOkEq, hHdrA]
  have hA := openingAuditFixedProg_res_shape hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA g.blk
    hnn hnQ hAvec hAchk hAenc hApath TA₁ TA₂ hTArows hTAc₁ hTAc₂ treeA₁ treeA₂
    ((active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) && !(outStage && !st₂.acc.claims.out.isEmpty))
    (openingHdrOk gA prm.logCols st₂.acc.claims.a) hPartsA rM₁.2 rM₂.2 hMctr H v (base + zkBMaskFixedLen S)
  set rA₁ := (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₁ treeA₁ _ _ _ rM₁.2).res H v (base + zkBMaskFixedLen S)
  set rA₂ := (openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ _ _ _ rM₂.2).res H v (base + zkBMaskFixedLen S)
  have hrAIsSome : rA₁.1.isSome = rA₂.1.isSome := by
    have ha := hA.2.2.2
    cases h1 : rA₁.1 <;> cases h2 : rA₂.1 <;> simp [h1, h2] at ha ⊢
  rw [hrAIsSome, hHdrH]
  have hH := openingAuditFixedProg_res_shape hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH g.blk
    hnn hnQ hAvec hAchk hAenc hApath TH₁ TH₂ hTHrows hTHc₁ hTHc₂ treeH₁ treeH₂
    rA₂.1.isSome (openingHdrOk gH prm.logCols (st₂.acc.claims.h ++ [logup])) hPartsH rA₁.2 rA₂.2 hA.1
    H v (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ)
  refine ⟨hH.1, hH.2.1, hH.2.2.1, ?_⟩
  have ha := hA.2.2.2
  have hh := hH.2.2.2
  cases h1 : rA₁.1 <;> cases h2 : rA₂.1
  · trivial
  · rw [h1, h2] at ha; exact False.elim ha
  · rw [h1, h2] at ha; exact False.elim ha
  · rename_i oA₁ oA₂
    rw [h1, h2] at ha
    rw [h2] at hH hh
    cases h3 : ((openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₁ treeH₁ _ _ _ rA₁.2).res H v _).1 <;>
      cases h4 : ((openingAuditFixedProg Lq hL20 JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH₂ treeH₂ _ _ _ rA₂.2).res H v _).1
    · trivial
    · rw [h3, h4] at hh; exact False.elim hh
    · rw [h3, h4] at hh; exact False.elim hh
    · rename_i oH₁ oH₂
      rw [h3, h4] at hh
      have hmOkTrue : (active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF)) = true := by
        cases hm : (active && decide ((st₂.acc.fs ++ st₂.acc.hostFs).length = nF))
        · exfalso
          have hfalse : rA₂.1 = none := by
            dsimp only [rA₂]
            rw [hm, Bool.false_and]
            exact openingAuditFixedProg_res_false hL20 JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA₂ treeA₂ _ _ _ H v _
          rw [hfalse] at h2; cases h2
        · rfl
      exact ⟨hM1.2.2.2 (hmOkEq.trans hmOkTrue), hM2.2.2.2 hmOkTrue, ha.1, ha.2, hh.1, hh.2, hH.1, hH.2.1, hH.2.2.1⟩

end StagePrims

/-! ## 3. Non-Vacuity Witness -/

section NonVac

private def stageShapeFixtureOk : Bool :=
  let spGood : SlotProof := ⟨Fp2.zero, List.replicate 3 (List.replicate 4 Fp2.zero), List.replicate 2 Fp2.zero⟩
  let spBad : SlotProof := ⟨Fp2.zero, List.replicate 2 (List.replicate 4 Fp2.zero), List.replicate 2 Fp2.zero⟩
  let checkShape (spec : (ℕ × ℕ × ℕ) × ℕ) (p : SlotProof) : Bool :=
    decide (p.rounds.length = spec.1.1 + spec.1.2.1) &&
      p.rounds.all (fun r => decide (r.length = spec.1.2.2 + 1)) &&
      decide (p.terms.length = spec.2)
  checkShape ((2, 1, 3), 2) spGood && !checkShape ((2, 1, 3), 2) spBad &&
    canon Fp2.zero && !canon ⟨⟨P64⟩, Fp.zero⟩

private theorem stageShapeFixtureOk_eq : stageShapeFixtureOk = true := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises b := b = true
  honestAccepts b :=
    b = stageShapeFixtureOk ∧
    AccShapeEq {} {} ∧
    (∀ t : Tab, TabShapeEq t t) ∧
    (∀ x : Fp2, canon x = true ↔ x.Canon)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨true, rfl, stageShapeFixtureOk_eq.symm, accShapeEq_empty, tabShapeEq_refl, canon_iff_fp2Canon⟩

end NonVac

end ZK60.Lib.SegmentRun.JPrivacy.B1StageShape
