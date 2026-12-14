/-
Order b2 of the J8 lane record (FINDING 12 ruling (a)): **IN-C writer totality at any leaf rule** (twins of
`InEncodeTotal.encodeInstalledJIn_total` and `InEncodeHonest.inc_validate_ok` / `inc_encode_ok`).

1. `writeGroups_cons_okR`: one retained group written by `LeafRuleRun.writeGroupsR lr`
   (`InTreeRJ.groupPack_totalR`), at most four bytes longer than its clear words and native columns.
2. **`encodeInstalledJInR_total`**: the rule-`lr` IN-C writer `LeafRuleRun.encodeInstalledJInR lr` succeeds on a
   segment passing its own shape check whose four retained openings are consistent leaf-rule trees' columns
   (`InTreeRJ.GroupRetainedR`), with a canonical close and a `u64` column count.
3. `inc_validate_okR`: the writer's shape check passes on what `OwnedEndpoints.inc` returns at the leaf-rule openers
   (`LeafRuleProver.endpointFromR lr`, `tokenFromR lr`); the openings' laws are `OpenerLawsRJ.maskFromR_laws` /
   `pcsFromR_laws`, their group counts fixed by the producer's own `checkOpening` and token checks (code checks).
4. **`inc_encode_okR`**: the rule-`lr` IN-C writer accepts what the rule-`lr` IN-C producer writes. Premises: DATA on
   the witness tables (`TableOk`, row counts) and PUBLIC instance facts (`DimOf`, `lay.logN = pub.lt`, `u64` column
   count, `GroupBoundsOk`); none is about a proof object. No honest opening goes through `checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule the installed IN-C geometry passes the writer's geometry
gate; failure control: a geometry at index `1` is refused by the rule-`lr` writer for every segment.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.InTreeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest
import ZK60Formal.Lib.SegmentRun.JHonest.InEncodeTotal

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InEncodeRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (endpointFromR tokenFromR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (writeGroupsR encodeInstalledJInR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (native_length_eqR)
open ZK60.Lib.SegmentRun.JHonest.InTreeRJ (GroupRetainedR groupPack_totalR groupRetained_maskFromR
  groupRetained_pcsFromR)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.InEncodeHonest (validate_inc_of GroupBoundsOk)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal
open private liftLocal_ok ownedIncSlots_length hidingShape_congr checkTokenEp_single
  from ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest

variable (lr : LeafRule)

/-! ## 1. One retained group -/

private theorem jTake_app (n : ℕ) (l r : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n (l ++ r) = .ok (l, r) := by
  subst h
  unfold ZK60.J.Run.jTake
  rw [ite_eq_left (by simp), List.take_left' rfl, List.drop_left' rfl]

private theorem flatMap_len_const {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      flatMap_len_const f k xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]
    ring

theorem writeGroups_nilR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (raw : List UInt8) :
    writeGroupsR lr H tag g [] raw = .ok ([], raw) := by
  unfold writeGroupsR
  rfl

/-- **One retained group written at rule `lr`.** -/
theorem writeGroups_cons_okR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (ids : List ℕ)
    (clear : List UInt8) (cols : List Column) (tail out trailer : List UInt8)
    (hG : GroupRetainedR lr H tag g i cols)
    (hClr : ∀ d, InWire.groupAt g i = some d → clear.length = d.clear)
    (hRest : writeGroupsR lr H tag g ids tail = .ok (out, trailer)) :
    ∃ packed, packed.length ≤ clear.length + (cols.flatMap encColumn).length + 4 ∧
      writeGroupsR lr H tag g (i :: ids) (clear ++ (cols.flatMap encColumn ++ tail)) = .ok (packed ++ out, trailer) := by
  obtain ⟨d, lim, T, positions, hgi, hb, hb32, hlen, hB, rfl⟩ := hG
  have hc := hClr d hgi
  have hLim' : OutWire.jOutColumnsLimit d.columns.count d.columns.rows d.columns.depth = .ok lim := hb
  have hLimEq := (jOutColumnsLimit_val _ _ _ lim hLim').2
  have hNat : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eqR T positions hB, hlen, hLimEq]
  obtain ⟨compact, hcl, hpack⟩ := groupPack_totalR lr H tag d lim hb hb32 T positions hlen hB clear hc
  refine ⟨clear ++ leBytes 4 compact.length ++ compact, ?_, ?_⟩
  · simp only [List.length_append, leBytes_length]
    omega
  · unfold writeGroupsR
    rw [hgi]
    dsimp only [Bind.bind, Except.bind]
    rw [hb]
    dsimp only
    rw [← List.append_assoc, jTake_app (d.clear + lim) (clear ++ (positions.map T.colOf).flatMap encColumn) tail
      (by rw [List.length_append, hc, hNat])]
    dsimp only
    rw [hpack]
    dsimp only
    rw [hRest]
    rfl

/-! ## 2. The rule-`lr` IN-C writer -/

private theorem maskClear_len (g : Geom) (m : Block.MaskOpening) (hq : m.q.length = g.maskVec)
    (hp : m.prox.length = g.maskVec) : (encFp2s m.q ++ encFp2s m.prox).length = 2 * g.maskVec * 16 := by
  rw [List.length_append, HonestShield.encFp2s_length, HonestShield.encFp2s_length, hq, hp]
  ring

private theorem hidingClear_len (d : Dim) (groups : ℕ) (o : Block.OpeningZk) (hg : o.groupVecs.length = groups)
    (hv : ∀ v ∈ o.groupVecs, v.length = d.vec) (hp : o.proxVec.length = d.vec) :
    (o.groupVecs.flatMap encFp2s ++ encFp2s o.proxVec).length = (groups + 1) * d.vec * 16 := by
  rw [List.length_append, flatMap_len_const encFp2s (d.vec * 16) o.groupVecs
      (fun v hv' => by rw [HonestShield.encFp2s_length, hv v hv']),
    HonestShield.encFp2s_length, hp, hg]
  ring

private theorem jTake_full (n : ℕ) (l : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n l = .ok (l, []) := by
  have := jTake_app n l [] h
  rwa [List.append_nil] at this

private theorem dig_len (x : Dig) : x.toList.length = 32 := x.2

/-- **The rule-`lr` IN-C writer succeeds** on a segment that passes its own shape check and whose four retained
openings are consistent leaf-rule trees' columns (canonical close, `u64` column count). -/
theorem encodeInstalledJInR_total (H : HIn → Dig) (tag : MTag) (g : StageGeom) (seg : StageSeg)
    (root binding start endTag : Dig)
    (hgeo : InWire.jInWireGeomOk g = true)
    (hval : InWire.validateStageWireShape g seg = .ok ())
    (hCanon : ∀ o ∈ seg.closes, HidingCanon o)
    (hEnc : ∀ c ∈ g.closes, c.1.encCols ≤ 2 ^ 64)
    (hM : GroupRetainedR lr H tag g 0 seg.core.maskOpen.columns)
    (hA : GroupRetainedR lr H tag g 1 seg.core.aOpen.columns)
    (hH : GroupRetainedR lr H tag g 2 seg.core.hOpen.columns)
    (hT : ∀ oT, seg.closes = [oT] → GroupRetainedR lr H tag g 3 oT.columns) :
    ∃ bytes, encodeInstalledJInR lr H tag g seg root binding start endTag = .ok bytes := by
  have hg := hgeo
  unfold InWire.jInWireGeomOk at hg
  simp only [decide_eq_true_eq] at hg
  obtain ⟨-, -, hMag, hB, hCl1⟩ := hg
  obtain ⟨hgt, hsh, hcl, hbr⟩ := WriterShape.validate_shape g seg hval
  obtain ⟨bR, core, closes⟩ := seg
  dsimp only at hsh hcl hbr hCanon hM hA hH hT
  rw [hB] at hbr
  have hbR : bR = none := Option.not_isSome_iff_eq_none.mp (by simp [hbr])
  subst hbR
  obtain ⟨⟨dC, kC, rC⟩, hgc⟩ : ∃ c, g.closes = [c] := by
    match h : g.closes, hCl1 with
    | [c], _ => exact ⟨c, rfl⟩
  rw [hgc] at hcl
  obtain ⟨oT, os, hoT, hos, rfl⟩ := List.forall₂_cons_left_iff.mp hcl
  rw [List.forall₂_nil_left_iff] at hos
  subst hos
  have hTg := hT oT rfl
  have hCloseOk : List.Forall₂ CloseOk g.closes [oT] := by
    rw [hgc]
    exact List.Forall₂.cons ⟨hCanon oT List.mem_cons_self, hoT, hEnc (dC, kC, rC) (by rw [hgc]; exact List.mem_cons_self)⟩
      List.Forall₂.nil
  have hmag : g.magic.length = 8 := by rw [hMag]; rfl
  have hPL := HonestShield.encStage_length g hgt hmag binding start ⟨none, core, [oT]⟩ endTag hsh (by rw [hB]; rfl)
    hCloseOk
  have hSlotsLen := HonestShield.encSlots_length g.g hgt core hsh
  obtain ⟨hsl, -, hmq, hmp, -, -, hAH, haG, hhG, -, -⟩ := hsh
  obtain ⟨haP, haV, -, -⟩ := hAH core.aOpen (by simp)
  obtain ⟨hhP, hhV, -, -⟩ := hAH core.hOpen (by simp)
  obtain ⟨htG, htV, htP, -, -⟩ := hoT
  have hC0 : ∀ d, InWire.groupAt g 0 = some d → (encFp2s core.maskOpen.q ++ encFp2s core.maskOpen.prox).length = d.clear :=
    fun d hd => by
      cases Option.some.inj hd.symm
      exact maskClear_len g.g core.maskOpen hmq hmp
  have hC1 : ∀ d, InWire.groupAt g 1 = some d →
      (core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s core.aOpen.proxVec).length = d.clear :=
    fun d hd => by
      cases Option.some.inj hd.symm
      exact hidingClear_len g.g.blk g.g.aGroups core.aOpen haG haV haP
  have hC2 : ∀ d, InWire.groupAt g 2 = some d →
      (core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s core.hOpen.proxVec).length = d.clear :=
    fun d hd => by
      cases Option.some.inj hd.symm
      exact hidingClear_len g.g.blk g.g.hGroups core.hOpen hhG hhV hhP
  have hC3 : ∀ d, InWire.groupAt g 3 = some d →
      (oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec).length = d.clear :=
    fun d hd => by
      have hd' : InWire.groupAt g 3 = some ⟨(kC + 1) * dC.vec * 16, ⟨dC.checks, rC, dC.path⟩⟩ := by
        unfold InWire.groupAt
        rw [hgc]
        rfl
      rw [hd'] at hd
      cases Option.some.inj hd
      exact hidingClear_len dC kC oT htG htV htP
  obtain ⟨p3, hp3, hw3⟩ := writeGroups_cons_okR lr H tag g 3 [] _ oT.columns endTag.toList [] endTag.toList hTg hC3
    (writeGroups_nilR lr H tag g endTag.toList)
  obtain ⟨p2, hp2, hw2⟩ := writeGroups_cons_okR lr H tag g 2 [3] _ core.hOpen.columns _ _ _ hH hC2 hw3
  obtain ⟨p1, hp1, hw1⟩ := writeGroups_cons_okR lr H tag g 1 [2, 3] _ core.aOpen.columns _ _ _ hA hC1 hw2
  obtain ⟨p0, hp0, hw0⟩ := writeGroups_cons_okR lr H tag g 0 [1, 2, 3] _ core.maskOpen.columns _ _ _ hM hC0 hw1
  set hdr : List UInt8 := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
    (le64 (UInt64.ofNat g.index) ++ start.toList))) with hhdr
  set body : List UInt8 := core.aRoot.toList ++ (core.hRoot.toList ++ (core.maskRoot.toList ++
    core.slots.flatMap encSlot)) with hbody
  set rest : List UInt8 := (encFp2s core.maskOpen.q ++ encFp2s core.maskOpen.prox) ++
    (core.maskOpen.columns.flatMap encColumn ++
    ((core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s core.aOpen.proxVec) ++ (core.aOpen.columns.flatMap encColumn ++
    ((core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s core.hOpen.proxVec) ++ (core.hOpen.columns.flatMap encColumn ++
    ((oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec) ++ (oT.columns.flatMap encColumn ++ endTag.toList)))))))
    with hrest
  have hPlain : encStage g binding start ⟨none, core, [oT]⟩ endTag = hdr ++ (body ++ rest) := by
    simp only [hhdr, hbody, hrest, encStage, encCore, encMask, encHiding, encOpt, List.flatMap_cons,
      List.flatMap_nil, List.append_assoc, List.append_nil, List.nil_append]
  have hHdrLen : hdr.length = ZK60.J.Blk.runHeader := by
    simp only [hhdr, List.length_append, hmag, dig_len, le64_length]
    rfl
  have hBodyLen : body.length = InWire.jInWirePrefix g - ZK60.J.Blk.runHeader := by
    simp only [hbody, List.length_append, dig_len, hSlotsLen, InWire.jInWirePrefix]
    omega
  rw [hPlain] at hPL
  refine ⟨InWire.inEnvelope hdr body (p0 ++ (p1 ++ (p2 ++ (p3 ++ [])))) endTag.toList root, ?_⟩
  unfold encodeInstalledJInR
  rw [hgeo, ite_eq_right (by decide), hval]
  dsimp only [Bind.bind, Except.bind]
  rw [hPlain, ite_eq_right (not_not.mpr hPL), jTake_app _ hdr _ hHdrLen]
  dsimp only
  rw [jTake_app _ body _ hBodyLen]
  dsimp only
  rw [hw0]
  dsimp only
  rw [jTake_full 32 endTag.toList (dig_len endTag)]
  dsimp only
  have hLen : ¬ ((!([] : List UInt8).isEmpty || decide (InWire.jInWireLimit g <
      (InWire.inEnvelope hdr body (p0 ++ (p1 ++ (p2 ++ (p3 ++ [])))) endTag.toList root).length)) = true) := by
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, decide_eq_true_eq, not_lt]
    unfold InWire.jInWireLimit InWire.inEnvelope
    simp only [hrest, List.length_append, List.length_nil, dig_len] at hPL hp0 hp1 hp2 hp3 ⊢
    omega
  rw [ite_eq_right hLen]
  rfl

/-! ## 3. The rule-`lr` producer's output -/

/-- **The writer's shape check passes on `inc`'s output at the leaf-rule openers.** -/
theorem inc_validate_okR {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hTrows : tok.rows.length = V.geo.epRows)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed) (hlogN : V.lay.logN = V.pub.lt)
    (hw : OwnedEndpoints.inc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (tokenFromR lr H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    InWire.validateStageWireShape (InWire.jInStageGeom V) seg = .ok () ∧ (∀ o ∈ seg.closes, HidingCanon o) := by
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hnat, read, hread, opened, ho, u, htok, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hown := liftLocal_ok _ _ _ hp
    have hsl := ownedIncSlots_length H V _ D _ _ _ _ slots written hown
    have hshape := SlotWireShape.jStSlotsLoop_shape H _ _ _ _ _ _ slots _ 0 _ _ _ native hnat
    obtain ⟨hfs, hm, hcA, ha, hcH, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨-, ⟨mq, mp, mc, mcols⟩, -, -⟩ := OpenerLawsRJ.maskFromR_laws lr H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨hed', heq⟩ := hed
    obtain ⟨-, aS, -, -⟩ := OpenerLawsRJ.pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk)
      V.blk hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
    obtain ⟨-, hS, -, -⟩ := OpenerLawsRJ.pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk)
      V.blk hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
    obtain ⟨tC, tS, -, -⟩ := OpenerLawsRJ.pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.epLogN V.ed)
      V.ed hed' heq tok hT.1 hT.2 _ _ _ _ hClose
    have gA := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcA
    have gH := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcH
    obtain ⟨cT, hcT⟩ := checkTokenEp_single H _ _ _ _ () htok
    refine ⟨validate_inc_of V _ close hsl ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro i p hp
      have h0 := hshape i p hp
      simp only [Nat.zero_add] at h0
      exact h0
    · exact ⟨mq, mp, mc, mcols⟩
    · refine hidingShape_congr aS ?_ hArows
      have := gA tb.a.rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr hS ?_ (hHrows _)
      have := gH (tb.h (jIncSlotHead H V (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots entered.transcript).draws).rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr tS ?_ hTrows
      rw [hcT]
      exact HonestShield.groupZclaims_length_singleton _ _ _
    · intro o ho'
      simp only [List.mem_singleton] at ho'
      rw [ho']
      exact tC

/-- **The rule-`lr` IN-C writer accepts what the rule-`lr` IN-C producer writes.** Premises: DATA on the witness
tables and PUBLIC instance facts only. -/
theorem inc_encode_okR {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : IncV) (tb : OpeningBackends.StageTables) (tok : Table)
    (D : (ch : List Fp2) → (s : ℕ) → Fp2 →
      ZK60.HonestClassify.SlotData (atLog (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN s)))
    (epRoot : Dig) (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census)
    (ending : Tr) (root binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch)) (hT : TableOk tok)
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hTrows : tok.rows.length = V.geo.epRows)
    (hblk : DimOf V.pub.lt V.blk) (hed : DimOf V.pub.epLogN V.ed) (hlogN : V.lay.logN = V.pub.lt)
    (hedc : V.ed.encCols ≤ 2 ^ 64) (hBounds : GroupBoundsOk V)
    (hw : OwnedEndpoints.inc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D epRoot (tokenFromR lr H tag V tok) entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, encodeInstalledJInR lr H tag (InWire.jInStageGeom V) seg root binding start endTag = .ok bytes := by
  obtain ⟨hval, hCanon⟩ := inc_validate_okR lr H tag U hbij V tb tok D epRoot entered seg pairs c ending hA hH hT
    hArows hHrows hTrows hblk hed hlogN hw
  unfold OwnedEndpoints.inc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, -, native, -, read, -, opened, ho, u, -, close, hClose, afterToken, _, hw⟩ := hw
  cases u
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    have hg0 : InWire.groupAt (InWire.jInStageGeom V) 0 =
        some ⟨2 * Block.W16R2.maskVec * 16, ⟨Block.W16R2.maskQ, 2 * V.lay.ns + 4, Block.W16R2.maskPath⟩⟩ := rfl
    have hg1 : InWire.groupAt (InWire.jInStageGeom V) 1 =
        some ⟨(incAGroups + 1) * V.blk.vec * 16, ⟨V.blk.checks, V.lay.aRows, V.blk.path⟩⟩ := rfl
    have hg2 : InWire.groupAt (InWire.jInStageGeom V) 2 =
        some ⟨(incHGroups + 1) * V.blk.vec * 16, ⟨V.blk.checks, V.lay.hRows, V.blk.path⟩⟩ := rfl
    have hg3 : InWire.groupAt (InWire.jInStageGeom V) 3 =
        some ⟨(1 + 1) * V.ed.vec * 16, ⟨V.ed.checks, V.geo.epRows, V.ed.path⟩⟩ := rfl
    obtain ⟨l0, hb0, hb0'⟩ := hBounds 0 _ hg0
    obtain ⟨l1, hb1, hb1'⟩ := hBounds 1 _ hg1
    obtain ⟨l2, hb2, hb2'⟩ := hBounds 2 _ hg2
    obtain ⟨l3, hb3, hb3'⟩ := hBounds 3 _ hg3
    have gM := groupRetained_maskFromR lr H tag U hbij (InWire.jInStageGeom V) 0 _ l0 V.lay.ns tb.m _ _ _ _
      hg0 hb0 hb0' rfl rfl rfl hm
    have gA := groupRetained_pcsFromR lr H tag (InWire.jInStageGeom V) 1 _ l1 _ tb.a _ _ _ _
      hA.1 (fun j => (hA.2 j).trans hArows) hg1 hb1 hb1' rfl rfl ha
    have gH := groupRetained_pcsFromR lr H tag (InWire.jInStageGeom V) 2 _ l2 _ _ _ _ _ _
      (hH _).1 (fun j => ((hH _).2 j).trans (hHrows _)) hg2 hb2 hb2' rfl rfl hh
    have gT := groupRetained_pcsFromR lr H tag (InWire.jInStageGeom V) 3 _ l3 _ tok _ _ _ _
      hT.1 (fun j => (hT.2 j).trans hTrows) hg3 hb3 hb3' rfl rfl hClose
    refine encodeInstalledJInR_total lr H tag (InWire.jInStageGeom V) _ root binding start endTag
      (InWire.jInStageGeom_ok V) hval hCanon ?_ gM gA gH ?_
    · intro x hx
      simp only [InWire.jInStageGeom, List.mem_singleton] at hx
      rw [hx]
      exact hedc
    · intro oT hoT
      cases (List.cons.inj hoT).1
      exact gT

/-! ## Non-vacuity -/

/-- A geometry at index `1` (the installed IN-C geometry sits at index `0`). -/
def fxBadGeom : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [(⟨1, 1, 1, 0⟩, 1, 1)], ZK60.J.segments, 1⟩

/-- Non-vacuity. Fixture: a geometry; premise: it is `fxBadGeom`; conclusion: at every rule and IN-C record the
installed IN-C geometry passes the writer's geometry gate, and (failure control) the rule-`lr` writer refuses the
fixture geometry for every segment, oracle, tag and digests. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := StageGeom
  premises g := g = fxBadGeom
  honestAccepts g := (∀ V : IncV, InWire.jInWireGeomOk (InWire.jInStageGeom V) = true) ∧
    InWire.jInWireGeomOk g = false ∧
    ∀ (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (seg : StageSeg) (root binding start endTag : Dig),
      encodeInstalledJInR lr H tag g seg root binding start endTag =
        .error "joint endpoint geometry does not match installed stage"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hbad : InWire.jInWireGeomOk fxBadGeom = false := by decide
  refine ⟨fxBadGeom, rfl, InWire.jInStageGeom_ok, hbad, fun lr H tag seg root binding start endTag => ?_⟩
  unfold encodeInstalledJInR
  rw [hbad]
  rfl

end ZK60.Lib.SegmentRun.JHonest.InEncodeRJ
