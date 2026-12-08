/-
Order b4 (g) of the J8 lane record (FINDING 12 ruling (a)): **OUT-C writer totality at any leaf rule** (twins of
`OutValidateHonest.outc_validate_ok`, `PackTotal.packOut_total`, `OutEncodeHonest.encodeInstalledJOut_total`,
`OutRetainedHonest.outc_encode_ok` / `outc_encode_ok_attached`).

1. `outc_validate_okR`: the writer's shape check passes on what `OwnedEndpoints.outc` returns at the leaf-rule openers
   (`LeafRuleProver.endpointFromR lr`); the openings' laws are `OpenerLawsRJ.maskFromR_laws` / `pcsFromR_laws`, their
   group counts fixed by the producer's own `checkOpening` calls (code checks on the producer's side).
2. `packOutR_total`: the rule-`lr` OUT-C group writer `LeafRuleProver.packOutR lr` succeeds on the clear words followed
   by the native columns of a consistent leaf-rule tree (`TowerPackR2.pack_totalR`, `FrontierRJ.nativeRootR_encColumn`).
3. `OutRetainedR`, **`encodeInstalledJOutR_total`**: the OUT-C writer at `packOutR lr` succeeds on a segment passing
   its own shape check whose three retained openings are consistent leaf-rule trees' columns, with attached bytes of
   the joint wire's length.
4. `outRetained_maskFromR`, `outRetained_pcsFromR`; **`outc_encode_okR`**: the OUT-C writer at `packOutR lr` accepts
   what the rule-`lr` OUT-C producer writes; `jointBytes_lengthR`, **`outc_encode_ok_attachedR`**: with the bytes the
   producer's own rule-`lr` joint tower returned (`QLAttach.produceJointTowerR_verified`).

Premises: DATA on the witness tables (`TableOk`, row counts) and PUBLIC instance facts (`DimOf`, `lay.logN = pub.lt`,
`OutBoundsOk`); none is about a proof object other than the producer's own outputs. No honest opening goes through
`checkOpening`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at every rule, a two-leaf table opened by `pcsFromR lr` at its own
leaf-rule root is a retained OUT-C `A` group; failure control: a group with no columns has no native bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OutRetainedHonest
import ZK60Formal.Lib.SegmentRun.JHonest.InTreeRJ
import ZK60Formal.Lib.SegmentRun.JHonest.FrontierRJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLAttach

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OutEncodeRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table MTable mTab)
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (JointGeo JointCfg jointWireLen decodeJoint SiteJ Role)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule colLeafR jointVerifyXR jointVerifyR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (endpointFromR packOutR nativeRootR maskFromR pcsFromR
  produceJointTowerR)
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier (Columns outColumns outClearLen)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR (ConsistentTreeR col_path_sibR foldPath_treeOfR native_length_eqR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (pack_totalR)
open ZK60.Lib.SegmentRun.JHonest.InTreeRJ (honestTreeR honestColR bOpenR_columns bMaskR_columns)
open ZK60.Lib.SegmentRun.JHonest.FrontierRJ (nativeRootR_encColumn)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.OutValidateHonest (validate_outc_of jOutcSlots_shape)
open ZK60.Lib.SegmentRun.JHonest.OutRetainedHonest (OutBoundsOk)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private liftLocal_eq_ok ownedOutcSlots_length from ZK60Formal.Lib.SegmentRun.JHonest.OutValidateHonest
open private hidingShape_congr from ZK60Formal.Lib.SegmentRun.JHonest.InEncodeHonest
open private nativeTake nativeTake_enc jOutColumnsLimit_depth from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier
open private jOutColumnsLimit_val from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

variable (lr : LeafRule)

/-! ## 1. The writer's shape check on the rule-`lr` producer's output -/

/-- **The OUT-C writer's own shape check passes on `outc`'s output at the leaf-rule openers.** -/
theorem outc_validate_okR {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt)
    (hw : OwnedEndpoints.outc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    InWire.validateStageWireShape (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) seg = .ok () := by
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, hp, native, hnat, read, hread, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    have hown := liftLocal_eq_ok _ _ _ hp
    have hsl := ownedOutcSlots_length H V _ D _ _ _ _ slots written hown
    have hshape := jOutcSlots_shape H V _ _ native hnat
    obtain ⟨hfs, hm, hcA, ha, hcH, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    obtain ⟨-, ⟨mq, mp, mc, mcols⟩, -, -⟩ := OpenerLawsRJ.maskFromR_laws lr H tag U hbij V.lay.ns tb.m _ _ _ _ hm
    obtain ⟨hbd, hbq⟩ := hblk
    obtain ⟨-, aS, -, -⟩ := OpenerLawsRJ.pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk)
      V.blk hbd hbq tb.a hA.1 hA.2 _ _ _ _ ha
    obtain ⟨-, hS, -, -⟩ := OpenerLawsRJ.pcsFromR_laws lr H tag (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk)
      V.blk hbd hbq _ (hH _).1 (hH _).2 _ _ _ _ hh
    have gA := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcA
    have gH := fun r => HonestShield.groupZclaims_length_of_checkOpeningExec H _ V.lay.logN r _ _ hcH
    refine validate_outc_of V _ hsl ?_ ⟨mq, mp, mc, mcols⟩ ?_ ?_
    · intro i p hp
      exact hshape i p hp
    · refine hidingShape_congr aS ?_ hArows
      have := gA tb.a.rows.length
      rw [hlogN] at this
      exact this
    · refine hidingShape_congr hS ?_ (hHrows _)
      have := gH (tb.h (jOutcSlotHead H V (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots entered.transcript).draws).rows.length
      rw [hlogN] at this
      exact this

/-! ## 2. The rule-`lr` OUT-C group writer on a consistent tree -/

/-- **`packOutR lr` is total on a consistent leaf-rule tree** (twin of `PackTotal.packOut_total`). -/
theorem packOutR_total {H : HIn → Dig} {tag : MTag} {g : StageGeom} {i : ℕ} {D : Columns} {lim : ℕ}
    (hd : outColumns g i = some D)
    (hLim : OutWire.jOutColumnsLimit D.count D.rows D.depth = .ok lim) (hLim32 : lim < 2 ^ 32)
    (T : ConsistentTreeR lr H tag D) (positions : List ℕ) (hLen : positions.length = D.count)
    (hB : ∀ j ∈ positions, j < 2 ^ D.depth)
    (clearBytes : List UInt8) (hClr : clearBytes.length = outClearLen g i) :
    ∃ compact, compact.length ≤ lim ∧
      packOutR lr H tag g i (clearBytes ++ (positions.map T.colOf).flatMap encColumn) =
        .ok (clearBytes ++ leBytes 4 compact.length ++ compact) := by
  have hd64 := jOutColumnsLimit_depth D.count D.rows D.depth lim hLim
  obtain ⟨hCountPos, hLimEq⟩ := jOutColumnsLimit_val D.count D.rows D.depth lim hLim
  have hNatLen : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eqR T positions hB, hLen, hLimEq]
  obtain ⟨compact, hPack, hCmpLe, -⟩ := pack_totalR T positions hLim hLen hB
  have hCmp32 : ¬ (2 ^ 32 ≤ compact.length) := by omega
  have hRoot : nativeRootR lr H tag D ((positions.map T.colOf).flatMap encColumn) = .ok (T.treeOf D.depth 0) := by
    cases positions with
    | nil => simp at hLen; omega
    | cons j0 rest =>
      have hj0 : j0 < 2 ^ D.depth := hB j0 (by simp)
      simp only [List.map_cons, List.flatMap_cons]
      have hpathLen : (T.colOf j0).path.length = D.depth := by
        rw [T.col_path j0 hj0, List.length_map, List.length_range]
      rw [nativeRootR_encColumn lr H tag D (T.colOf j0) (T.col_canon j0 hj0)
        (by rw [T.col_j j0 hj0]; exact hj0) hd64 (T.col_rows j0 hj0) hpathLen _]
      have hleaf : colLeafR lr H tag (T.colOf j0).col (T.colOf j0).salt = T.treeOf 0 j0 := (T.leaf_eq j0 hj0).symm
      rw [hleaf, T.col_j j0 hj0, col_path_sibR T j0 hj0, foldPath_treeOfR T j0 hj0]
  have hTake : nativeTake (outClearLen g i) (clearBytes ++ (positions.map T.colOf).flatMap encColumn) =
      .ok (clearBytes, (positions.map T.colOf).flatMap encColumn) :=
    nativeTake_enc clearBytes _ (outClearLen g i) hClr
  refine ⟨compact, hCmpLe, ?_⟩
  unfold packOutR
  simp only [hd, hLim, Bind.bind, Except.bind]
  change (do
    let (head, native) ← nativeTake (outClearLen g i) (clearBytes ++ (positions.map T.colOf).flatMap encColumn)
    if native.length ≠ lim then .error "native opening length" else
      let root ← nativeRootR lr H tag D native
      let c ← ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.packR lr H tag D root native
      if 2 ^ 32 ≤ c.length then .error "oversized compact opening" else
        pure (head ++ leBytes 4 c.length ++ c)) =
    .ok (clearBytes ++ leBytes 4 compact.length ++ compact)
  rw [hTake]
  simp only [Bind.bind, Except.bind, hNatLen, ne_eq, not_true_eq_false, ↓reduceIte,
    hRoot, hPack, hCmp32, pure, Except.pure]

/-! ## 3. The OUT-C writer at `packOutR lr` -/

/-- **One OUT-C retained group's columns are a consistent leaf-rule tree's** (twin of
`OutEncodeHonest.OutRetained`). -/
def OutRetainedR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column) : Prop :=
  ∃ (d : Columns) (lim : ℕ) (T : ConsistentTreeR lr H tag d) (positions : List ℕ),
    outColumns g i = some d ∧ OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim ∧ lim < 2 ^ 32 ∧
    positions.length = d.count ∧ (∀ j ∈ positions, j < 2 ^ d.depth) ∧ cols = positions.map T.colOf

private theorem jTake_app (n : ℕ) (l r : List UInt8) (h : l.length = n) :
    ZK60.J.Run.jTake n (l ++ r) = .ok (l, r) := by
  subst h
  unfold ZK60.J.Run.jTake
  rw [ite_eq_left (by simp), List.take_left' rfl, List.drop_left' rfl]

private theorem dig_len (x : Dig) : x.toList.length = 32 := x.2

private theorem flatMap_len_const {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length = k) → (xs.flatMap f).length = xs.length * k
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      flatMap_len_const f k xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]
    ring

private theorem group_packR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column)
    (clear : List UInt8) (hR : OutRetainedR lr H tag g i cols) (hClr : clear.length = outClearLen g i) :
    ∃ compact lim, compact.length ≤ lim ∧ (cols.flatMap encColumn).length = lim ∧
      packOutR lr H tag g i (clear ++ cols.flatMap encColumn) = .ok (clear ++ leBytes 4 compact.length ++ compact) := by
  obtain ⟨d, lim, T, positions, hd, hlim, h32, hlen, hB, rfl⟩ := hR
  obtain ⟨compact, hcl, hp⟩ := packOutR_total lr hd hlim h32 T positions hlen hB clear hClr
  refine ⟨compact, lim, hcl, ?_, hp⟩
  rw [native_length_eqR T positions hB, hlen, (jOutColumnsLimit_val _ _ _ lim hlim).2]

/-- **The OUT-C writer at `packOutR lr` succeeds** on a segment that passes its own shape check, whose three retained
openings are consistent leaf-rule trees' columns, with attached bytes of the joint wire's length. -/
theorem encodeInstalledJOutR_total (H : HIn → Dig) (tag : MTag) (g : StageGeom) (J : JointGeo) (seg : StageSeg)
    (jointBytes : List UInt8) (binding start endTag : Dig)
    (hgeo : OutWire.jOutWireGeomOk g = true)
    (hval : InWire.validateStageWireShape g seg = .ok ())
    (hJ : jointBytes.length = jointWireLen J)
    (hM : OutRetainedR lr H tag g 0 seg.core.maskOpen.columns)
    (hA : OutRetainedR lr H tag g 1 seg.core.aOpen.columns)
    (hH : OutRetainedR lr H tag g 2 seg.core.hOpen.columns) :
    ∃ bytes, OutWire.encodeInstalledJOut g J (packOutR lr H tag g) seg jointBytes binding start endTag = .ok bytes := by
  have hg := hgeo
  unfold OutWire.jOutWireGeomOk at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hg
  obtain ⟨⟨-, -, hMag, hB⟩, hCl⟩ := hg
  obtain ⟨hgt, hsh, hcl, hbr⟩ := WriterShape.validate_shape g seg hval
  obtain ⟨bR, core, closes⟩ := seg
  dsimp only at hsh hcl hbr hM hA hH ⊢
  rw [hB] at hbr
  have hbR : bR = none := Option.not_isSome_iff_eq_none.mp (by simp [hbr])
  subst hbR
  rw [hCl] at hcl
  have hcls : closes = [] := List.forall₂_nil_left_iff.mp hcl
  subst hcls
  have hmag : g.magic.length = 8 := by rw [hMag]; rfl
  have hPL := HonestShield.encStage_length g hgt hmag binding start ⟨none, core, []⟩ endTag hsh (by rw [hB]; rfl)
    (by rw [hCl]; exact List.Forall₂.nil)
  have hSlotsLen := HonestShield.encSlots_length g.g hgt core hsh
  obtain ⟨-, -, hmq, hmp, hmc, hmcols, hAH, haG, hhG, haR, hhR⟩ := hsh
  obtain ⟨haP, haV, haC, haCols⟩ := hAH core.aOpen (by simp)
  obtain ⟨hhP, hhV, hhC, hhCols⟩ := hAH core.hOpen (by simp)
  have hMaskLen := HonestShield.encMask_length g.g core.maskOpen hmq hmp hmc hmcols
  have hALen := HonestShield.encHiding_length g.g.blk g.g.aGroups g.g.aRows core.aOpen
    ⟨haG, haV, haP, haC, fun c hc => ⟨(haCols c hc).1, haR c hc, (haCols c hc).2⟩⟩
  have hHLen := HonestShield.encHiding_length g.g.blk g.g.hGroups g.g.hRows core.hOpen
    ⟨hhG, hhV, hhP, hhC, fun c hc => ⟨(hhCols c hc).1, hhR c hc, (hhCols c hc).2⟩⟩
  set mC : List UInt8 := encFp2s core.maskOpen.q ++ encFp2s core.maskOpen.prox with hmC
  set aC : List UInt8 := core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s core.aOpen.proxVec with haC'
  set hC : List UInt8 := core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s core.hOpen.proxVec with hhC'
  have hmCl : mC.length = outClearLen g 0 := by
    rw [hmC, List.length_append, HonestShield.encFp2s_length, HonestShield.encFp2s_length, hmq, hmp]
    show _ = 2 * g.g.maskVec * 16
    ring
  have haCl : aC.length = outClearLen g 1 := by
    rw [haC', List.length_append, flatMap_len_const encFp2s (g.g.blk.vec * 16) core.aOpen.groupVecs
      (fun v hv => by rw [HonestShield.encFp2s_length, haV v hv]), HonestShield.encFp2s_length, haP, haG]
    show _ = (g.g.aGroups + 1) * g.g.blk.vec * 16
    ring
  have hhCl : hC.length = outClearLen g 2 := by
    rw [hhC', List.length_append, flatMap_len_const encFp2s (g.g.blk.vec * 16) core.hOpen.groupVecs
      (fun v hv => by rw [HonestShield.encFp2s_length, hhV v hv]), HonestShield.encFp2s_length, hhP, hhG]
    show _ = (g.g.hGroups + 1) * g.g.blk.vec * 16
    ring
  obtain ⟨c0, l0, hc0, hn0, hp0⟩ := group_packR lr H tag g 0 _ mC hM hmCl
  obtain ⟨c1, l1, hc1, hn1, hp1⟩ := group_packR lr H tag g 1 _ aC hA haCl
  obtain ⟨c2, l2, hc2, hn2, hp2⟩ := group_packR lr H tag g 2 _ hC hH hhCl
  set hdr : List UInt8 := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
    (le64 (UInt64.ofNat g.index) ++ (start.toList ++ (core.aRoot.toList ++ (core.hRoot.toList ++
    (core.maskRoot.toList ++ core.slots.flatMap encSlot))))))) with hhdr
  set mB : List UInt8 := mC ++ core.maskOpen.columns.flatMap encColumn with hmB
  set aB : List UInt8 := aC ++ core.aOpen.columns.flatMap encColumn with haB
  set hB' : List UInt8 := hC ++ core.hOpen.columns.flatMap encColumn with hhB
  have hPlain : encStage g binding start ⟨none, core, []⟩ endTag = hdr ++ (mB ++ (aB ++ (hB' ++ endTag.toList))) := by
    simp only [hhdr, hmB, haB, hhB, hmC, haC', hhC', encStage, encCore, encMask, encHiding, encOpt,
      List.flatMap_nil, List.append_assoc, List.nil_append]
  have hHdrLen : hdr.length = OutWire.jOutWirePrefix g := by
    simp only [hhdr, List.length_append, hmag, dig_len, le64_length, hSlotsLen, OutWire.jOutWirePrefix,
      ZK60.J.Blk.runHeader]
    omega
  have hmBL : mB.length = g.g.maskLen := by
    rw [← hMaskLen, hmB, hmC]
    simp only [encMask, List.length_append]
    omega
  have haBL : aB.length = g.g.blk.openingLen g.g.aGroups g.g.aRows := by
    rw [← hALen, haB, haC']
    simp only [encHiding, List.length_append]
    omega
  have hhBL : hB'.length = g.g.blk.openingLen g.g.hGroups g.g.hRows := by
    rw [← hHLen, hhB, hhC']
    simp only [encHiding, List.length_append]
    omega
  rw [hPlain] at hPL
  unfold OutWire.encodeInstalledJOut
  rw [hgeo, ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_right (not_not.mpr hJ)]
  dsimp only [Bind.bind, Except.bind]
  rw [hPlain, ite_eq_right (not_not.mpr hPL), jTake_app _ hdr _ hHdrLen]
  dsimp only
  rw [jTake_app _ mB _ hmBL]
  dsimp only
  rw [hmB, hp0]
  dsimp only
  rw [jTake_app _ aB _ haBL]
  dsimp only
  rw [haB, hp1]
  dsimp only
  rw [jTake_app _ hB' _ hhBL]
  dsimp only
  rw [hhB, hp2]
  dsimp only
  have hE := jTake_app 32 endTag.toList [] (dig_len endTag)
  rw [List.append_nil] at hE
  rw [hE]
  dsimp only
  split
  · rename_i hbad
    exfalso
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hbad
    unfold OutWire.jOutWireLimit at hbad
    simp only [List.length_append, leBytes_length, dig_len, hHdrLen, hJ] at hbad hPL
    rw [hmB, haB, hhB] at hPL
    simp only [List.length_append, hn0, hn1, hn2] at hPL
    omega
  · exact ⟨_, rfl⟩

/-! ## 4. The rule-`lr` producer's output -/

section Mask

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **A successful `maskFromR lr` is a retained OUT-C group** (twin of `OutRetainedHonest.outRetained_maskFrom`). -/
theorem outRetained_maskFromR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (d : Columns) (lim : ℕ) (S : ℕ)
    (M : MTable) (root : Dig) (fs : List Block.MaskFunctional) (t : Tr) (m : Block.MaskOpening)
    (hgi : outColumns g i = some d) (hb : OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim)
    (hb32 : lim < 2 ^ 32)
    (hcount : d.count = mQ) (hrows : d.rows = 2 * S + 4) (hdepth : d.depth = 12)
    (h : maskFromR lr H tag U hbij S M root fs t = .ok m) :
    OutRetainedR lr H tag g i m.columns := by
  obtain ⟨-, rfl⟩ := OpenerLawsRJ.maskFromR_okJ lr H tag U hbij S M root fs t m h
  obtain ⟨idx, hl, hlt, hcols⟩ := bMaskR_columns lr H tag U hbij M S fs t
  refine ⟨d, lim, honestTreeR lr H tag (mTab S (cosetPt (rootFp 12)) M) d
      (fun j => ZK60.HonestOpen.mCol_canon S _ M j) (fun j => (ZK60.HonestOpen.mCol_length S _ M j).trans hrows.symm),
    idx, hgi, hb, hb32, by rw [hl, hcount], ?_, ?_⟩
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestColR lr H tag 12 _) idx = List.map (honestColR lr H tag d.depth _) idx
    rw [hdepth]

end Mask

/-- **A successful `pcsFromR lr` is a retained OUT-C group** (twin of `OutRetainedHonest.outRetained_pcsFrom`). -/
theorem outRetained_pcsFromR (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (d : Columns) (lim : ℕ)
    (cs : OpeningBackends.CommitShape) (T : Table) (root : Dig) (zs : List Block.ZClaim) (t : Tr)
    (o : Block.OpeningZk)
    (hcan : ∀ j, ∀ x ∈ T.cols j, x.Canon) (hrows : ∀ j, (T.cols j).length = d.rows)
    (hgi : outColumns g i = some d) (hb : OutWire.jOutColumnsLimit d.count d.rows d.depth = .ok lim)
    (hb32 : lim < 2 ^ 32)
    (hcount : d.count = cs.checks) (hdepth : d.depth = cs.depth)
    (h : pcsFromR lr H tag cs T root zs t = .ok o) :
    OutRetainedR lr H tag g i o.columns := by
  obtain ⟨hle, -, rfl⟩ := OpenerLawsRJ.pcsFromR_ok lr H tag cs T root zs t o h
  have hnn := OpenerLaws.shapePrm_nn cs hle
  have hpos := (jOutColumnsLimit_val d.count d.rows d.depth lim hb).1
  have hQ : 0 < (OpenerLaws.shapePrm cs).nQ := by
    show 0 < cs.checks
    omega
  obtain ⟨idx, hl, hlt, hcols⟩ := bOpenR_columns lr H tag (OpenerLaws.shapePrm cs) cs.depth hnn hQ T zs t
  refine ⟨d, lim, honestTreeR lr H tag T d hcan hrows, idx, hgi, hb, hb32, ?_, ?_, ?_⟩
  · rw [hl, hcount]
    rfl
  · intro x hx
    rw [hdepth]
    exact hlt x hx
  · rw [hcols]
    show List.map (honestColR lr H tag cs.depth T) idx = List.map (honestColR lr H tag d.depth T) idx
    rw [hdepth]

/-- **The OUT-C writer at `packOutR lr` accepts what the rule-`lr` OUT-C producer writes**, with attached bytes of the
joint wire's length. Premises: DATA on the witness tables and PUBLIC instance facts only. -/
theorem outc_encode_okR {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (J : JointGeo) (jointBytes : List UInt8) (binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt) (hBounds : OutBoundsOk V)
    (hJ : jointBytes.length = jointWireLen J)
    (hw : OwnedEndpoints.outc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, OutWire.encodeInstalledJOut (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk) J
      (packOutR lr H tag (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)) seg jointBytes binding start endTag =
        .ok bytes := by
  have hval := outc_validate_okR lr H tag U hbij V tb D entered seg pairs c ending hA hH hArows hHrows hblk hlogN hw
  unfold OwnedEndpoints.outc at hw
  dsimp only at hw
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hw
  obtain ⟨⟨slots, written⟩, -, native, -, read, -, opened, ho, hw⟩ := hw
  split at hw
  · cases hw
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    obtain ⟨-, hm, -, ha, -, hh⟩ := OpenerLaws.openMAH_cuts _ _ _ _ _ _ _ _ _ opened ho
    set g := OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk with hg
    have hg0 : outColumns g 0 = some ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩ := rfl
    have hg1 : outColumns g 1 = some ⟨V.blk.checks, V.lay.aRows, V.blk.path⟩ := rfl
    have hg2 : outColumns g 2 = some ⟨V.blk.checks, V.lay.hRows, V.blk.path⟩ := rfl
    obtain ⟨l0, hb0, hb0'⟩ := hBounds 0 _ hg0
    obtain ⟨l1, hb1, hb1'⟩ := hBounds 1 _ hg1
    obtain ⟨l2, hb2, hb2'⟩ := hBounds 2 _ hg2
    have gM := outRetained_maskFromR lr U hbij H tag g 0 _ l0 V.lay.ns tb.m _ _ _ _ hg0 hb0 hb0' rfl rfl rfl hm
    have gA := outRetained_pcsFromR lr H tag g 1 _ l1 _ tb.a _ _ _ _ hA.1 (fun j => (hA.2 j).trans hArows) hg1 hb1
      hb1' rfl rfl ha
    have gH := outRetained_pcsFromR lr H tag g 2 _ l2 _ _ _ _ _ _ (hH _).1 (fun j => ((hH _).2 j).trans (hHrows _))
      hg2 hb2 hb2' rfl rfl hh
    exact encodeInstalledJOutR_total lr H tag g J _ jointBytes binding start endTag
      (OutWire.jOutStageGeom_ok _ _ _) hval hJ gM gA gH

private theorem obind_someR {α β : Type} {x : Option α} {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- An accepting rule-`lr` joint verifier read attached bytes of exactly the joint wire's length (twin of
`OutEncodeHonest.jointBytes_length`). -/
theorem jointBytes_lengthR (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (outer : Tr) (root : Dig)
    (sites : List SiteJ) (bytes : List UInt8) (e : Tr) (h : jointVerifyXR lr H tags C outer root sites bytes = some e) :
    bytes.length = jointWireLen C.geo := by
  unfold jointVerifyXR jointVerifyR at h
  obtain ⟨⟨fr, tl⟩, hd, -⟩ := obind_someR h
  unfold decodeJoint at hd
  by_cases hl : bytes.length = jointWireLen C.geo
  · exact hl
  · rw [ite_eq_right hl] at hd
    cases hd

/-- **The OUT-C writer at `packOutR lr` accepts the producer's segment with the bytes its own rule-`lr` joint tower
returned** (that prover's last step is the rule-`lr` joint verifier on those bytes). -/
theorem outc_encode_ok_attachedR {Source : Type} (H : HIn → Dig) (tag : MTag)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (V : OutcV) (tb : OpeningBackends.StageTables)
    (D : (s : ℕ) → Fp2 → ZK60.HonestClassify.SlotData (atLog V.bp V.bp.endpointLogN))
    (entered : WireRun.RunState Source) (seg : StageSeg) (pairs : LivePairs) (c : Census) (ending : Tr)
    (tags : Role → MTag) (key : Dig) (nttLog : ℕ) (src : ProverTower.Committed)
    (w : List SiteJ) (coins : ProverTower.TowerCoins) (proof : List UInt8) (after : Tr)
    (binding start endTag : Dig)
    (hA : TableOk tb.a) (hH : ∀ ch, TableOk (tb.h ch))
    (hArows : tb.a.rows.length = V.lay.aRows) (hHrows : ∀ ch, (tb.h ch).rows.length = V.lay.hRows)
    (hblk : DimOf V.pub.lt V.blk) (hlogN : V.lay.logN = V.pub.lt) (hBounds : OutBoundsOk V)
    (hP : produceJointTowerR lr H tags (InstalledProducer.attachmentCfg key nttLog) src w ending coins =
      some (proof, after))
    (hw : OwnedEndpoints.outc H V
      (endpointFromR lr H tag U hbij V.lay.ns (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).roots
      (endpointFromR lr H tag U hbij V.lay.ns
        (OpeningBackends.CommitShape.ofStage V.pub.lt V.blk) tb).openings
      D entered = .ok (seg, pairs, c, ending)) :
    ∃ bytes, OutWire.encodeInstalledJOut (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)
      OutWire.shield3bOutJointGeo (packOutR lr H tag (OutWire.jOutStageGeom V.pub V.geo.bLogN V.blk)) seg proof binding
        start endTag = .ok bytes := by
  have hv := ZK60.Lib.SegmentRun.JPrivacy.QLAttach.produceJointTowerR_verified lr H tags
    (InstalledProducer.attachmentCfg key nttLog) src w ending coins proof after hP
  have hlen : proof.length = jointWireLen (InstalledProducer.attachmentCfg key nttLog).geo :=
    jointBytes_lengthR lr H tags (InstalledProducer.attachmentCfg key nttLog) ending src.oracle.root w proof after hv
  have hgeo : (InstalledProducer.attachmentCfg key nttLog).geo = OutWire.shield3bOutJointGeo := rfl
  rw [hgeo] at hlen
  exact outc_encode_okR lr H tag U hbij V tb D entered seg pairs c ending OutWire.shield3bOutJointGeo proof binding
    start endTag hA hH hArows hHrows hblk hlogN hBounds hlen hw

/-! ## Non-vacuity -/

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (toyH toyDig)

/-- A two-leaf table with one canonical word per column. -/
def fxTabOE : Table := ⟨[[Fp.new 1]], fun j => [Fp.new (UInt64.ofNat (j + 1))], fun _ => toyDig 1⟩

theorem fxTabOE_canon : ∀ j, ∀ x ∈ fxTabOE.cols j, x.Canon := by
  intro j x hx
  simp only [fxTabOE, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

/-- One column at depth `1`, rate `2` (`logN = 0`). -/
def fxShapeOE : OpeningBackends.CommitShape := ⟨0, 1, 1⟩

/-- An OUT-C geometry whose `A` group (`i = 1`) reads one one-word column at depth `1`. -/
def fxStageOE : StageGeom :=
  ⟨[], ⟨[], [], 0, 0, 0, 0, 0, ⟨1, 0, 2, 1⟩, 0, 1, 0, 1, 0⟩, false, [], 0, 0⟩

/-- Non-vacuity. Fixture: a leaf rule; premise: none beyond the fixture geometry's facts; conclusion: the leaf-rule
table opener at the table's own leaf-rule root succeeds and its output is a retained OUT-C `A` group, and (failure
control) a group with no columns has no native bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := LeafRule
  premises _ := outColumns fxStageOE 1 = some ⟨1, 1, 1⟩ ∧ OutWire.jOutColumnsLimit 1 1 1 = .ok 80
  honestAccepts lr := (∃ o, pcsFromR lr toyH MTag.legacy fxShapeOE fxTabOE
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.rootOfR lr toyH MTag.legacy 1 fxTabOE) [] (Tr.new toyH []) = .ok o ∧
    OutRetainedR lr toyH MTag.legacy fxStageOE 1 o.columns) ∧
    OutWire.jOutColumnsLimit 0 1 1 = .error "unsupported tree geometry"

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hg : outColumns fxStageOE 1 = some ⟨1, 1, 1⟩ := rfl
  have hb : OutWire.jOutColumnsLimit 1 1 1 = .ok 80 := by decide
  refine ⟨ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2, ⟨hg, hb⟩, ?_, by decide⟩
  have hok : pcsFromR ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 toyH MTag.legacy fxShapeOE fxTabOE
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.rootOfR ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 toyH
        MTag.legacy 1 fxTabOE) [] (Tr.new toyH []) =
      .ok (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.bOpenR ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 toyH
        MTag.legacy (OpenerLaws.shapePrm fxShapeOE) 1 fxTabOE [] (Tr.new toyH [])).1 := by
    unfold pcsFromR
    rw [ite_eq_right (by simp [fxShapeOE])]
    rfl
  exact ⟨_, hok, outRetained_pcsFromR _ toyH MTag.legacy fxStageOE 1 ⟨1, 1, 1⟩ 80 fxShapeOE fxTabOE _ [] _ _
    fxTabOE_canon (fun _ => rfl) hg hb (by norm_num) rfl rfl hok⟩

end ZK60.Lib.SegmentRun.JHonest.OutEncodeRJ
