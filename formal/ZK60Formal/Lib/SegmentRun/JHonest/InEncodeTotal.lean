/-
The installed IN-C writer (`InWire.encodeInstalledJIn`) is total on a segment whose retained openings are consistent
trees' columns.

Route (b) for `InstalledCover28Base.HonestSampleDetOk.hInDet`'s encoder clause: instead of asking the writer to
succeed at EVERY opening proof (FINDING 2: not satisfiable), the writer's success is PROVED for the segment the
producer actually writes, from

* the writer's own shape check passing (`validateStageWireShape`, a check the honest producer evaluates on its own
  output; `WriterShape.validate_shape` turns it into the codec's shape facts),
* each retained opening group (`M`, `A`, `H`, the token close) being the native columns of a
  `PackTotal.ConsistentTree` at the group's count of in-range positions (`GroupRetained`; the honest openers' output,
  `HonestTreeBridge.honestTree`), with the group's native bound below `2^32`,
* the close being canonical (the honest token opener's `HidingCanon`) and its `Dim`'s column count fitting `u64`.

1. `writeGroups_cons_ok`: one retained group written (`HonestTreeBridge.groupPack_total`), the packed bytes at most the
   group's clear and native bytes plus the 4-byte length.
2. `encodeInstalledJIn_total`: the header and body are cut at their lengths (`encStage_length`, `encSlots_length`),
   the four groups are packed, the 32-byte trailer is the end tag, nothing is left over, and the envelope is within
   `jInWireLimit` (each group grows by at most its 4-byte length).
3. Non-vacuity: `InWire`'s fixture geometry passes the geometry check and its group bounds are below `2^32`; failure
   fixture: a segment failing the shape check is refused by the writer (`writer_refuses_bad_shape`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.HonestTreeBridge
import ZK60Formal.Lib.SegmentRun.JHonest.WriterShape
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InEncodeTotal

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.PackTotal (ConsistentTree)
open ZK60.Lib.SegmentRun.JHonest.HonestTreeBridge (groupPack_total)
open private groupPack writeGroups from ZK60Formal.Lib.SegmentRun.JHonest.InWire
open private jOutColumnsLimit_val native_length_eq from ZK60Formal.Lib.SegmentRun.JHonest.PackTotal

/-! ## 1. One retained group -/

/-- **One retained group's opening columns are a consistent tree's** at the group's count of in-range positions, the
group's native bound below `2^32` (the compact length field is four bytes). -/
def GroupRetained (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (cols : List Column) : Prop :=
  ∃ (d : InWire.Group) (lim : ℕ) (T : ConsistentTree H tag d.columns) (positions : List ℕ),
    InWire.groupAt g i = some d ∧ InWire.groupBound d = .ok lim ∧ lim < 2 ^ 32 ∧
    positions.length = d.columns.count ∧ (∀ j ∈ positions, j < 2 ^ d.columns.depth) ∧
    cols = positions.map T.colOf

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

theorem writeGroups_nil (H : HIn → Dig) (tag : MTag) (g : StageGeom) (raw : List UInt8) :
    writeGroups H tag g [] raw = .ok ([], raw) := by
  unfold writeGroups
  rfl

/-- **One retained group written**: its clear words and native columns are packed, at most four bytes longer. -/
theorem writeGroups_cons_ok (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (ids : List ℕ)
    (clear : List UInt8) (cols : List Column) (tail out trailer : List UInt8)
    (hG : GroupRetained H tag g i cols)
    (hClr : ∀ d, InWire.groupAt g i = some d → clear.length = d.clear)
    (hRest : writeGroups H tag g ids tail = .ok (out, trailer)) :
    ∃ packed, packed.length ≤ clear.length + (cols.flatMap encColumn).length + 4 ∧
      writeGroups H tag g (i :: ids) (clear ++ (cols.flatMap encColumn ++ tail)) = .ok (packed ++ out, trailer) := by
  obtain ⟨d, lim, T, positions, hgi, hb, hb32, hlen, hB, rfl⟩ := hG
  have hc := hClr d hgi
  have hLim' : OutWire.jOutColumnsLimit d.columns.count d.columns.rows d.columns.depth = .ok lim := hb
  have hLimEq := (jOutColumnsLimit_val _ _ _ lim hLim').2
  have hNat : ((positions.map T.colOf).flatMap encColumn).length = lim := by
    rw [native_length_eq T positions hB, hlen, hLimEq]
  obtain ⟨compact, hcl, hpack⟩ := groupPack_total H tag d lim hb hb32 T positions hlen hB clear hc
  refine ⟨clear ++ leBytes 4 compact.length ++ compact, ?_, ?_⟩
  · simp only [List.length_append, leBytes_length]
    omega
  · unfold writeGroups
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

/-! ## 2. The IN-C writer -/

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

/-- **The installed IN-C writer succeeds** on a segment that passes its own shape check and whose four retained
openings are consistent trees' columns (canonical close, `u64` column count). -/
theorem encodeInstalledJIn_total (H : HIn → Dig) (tag : MTag) (g : StageGeom) (seg : StageSeg)
    (root binding start endTag : Dig)
    (hgeo : InWire.jInWireGeomOk g = true)
    (hval : InWire.validateStageWireShape g seg = .ok ())
    (hCanon : ∀ o ∈ seg.closes, HidingCanon o)
    (hEnc : ∀ c ∈ g.closes, c.1.encCols ≤ 2 ^ 64)
    (hM : GroupRetained H tag g 0 seg.core.maskOpen.columns)
    (hA : GroupRetained H tag g 1 seg.core.aOpen.columns)
    (hH : GroupRetained H tag g 2 seg.core.hOpen.columns)
    (hT : ∀ oT, seg.closes = [oT] → GroupRetained H tag g 3 oT.columns) :
    ∃ bytes, InWire.encodeInstalledJIn H tag g seg root binding start endTag = .ok bytes := by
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
  -- the closes' codec facts
  have hCloseOk : List.Forall₂ CloseOk g.closes [oT] := by
    rw [hgc]
    exact List.Forall₂.cons ⟨hCanon oT List.mem_cons_self, hoT, hEnc (dC, kC, rC) (by rw [hgc]; exact List.mem_cons_self)⟩
      List.Forall₂.nil
  have hmag : g.magic.length = 8 := by rw [hMag]; rfl
  have hPL := HonestShield.encStage_length g hgt hmag binding start ⟨none, core, [oT]⟩ endTag hsh (by rw [hB]; rfl)
    hCloseOk
  have hSlotsLen := HonestShield.encSlots_length g.g hgt core hsh
  -- the clear words of each group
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
  -- the four groups, inside out
  obtain ⟨p3, hp3, hw3⟩ := writeGroups_cons_ok H tag g 3 [] _ oT.columns endTag.toList [] endTag.toList hTg hC3
    (writeGroups_nil H tag g endTag.toList)
  obtain ⟨p2, hp2, hw2⟩ := writeGroups_cons_ok H tag g 2 [3] _ core.hOpen.columns _ _ _ hH hC2 hw3
  obtain ⟨p1, hp1, hw1⟩ := writeGroups_cons_ok H tag g 1 [2, 3] _ core.aOpen.columns _ _ _ hA hC1 hw2
  obtain ⟨p0, hp0, hw0⟩ := writeGroups_cons_ok H tag g 0 [1, 2, 3] _ core.maskOpen.columns _ _ _ hM hC0 hw1
  -- the plain stage bytes, cut into header, body and the retained groups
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
  unfold InWire.encodeInstalledJIn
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

/-! ## 3. Non-vacuity and failure fixture -/

/-- A one-leaf tree (depth `0`) holding a single canonical column at index `0`. -/
def leafTree (H : HIn → Dig) (tag : MTag) (c : Column) (rows : ℕ) (hc : ColCanon c) (hj : c.j = 0) (hp : c.path = [])
    (hr : c.col.length = rows) : ConsistentTree H tag ⟨1, rows, 0⟩ where
  colOf _ := c
  treeOf _ _ := saltLeaf H tag (colDigest H tag c.col) c.salt
  col_j i hi := by
    have : i = 0 := by simpa using hi
    rw [this, hj]
  col_canon _ _ := hc
  col_rows _ _ := hr
  col_path _ _ := by rw [hp]; rfl
  leaf_eq _ _ := rfl
  parent_eq l hl := absurd hl (Nat.not_lt_zero l)

private def fDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fTag : MTag := ⟨some (fDig 3), some (fDig 5), some (fDig 7)⟩
private def fHash (q : HIn) : Dig :=
  fDig (11 * q.msg.headD 0 + 23 * q.msg[32]?.getD 0 + (q.key.map (fun d => d.toList.headD 0)).getD 0)
private def fCol (n : ℕ) : Column :=
  ⟨0, [Fp.new (UInt64.ofNat (n + 1))], fDig (UInt8.ofNat (12 + n)), []⟩
private def fRoot (n : ℕ) : Dig := saltLeaf fHash fTag (colDigest fHash fTag (fCol n).col) (fCol n).salt

/-- `InWire`'s fixture geometry: one slot, one-column openings, one close. -/
private def fStage : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [(⟨1, 1, 1, 0⟩, 1, 1)], ZK60.J.segments, 0⟩

private def fSlots (bad : Bool) : List SlotProof := if bad then [] else [⟨Fp2.one, [], [Fp2.zero]⟩]

/-- `InWire`'s fixture segment; `bad` drops its slot (the writer's slot-count check). -/
private def fSeg (bad : Bool) : StageSeg :=
  ⟨none, ⟨fRoot 1, fRoot 2, fRoot 0, fSlots bad,
    ⟨[Fp2.zero], [Fp2.one], [fCol 0]⟩, ⟨[], [Fp2.one], [fCol 1]⟩,
    ⟨[], [Fp2.zero], [fCol 2]⟩⟩, [⟨[[Fp2.zero]], [Fp2.one], [fCol 3]⟩]⟩

private theorem fCol_canon (n : ℕ) : ColCanon (fCol n) := by
  intro x hx
  simp only [fCol, List.mem_singleton] at hx
  rw [hx]
  exact Fp.new_canon _

private theorem fRetained (i n : ℕ) (hi : i < 4) :
    GroupRetained fHash fTag fStage i [fCol n] := by
  have hd : InWire.groupAt fStage i = some ⟨(if i = 1 ∨ i = 2 then 1 else 2) * 16, ⟨1, 1, 0⟩⟩ := by
    interval_cases i <;> rfl
  refine ⟨_, 48, leafTree fHash fTag (fCol n) 1 (fCol_canon n) rfl rfl rfl, [0], hd, ?_, by norm_num, rfl,
    ?_, rfl⟩
  · show OutWire.jOutColumnsLimit 1 1 0 = .ok 48
    decide
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    show 0 < 2 ^ 0
    norm_num

/-- Failure fixture: the writer refuses a segment that fails its own shape check (no slot). -/
theorem writer_refuses_bad_shape :
    InWire.encodeInstalledJIn fHash fTag fStage (fSeg true) (fDig 77) (fDig 7) (fDig 8) (fDig 9) =
      .error "token I/O wire: slot count" := by
  decide +kernel

/-- Non-vacuity: at `InWire`'s fixture geometry the writer's premises hold (geometry check, its own shape check, the
four retained groups as one-leaf trees, a canonical close) and the theorem gives the writer's acceptance. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises bad := InWire.jInWireGeomOk fStage = true ∧
    InWire.validateStageWireShape fStage (fSeg bad) = .ok () ∧
    (∀ o ∈ (fSeg bad).closes, HidingCanon o) ∧ (∀ c ∈ fStage.closes, c.1.encCols ≤ 2 ^ 64) ∧
    GroupRetained fHash fTag fStage 0 (fSeg bad).core.maskOpen.columns ∧
    GroupRetained fHash fTag fStage 1 (fSeg bad).core.aOpen.columns ∧
    GroupRetained fHash fTag fStage 2 (fSeg bad).core.hOpen.columns ∧
    (∀ oT, (fSeg bad).closes = [oT] → GroupRetained fHash fTag fStage 3 oT.columns)
  honestAccepts bad :=
    ∃ bytes, InWire.encodeInstalledJIn fHash fTag fStage (fSeg bad) (fDig 77) (fDig 7) (fDig 8) (fDig 9) = .ok bytes

private theorem fp2_zero_canon : Fp2.zero.Canon := by
  unfold Fp2.Canon Fp.Canon
  decide

private theorem fp2_one_canon : Fp2.one.Canon := by
  unfold Fp2.Canon Fp.Canon
  decide

private theorem fClose_canon : ∀ o ∈ (fSeg false).closes, HidingCanon o := by
  intro o ho
  simp only [fSeg, List.mem_singleton] at ho
  subst ho
  refine ⟨?_, ?_, ?_⟩
  · intro v hv x hx
    simp only [List.mem_singleton] at hv
    subst hv
    simp only [List.mem_singleton] at hx
    subst hx
    exact fp2_zero_canon
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact fp2_one_canon
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact fCol_canon 3

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  have hgeo : InWire.jInWireGeomOk fStage = true := by decide
  have hval : InWire.validateStageWireShape fStage (fSeg false) = .ok () := by decide +kernel
  have henc : ∀ c ∈ fStage.closes, c.1.encCols ≤ 2 ^ 64 := by decide
  have hT : ∀ oT, (fSeg false).closes = [oT] → GroupRetained fHash fTag fStage 3 oT.columns := by
    intro oT h
    cases (List.cons.inj h).1
    exact fRetained 3 3 (by norm_num)
  refine ⟨false, ⟨hgeo, hval, fClose_canon, henc, fRetained 0 0 (by norm_num), fRetained 1 1 (by norm_num),
    fRetained 2 2 (by norm_num), hT⟩, ?_⟩
  exact encodeInstalledJIn_total fHash fTag fStage (fSeg false) (fDig 77) (fDig 7) (fDig 8) (fDig 9) hgeo hval
    fClose_canon henc (fRetained 0 0 (by norm_num)) (fRetained 1 1 (by norm_num)) (fRetained 2 2 (by norm_num)) hT

end ZK60.Lib.SegmentRun.JHonest.InEncodeTotal
