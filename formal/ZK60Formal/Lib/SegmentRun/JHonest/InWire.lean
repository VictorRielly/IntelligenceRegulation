/-
The J IN-C writer and native retained reader. Segment zero inserts the
bound J root after the ordinary header; its separate token opening is
keyed by the statement's incoming endpoint root.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InWire

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Run (jTake decodeJointIn)

def jInStageGeom (v : IncV) : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, v.geom, false, [(v.ed, 1, v.geo.epRows)], segments, 0⟩

def jInWireGeomOk (g : StageGeom) : Bool :=
  decide (g.total = segments ∧ g.index = 0 ∧ g.magic = ZK60.J.Blk.jMagic ∧
    g.hasB = false ∧ g.closes.length = 1)

theorem jInStageGeom_ok (v : IncV) : jInWireGeomOk (jInStageGeom v) = true := by
  simp [jInWireGeomOk, jInStageGeom]

/-- The ordinary header, roots and slots precede the four retained
groups. The J root is not part of the ordinary stage's extents. -/
def jInWirePrefix (g : StageGeom) : ℕ := ZK60.J.Blk.runHeader + 3 * 32 + g.g.slotsLen

def jInWireLimit (g : StageGeom) : ℕ := g.len + 32 + 4 * 4

structure Group where
  clear : ℕ
  columns : RetainedFrontier.Columns

def groupAt (g : StageGeom) : ℕ → Option Group
  | 0 => some ⟨2 * g.g.maskVec * 16, ⟨g.g.maskChecks, g.g.mRows, g.g.maskPath⟩⟩
  | 1 => some ⟨(g.g.aGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.aRows, g.g.blk.path⟩⟩
  | 2 => some ⟨(g.g.hGroups + 1) * g.g.blk.vec * 16, ⟨g.g.blk.checks, g.g.hRows, g.g.blk.path⟩⟩
  | 3 =>
    match g.closes with
    | [(d, k, r)] => some ⟨(k + 1) * d.vec * 16, ⟨d.checks, r, d.path⟩⟩
    | _ => none
  | _ => none

def groupBound (d : Group) : Except String ℕ :=
  OutWire.jOutColumnsLimit d.columns.count d.columns.rows d.columns.depth

def groupRead (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ) (key raw : List UInt8) :
    Except String (List UInt8 × List UInt8) := do
  let d ← match groupAt g i with
    | some d => .ok d
    | none => .error "unexpected IN-C retained group"
  let root ← match digOf? key with
    | some root => .ok root
    | none => .error "invalid retained root extent"
  ZK60.J.Blk.rdRestore d.clear (groupBound d) (RetainedFrontier.expand H tag d.columns root) raw

/-- The same prebound J root is returned to the verifier by decodeJointIn.
The incoming key is the statement's token endpoint, not the new J root. -/
def decodeInstalledJIn (H : HIn → Dig) (tag : MTag) (g : StageGeom)
    (incoming binding start : Dig) (bytes : List UInt8) : Except String (StageSeg × Dig × Dig) :=
  decodeJointIn g (jInWireGeomOk g) (jInWirePrefix g) (jInWireLimit g) 32
    (groupRead H tag g) incoming binding start bytes

def decodeInstalledJInBytes (H : HIn → Dig) (tag : MTag) (g : StageGeom) (incoming : Dig)
    (bytes : List UInt8) (binding start : Dig) : Option (StageSeg × Dig × Dig) :=
  (decodeInstalledJIn H tag g incoming binding start bytes).toOption

/-- The retained writer derives its expected root from its own first
path. The independent stage decoder later checks that root against the
public header/statement. -/
private def groupPack (H : HIn → Dig) (tag : MTag) (d : Group) (ordinary : List UInt8) :
    Except String (List UInt8) := do
  let extent ← groupBound d
  let (clear, native) ← jTake d.clear ordinary
  if native.length ≠ extent then .error "native opening length" else
    let (first, _) ← rdColumn d.columns.rows (2 ^ d.columns.depth) d.columns.depth native
    let root := foldPath H tag (saltLeaf H tag (colDigest H tag first.col) first.salt) first.j first.path
    let compact ← RetainedFrontier.pack H tag d.columns root native
    if 2 ^ 32 ≤ compact.length then .error "oversized compact opening" else
      pure (clear ++ leBytes 4 compact.length ++ compact)

private def writeGroups (H : HIn → Dig) (tag : MTag) (g : StageGeom) :
    List ℕ → List UInt8 → Except String (List UInt8 × List UInt8)
  | [], raw => .ok ([], raw)
  | i :: rest, raw => do
    let d ← match groupAt g i with
      | some d => .ok d
      | none => .error "unexpected IN-C retained group"
    let extent ← groupBound d
    let (plain, after) ← jTake (d.clear + extent) raw
    let compact ← groupPack H tag d plain
    let (out, trailer) ← writeGroups H tag g rest after
    pure (compact ++ out, trailer)

def inEnvelope (header body retained trailer : List UInt8) (root : Dig) : List UInt8 :=
  header ++ root.toList ++ body ++ retained ++ trailer

/-- A canonical root is injected immediately after the ordinary header,
before A/H/M's public roots or any slot bytes. -/
theorem inEnvelope_root (header body retained trailer : List UInt8) (root : Dig)
    (hh : header.length = ZK60.J.Blk.runHeader) :
    ((inEnvelope header body retained trailer root).drop ZK60.J.Blk.runHeader).take 32 = root.toList := by
  unfold inEnvelope
  simp only [List.append_assoc]
  rw [List.drop_left' hh]
  have hroot : root.toList.length = 32 := root.2
  exact List.take_left' hroot

private def columnShape (cols rows depth : ℕ) (c : Column) : Bool :=
  decide (c.j < cols ∧ c.col.length = rows ∧ c.path.length = depth)

private def openingShape (d : Dim) (groups rows : ℕ) (o : Block.OpeningZk) : Bool :=
  decide (o.groupVecs.length = groups) &&
    o.groupVecs.all (fun v => decide (v.length = d.vec)) &&
    decide (o.proxVec.length = d.vec ∧ o.columns.length = d.checks) &&
    o.columns.all (columnShape d.encCols rows d.path)

private def slotShapeOk (spec : (ℕ × ℕ × ℕ) × ℕ) (p : SlotProof) : Bool :=
  let (m, e, degree) := spec.1
  decide (p.rounds.length = m + e ∧ p.terms.length = spec.2) &&
    p.rounds.all (fun r => decide (r.length = degree + 1))

/-- Mirror `StageSegGeom::validate` on structured stage proofs. This check
validates dimensions and indices before flattening, even when malformed
openings cancel in size. Canonical field data is a separate obligation. -/
def validateStageWireShape (g : StageGeom) (s : StageSeg) : Except String Unit :=
  let core := s.core
  if core.slots.length ≠ g.g.slots.length || g.g.terms.length != g.g.slots.length then
    .error "token I/O wire: slot count"
  else if !((g.g.slots.zip g.g.terms).zip core.slots).all (fun x => slotShapeOk x.1 x.2) then
    .error "token I/O wire: argument shape"
  else if s.bRoot.isSome != g.hasB || s.closes.length != g.closes.length then
    .error "token I/O wire: this segment's parts are not the run schedule's"
  else
    let m := core.maskOpen
    let ok := decide (m.q.length = g.g.maskVec ∧ m.prox.length = g.g.maskVec ∧
        m.columns.length = g.g.maskChecks) &&
      m.columns.all (columnShape g.g.maskDom g.g.mRows g.g.maskPath) &&
      openingShape g.g.blk g.g.aGroups g.g.aRows core.aOpen &&
      openingShape g.g.blk g.g.hGroups g.g.hRows core.hOpen &&
      (g.closes.zip s.closes).all (fun x => openingShape x.1.1 x.1.2.1 x.1.2.2 x.2)
    if ok then .ok () else .error "token I/O wire: opening shape"

/-- Write IN-C from the existing ordinary stage writer, with one
additional J root and four retained openings. No old B root is emitted. -/
def encodeInstalledJIn (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (root binding start endTag : Dig) : Except String (List UInt8) := do
  if !jInWireGeomOk g then .error "joint endpoint geometry does not match installed stage" else
  let _ ← validateStageWireShape g s
  let plain := encStage g binding start s endTag
  if plain.length ≠ g.len then .error "ordinary endpoint encoded extent" else
  let (header, afterHeader) ← jTake ZK60.J.Blk.runHeader plain
  let (body, afterBody) ← jTake (jInWirePrefix g - ZK60.J.Blk.runHeader) afterHeader
  let (packed, afterPacked) ← writeGroups H tag g [0, 1, 2, 3] afterBody
  let (trailer, ending) ← jTake 32 afterPacked
  let bytes := inEnvelope header body packed trailer root
  if !ending.isEmpty || decide (jInWireLimit g < bytes.length) then .error "joint endpoint encoded extent"
  else pure bytes

/-! The fixtures use real retained parsing, at small public geometry. -/

private def fDig (n : UInt8) : Dig := ⟨List.replicate 32 n, by simp⟩
private def fTag : MTag := ⟨some (fDig 3), some (fDig 5), some (fDig 7)⟩
private def fHash (q : HIn) : Dig :=
  fDig (11 * q.msg.headD 0 + 23 * q.msg[32]?.getD 0 + (q.key.map (fun d => d.toList.headD 0)).getD 0)
private def fCol (n : ℕ) : Column :=
  ⟨0, [Fp.new (UInt64.ofNat (n + 1))], fDig (UInt8.ofNat (12 + n)), []⟩
private def fRoot (n : ℕ) : Dig := saltLeaf fHash fTag (colDigest fHash fTag (fCol n).col) (fCol n).salt

private def fStage : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [(⟨1, 1, 1, 0⟩, 1, 1)], segments, 0⟩

private def fSeg : StageSeg :=
  ⟨none, ⟨fRoot 1, fRoot 2, fRoot 0, [⟨Fp2.one, [], [Fp2.zero]⟩],
    ⟨[Fp2.zero], [Fp2.one], [fCol 0]⟩, ⟨[], [Fp2.one], [fCol 1]⟩,
    ⟨[], [Fp2.zero], [fCol 2]⟩⟩, [⟨[[Fp2.zero]], [Fp2.one], [fCol 3]⟩]⟩


private def fixtureHead : List UInt8 :=
  ZK60.J.Blk.jMagic ++ (fDig 7).toList ++ le64 (UInt64.ofNat segments) ++ le64 0 ++ (fDig 8).toList

private def fixtureBody : List UInt8 :=
  fSeg.core.aRoot.toList ++ fSeg.core.hRoot.toList ++ fSeg.core.maskRoot.toList ++
    fSeg.core.slots.flatMap encSlot

private def fixturePlainM : List UInt8 := encMask fSeg.core.maskOpen
private def fixturePlainA : List UInt8 := encHiding fSeg.core.aOpen
private def fixturePlainH : List UInt8 := encHiding fSeg.core.hOpen
private def fixturePlainT : List UInt8 := fSeg.closes.flatMap encHiding

private def fixtureEnd : List UInt8 := (fDig 9).toList
private def fixtureColWire (i : ℕ) : List UInt8 := encColumn (fCol i)

private def fixturePacked (clear plain : List UInt8) (i : ℕ) : List UInt8 :=
  plain.take clear.length ++ leBytes 4 (fixtureColWire i).length ++ fixtureColWire i

private def fixtureM : List UInt8 := fixturePacked (List.replicate 32 0) fixturePlainM 0
private def fixtureA : List UInt8 := fixturePacked (List.replicate 16 0) fixturePlainA 1
private def fixtureH : List UInt8 := fixturePacked (List.replicate 16 0) fixturePlainH 2
private def fixtureT : List UInt8 := fixturePacked (List.replicate 32 0) fixturePlainT 3

private def fixtureNative : List UInt8 := fixtureHead ++ (fixtureBody ++
  (fixturePlainM ++ (fixturePlainA ++ (fixturePlainH ++ (fixturePlainT ++ fixtureEnd)))))

private def fixtureFrame : List UInt8 :=
  inEnvelope fixtureHead fixtureBody (fixtureM ++ fixtureA ++ fixtureH ++ fixtureT) fixtureEnd (fDig 77)

private theorem fixtureNative_eq : fixtureNative = encStage fStage (fDig 7) (fDig 8) fSeg (fDig 9) := by
  simp [fixtureNative, fixtureHead, fixtureBody, fixturePlainM, fixturePlainA, fixturePlainH, fixturePlainT,
    fixtureEnd, encStage, encCore, encOpt, fSeg, fStage, List.append_assoc]

private theorem takeAppend {n : ℕ} (l r : List UInt8) (h : l.length = n) :
    jTake n (l ++ r) = .ok (l, r) := by
  subst n
  simp [jTake]

private theorem writeGroup_cons (g : StageGeom) (i : ℕ) (ids : List ℕ) (d : Group)
    (q : ℕ) (p c rest cs trailer : List UInt8)
    (hg : groupAt g i = some d) (hs : groupBound d = .ok q) (hp : p.length = d.clear + q)
    (hc : groupPack fHash fTag d p = .ok c)
    (ht : writeGroups fHash fTag g ids rest = .ok (cs, trailer)) :
    writeGroups fHash fTag g (i :: ids) (p ++ rest) = .ok (c ++ cs, trailer) := by
  simp [writeGroups, hg, hs, takeAppend p rest hp, hc, ht, Bind.bind, Except.bind, pure, Except.pure]

set_option maxRecDepth 8192 in
private theorem fixturePackM : groupPack fHash fTag ⟨32, ⟨1, 1, 0⟩⟩ fixturePlainM = .ok fixtureM := rfl
set_option maxRecDepth 8192 in
private theorem fixturePackA : groupPack fHash fTag ⟨16, ⟨1, 1, 0⟩⟩ fixturePlainA = .ok fixtureA := rfl
set_option maxRecDepth 8192 in
private theorem fixturePackH : groupPack fHash fTag ⟨16, ⟨1, 1, 0⟩⟩ fixturePlainH = .ok fixtureH := rfl
set_option maxRecDepth 8192 in
private theorem fixturePackT : groupPack fHash fTag ⟨32, ⟨1, 1, 0⟩⟩ fixturePlainT = .ok fixtureT := rfl

private theorem fixtureGroups :
    writeGroups fHash fTag fStage [0, 1, 2, 3]
      (fixturePlainM ++ (fixturePlainA ++ (fixturePlainH ++ (fixturePlainT ++ fixtureEnd)))) =
      .ok (fixtureM ++ (fixtureA ++ (fixtureH ++ fixtureT)), fixtureEnd) := by
  apply writeGroup_cons fStage 0 [1, 2, 3] ⟨32, ⟨1, 1, 0⟩⟩ 48 _ _ _ _ _ rfl rfl rfl fixturePackM
  apply writeGroup_cons fStage 1 [2, 3] ⟨16, ⟨1, 1, 0⟩⟩ 48 _ _ _ _ _ rfl rfl rfl fixturePackA
  apply writeGroup_cons fStage 2 [3] ⟨16, ⟨1, 1, 0⟩⟩ 48 _ _ _ _ _ rfl rfl rfl fixturePackH
  have h := writeGroup_cons fStage 3 [] ⟨32, ⟨1, 1, 0⟩⟩ 48
    fixturePlainT fixtureT fixtureEnd [] fixtureEnd rfl rfl rfl fixturePackT rfl
  simpa only [List.append_nil] using h

set_option maxRecDepth 8192 in
private theorem fixtureEncode :
    encodeInstalledJIn fHash fTag fStage fSeg (fDig 77) (fDig 7) (fDig 8) (fDig 9) = .ok fixtureFrame := by
  have hh : fixtureHead.length = ZK60.J.Blk.runHeader := rfl
  have hb : fixtureBody.length = jInWirePrefix fStage - ZK60.J.Blk.runHeader := rfl
  have hsize : fixtureNative.length = fStage.len := rfl
  have hok : jInWireGeomOk fStage = true := rfl
  have hsh : validateStageWireShape fStage fSeg = .ok () := rfl
  have hTrailer : jTake 32 fixtureEnd = .ok (fixtureEnd, []) := rfl
  have hLimit : ¬ jInWireLimit fStage < fixtureFrame.length := by decide
  have hExtent : ¬ (encStage fStage (fDig 7) (fDig 8) fSeg (fDig 9)).length ≠ fStage.len := by
    rw [← fixtureNative_eq]
    exact fun h => h hsize
  have hEnv : inEnvelope fixtureHead fixtureBody (fixtureM ++ (fixtureA ++ (fixtureH ++ fixtureT)))
      fixtureEnd (fDig 77) = fixtureFrame := by
    simp only [fixtureFrame, List.append_assoc]
  unfold encodeInstalledJIn
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsh, Bind.bind, Except.bind, hExtent]
  rw [← fixtureNative_eq]
  simp only [fixtureNative, takeAppend _ _ hh, takeAppend _ _ hb, fixtureGroups, hTrailer,
    List.isEmpty_nil, hEnv]
  simp [hLimit, pure, Except.pure]

private theorem restoreEnc (g : StageGeom) (i : ℕ) (d : Group) (cap : ℕ) (root : Dig)
    (clear packed rest : List UInt8)
    (hd : groupAt g i = some d) (hc : groupBound d = .ok cap)
    (hclr : clear.length = d.clear) (hcap : packed.length ≤ cap) (hU32 : packed.length < 256 ^ 4) :
    groupRead fHash fTag g i root.toList (clear ++ (leBytes 4 packed.length ++ (packed ++ rest))) =
      (RetainedFrontier.expand fHash fTag d.columns root packed).map (fun ws => (clear ++ ws, rest)) := by
  have hlen : ZK60.J.Blk.rdU32 (leBytes 4 packed.length ++ (packed ++ rest)) =
      .ok (packed.length, packed ++ rest) := by
    unfold ZK60.J.Blk.rdU32
    rw [Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ (leBytes_length _ _)), leNat_leBytes, Nat.mod_eq_of_lt hU32]
    rfl
  unfold groupRead
  simp only [hd, digOf?_toList, Bind.bind, Except.bind, ZK60.J.Blk.rdRestore, hc]
  rw [Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ hclr), Block.Rd.bnd_of_ok hlen,
    Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := cap < packed.length) _ (Nat.not_lt.mpr hcap)),
    Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ rfl)]
  cases RetainedFrontier.expand fHash fTag d.columns root packed <;> rfl

private theorem fixtureReadM (rest : List UInt8) :
    groupRead fHash fTag fStage 0 (fRoot 0).toList (fixtureM ++ rest) = .ok (fixturePlainM, rest) := by
  have h := restoreEnc fStage 0 ⟨32, ⟨1, 1, 0⟩⟩ 48 (fRoot 0)
    (fixturePlainM.take 32) (fixtureColWire 0) rest rfl rfl rfl (by decide) (by decide)
  rw [show RetainedFrontier.expand fHash fTag ⟨1,1,0⟩ (fRoot 0) (fixtureColWire 0) = .ok (fixtureColWire 0) from rfl] at h
  have hRestored : fixturePlainM.take 32 ++ fixtureColWire 0 = fixturePlainM := rfl
  simpa only [fixtureM, fixturePacked, List.length_replicate, List.append_assoc, Except.map, hRestored] using h

private theorem fixtureReadA (rest : List UInt8) :
    groupRead fHash fTag fStage 1 (fRoot 1).toList (fixtureA ++ rest) = .ok (fixturePlainA, rest) := by
  have h := restoreEnc fStage 1 ⟨16, ⟨1, 1, 0⟩⟩ 48 (fRoot 1)
    (fixturePlainA.take 16) (fixtureColWire 1) rest rfl rfl rfl (by decide) (by decide)
  rw [show RetainedFrontier.expand fHash fTag ⟨1,1,0⟩ (fRoot 1) (fixtureColWire 1) = .ok (fixtureColWire 1) from rfl] at h
  have hRestored : fixturePlainA.take 16 ++ fixtureColWire 1 = fixturePlainA := rfl
  simpa only [fixtureA, fixturePacked, List.length_replicate, List.append_assoc, Except.map, hRestored] using h

private theorem fixtureReadH (rest : List UInt8) :
    groupRead fHash fTag fStage 2 (fRoot 2).toList (fixtureH ++ rest) = .ok (fixturePlainH, rest) := by
  have h := restoreEnc fStage 2 ⟨16, ⟨1, 1, 0⟩⟩ 48 (fRoot 2)
    (fixturePlainH.take 16) (fixtureColWire 2) rest rfl rfl rfl (by decide) (by decide)
  rw [show RetainedFrontier.expand fHash fTag ⟨1,1,0⟩ (fRoot 2) (fixtureColWire 2) = .ok (fixtureColWire 2) from rfl] at h
  have hRestored : fixturePlainH.take 16 ++ fixtureColWire 2 = fixturePlainH := rfl
  simpa only [fixtureH, fixturePacked, List.length_replicate, List.append_assoc, Except.map, hRestored] using h

private theorem fixtureReadT (rest : List UInt8) :
    groupRead fHash fTag fStage 3 (fRoot 3).toList (fixtureT ++ rest) = .ok (fixturePlainT, rest) := by
  have h := restoreEnc fStage 3 ⟨32, ⟨1, 1, 0⟩⟩ 48 (fRoot 3)
    (fixturePlainT.take 32) (fixtureColWire 3) rest rfl rfl rfl (by decide) (by decide)
  rw [show RetainedFrontier.expand fHash fTag ⟨1,1,0⟩ (fRoot 3) (fixtureColWire 3) = .ok (fixtureColWire 3) from rfl] at h
  have hRestored : fixturePlainT.take 32 ++ fixtureColWire 3 = fixturePlainT := rfl
  simpa only [fixtureT, fixturePacked, List.length_replicate, List.append_assoc, Except.map, hRestored] using h

private theorem fixtureReadT_wrong (rest : List UInt8) :
    groupRead fHash fTag fStage 3 (fDig 77).toList (fixtureT ++ rest) =
      .error "compact proof extent or commitment root differs" := by
  have h := restoreEnc fStage 3 ⟨32, ⟨1, 1, 0⟩⟩ 48 (fDig 77)
    (fixturePlainT.take 32) (fixtureColWire 3) rest rfl rfl rfl (by decide) (by decide)
  rw [show RetainedFrontier.expand fHash fTag ⟨1,1,0⟩ (fDig 77) (fixtureColWire 3) =
    .error "compact proof extent or commitment root differs" from rfl] at h
  simpa only [fixtureT, fixturePacked, List.length_replicate, List.append_assoc, Except.map] using h

private def fixturePackedBody := fixtureM ++ (fixtureA ++ (fixtureH ++ (fixtureT ++ fixtureEnd)))
private def fixturePlainBody := fixturePlainM ++ (fixturePlainA ++ (fixturePlainH ++ fixturePlainT))

private theorem fixtureReads :
    ZK60.J.Run.jDecOpens (groupRead fHash fTag fStage) 0
      [(fRoot 0).toList, (fRoot 1).toList, (fRoot 2).toList, (fRoot 3).toList] fixturePackedBody =
      .ok (fixturePlainBody, fixtureEnd) := by
  simp [fixturePackedBody, fixturePlainBody, ZK60.J.Run.jDecOpens, fixtureReadM, fixtureReadA, fixtureReadH,
    fixtureReadT, Bind.bind, Except.bind]

private theorem fixtureReadsWrong :
    ZK60.J.Run.jDecOpens (groupRead fHash fTag fStage) 0
      [(fRoot 0).toList, (fRoot 1).toList, (fRoot 2).toList, (fDig 77).toList] fixturePackedBody =
      .error "compact proof extent or commitment root differs" := by
  simp [fixturePackedBody, ZK60.J.Run.jDecOpens, fixtureReadM, fixtureReadA, fixtureReadH,
    fixtureReadT_wrong, Bind.bind, Except.bind]

private theorem fixtureHeaderRead (rest : List UInt8) :
    ZK60.J.Blk.rdJHeader (blocks + 2) 0 (fDig 7) (fDig 8) (fixtureHead ++ rest) = .ok ((), rest) := by
  unfold ZK60.J.Blk.rdJHeader fixtureHead
  simp only [List.append_assoc]
  rw [Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := blocks + 2 ≤ 0) _ (by decide))]
  rw [Block.Rd.bnd_of_ok (rdBytes_enc ZK60.J.Blk.jMagic _ 8 rfl), Block.Rd.bnd_of_ok (rdDig_enc _ _),
    Block.Rd.bnd_of_ok (rdU64_enc _ _), Block.Rd.bnd_of_ok (rdU64_enc _ _), Block.Rd.bnd_of_ok (rdDig_enc _ _)]
  exact Block.Rd.guard_enc _ (by decide)

private def fixtureSlotBytes := fSeg.core.slots.flatMap encSlot
private def fixtureAfterA := (fRoot 2).toList ++ ((fRoot 0).toList ++ fixtureSlotBytes)
private def fixtureAfterH := (fRoot 0).toList ++ fixtureSlotBytes

set_option maxRecDepth 8192 in
private theorem fixtureTransportPrefix (incoming : Dig) :
    let o := ZK60.J.Run.jDecOpens (groupRead fHash fTag fStage) 0
      [(fRoot 0).toList, (fRoot 1).toList, (fRoot 2).toList, incoming.toList] fixturePackedBody
    decodeInstalledJIn fHash fTag fStage incoming (fDig 7) (fDig 8) fixtureFrame =
      (o >>= fun p =>
        jTake 32 p.2 >>= fun pt =>
        if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
          decodeStage fStage (fDig 7) (fDig 8) (fixtureHead ++ (fixtureBody ++ (p.1 ++ pt.1))) >>= fun r =>
          .ok (r.1, fDig 77, r.2)) := by
  have frameForm : fixtureFrame = fixtureHead ++ ((fDig 77).toList ++ (fixtureBody ++ fixturePackedBody)) := by
    simp only [fixtureFrame, inEnvelope, fixturePackedBody, List.append_assoc]
  have hGeom : jInWireGeomOk fStage = true := rfl
  have hLim : ¬ jInWireLimit fStage < fixtureFrame.length := by decide
  have hHead : fixtureHead.length = ZK60.J.Blk.runHeader := rfl
  have hBody : fixtureBody.length = jInWirePrefix fStage - ZK60.J.Blk.runHeader := rfl
  have hRoot : (fDig 77).toList.length = 32 := (fDig 77).2
  have hJRoot : ZK60.J.Run.jDigOf (fDig 77).toList = .ok (fDig 77) := rfl
  have bodyForm : fixtureBody = (fRoot 1).toList ++ fixtureAfterA := by
    simp only [fixtureBody, fSeg, fixtureAfterA, fixtureSlotBytes, List.append_assoc]
  have htakeA : jTake 32 fixtureBody = .ok ((fRoot 1).toList, fixtureAfterA) := by
    rw [bodyForm]
    exact takeAppend _ _ (fRoot 1).2
  have htakeH : jTake 32 fixtureAfterA = .ok ((fRoot 2).toList, fixtureAfterH) :=
    takeAppend _ _ (fRoot 2).2
  have htakeM : jTake 32 fixtureAfterH = .ok ((fRoot 0).toList, fixtureSlotBytes) :=
    takeAppend _ _ (fRoot 0).2
  rw [frameForm] at hLim
  simp only [decodeInstalledJIn, decodeJointIn, hGeom, Bool.true_eq_false, ↓reduceIte, frameForm, hLim, fixtureHeaderRead, Bind.bind, Except.bind, takeAppend _ _ hRoot, takeAppend _ _ hBody, hJRoot,
    htakeA, htakeH, htakeM, List.take_left' hHead]

set_option maxRecDepth 8192 in
private theorem fixtureStageDecode :
    decodeStage fStage (fDig 7) (fDig 8) fixtureNative = .ok (fSeg, fDig 9) := by
  decide +kernel

private theorem fixtureDecode :
    decodeInstalledJIn fHash fTag fStage (fRoot 3) (fDig 7) (fDig 8) fixtureFrame = .ok (fSeg, fDig 77, fDig 9) := by
  rw [fixtureTransportPrefix, fixtureReads]
  have ht : jTake 32 fixtureEnd = .ok (fixtureEnd, []) := rfl
  have hn : fixtureHead ++ (fixtureBody ++ (fixturePlainBody ++ fixtureEnd)) = fixtureNative := by
    simp only [fixturePlainBody, fixtureNative, List.append_assoc]
  simp [Bind.bind, Except.bind, ht, hn, fixtureStageDecode]

private theorem fixtureDecodeWrong :
    decodeInstalledJIn fHash fTag fStage (fDig 77) (fDig 7) (fDig 8) fixtureFrame =
      .error "compact proof extent or commitment root differs" := by
  rw [fixtureTransportPrefix, fixtureReadsWrong]
  rfl
private def probe (wrongToken : Bool) : Except String (StageSeg × Dig × Dig) := do
  let bytes ← encodeInstalledJIn fHash fTag fStage fSeg (fDig 77) (fDig 7) (fDig 8) (fDig 9)
  decodeInstalledJIn fHash fTag fStage (if wrongToken then fDig 77 else fRoot 3) (fDig 7) (fDig 8) bytes


/-- The bound J root, token commitment and stage trailer occupy separate
positions and have different roles. -/
theorem inTransport_accepts_fixture : probe false = .ok (fSeg, fDig 77, fDig 9) := by
  simpa [probe, fixtureEncode, Bind.bind, Except.bind] using fixtureDecode

theorem inTransport_rejects_joint_root_as_token_fixture :
    probe true = .error "compact proof extent or commitment root differs" := by
  simpa [probe, fixtureEncode, Bind.bind, Except.bind] using fixtureDecodeWrong

private def equalSizeMalformed : StageSeg :=
  { fSeg with core := { fSeg.core with
      maskOpen := { fSeg.core.maskOpen with q := [] },
      aOpen := { fSeg.core.aOpen with proxVec := [Fp2.one, Fp2.one] } } }

set_option maxRecDepth 8192 in
/-- Removing one M word and adding an A word preserves aggregate byte
length, but the native per-opening shape check rejects the writer. -/
theorem inTransport_refuses_equal_size_bad_openings :
    (encStage fStage (fDig 7) (fDig 8) equalSizeMalformed (fDig 9)).length = fStage.len ∧
    encodeInstalledJIn fHash fTag fStage equalSizeMalformed (fDig 77) (fDig 7) (fDig 8) (fDig 9) =
      .error "token I/O wire: opening shape" := by
  exact ⟨rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises wrong := wrong = false
  honestAccepts wrong := probe wrong = .ok (fSeg, fDig 77, fDig 9)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨false, rfl, inTransport_accepts_fixture⟩

/-! ## Parametric `encodeInstalledJIn` / `decodeInstalledJIn` roundtrip (append-only) -/

private theorem jOutColumnsLimit_val (count rows depth lim : ℕ)
    (h : OutWire.jOutColumnsLimit count rows depth = .ok lim) :
    lim = count * (8 + (rows * 8 + 32) + 32 * depth) ∧ 2 ^ depth ≤ 2 ^ 64 := by
  unfold OutWire.jOutColumnsLimit at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  have hle : depth ≤ 30 := by omega
  have hd64 : 2 ^ depth ≤ 2 ^ 64 := by
    calc 2 ^ depth ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hle
      _ ≤ 2 ^ 64 := by decide
  exact ⟨(Except.ok.inj h).symm, hd64⟩

private theorem rdU32_leBytes_in (n : ℕ) (hn : n < 2 ^ 32) (rest : List UInt8) :
    ZK60.J.Blk.rdU32 (leBytes 4 n ++ rest) = .ok (n, rest) := by
  unfold ZK60.J.Blk.rdU32
  rw [Block.Rd.bnd_of_ok (rdBytes_enc (leBytes 4 n) rest 4 (leBytes_length 4 n)),
    leNat_leBytes, Nat.mod_eq_of_lt (by simpa using hn)]
  rfl

private theorem restoreEnc_gen (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Group) (cap : ℕ) (root : Dig) (clear packed rest : List UInt8)
    (hd : groupAt g i = some d) (hc : groupBound d = .ok cap)
    (hclr : clear.length = d.clear) (hcap : packed.length ≤ cap) (hU32 : packed.length < 2 ^ 32) :
    groupRead H tag g i root.toList (clear ++ (leBytes 4 packed.length ++ (packed ++ rest))) =
      (RetainedFrontier.expand H tag d.columns root packed).map (fun ws => (clear ++ ws, rest)) := by
  unfold groupRead
  simp only [hd, digOf?_toList, Bind.bind, Except.bind, ZK60.J.Blk.rdRestore, hc]
  rw [Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ hclr), Block.Rd.bnd_of_ok (rdU32_leBytes_in _ hU32 _),
    Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := cap < packed.length) _ (Nat.not_lt.mpr hcap)),
    Block.Rd.bnd_of_ok (rdBytes_enc _ _ _ rfl)]
  cases RetainedFrontier.expand H tag d.columns root packed <;> rfl

private theorem groupPack_restores (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Group) (hd : groupAt g i = some d)
    (clearBytes restCols compact : List UInt8) (c : Column) (root : Dig)
    (hclr : clearBytes.length = d.clear) (hcan : ColCanon c)
    (hj : c.j < 2 ^ d.columns.depth) (hrows : c.col.length = d.columns.rows)
    (hpath : c.path.length = d.columns.depth)
    (hroot : foldPath H tag (saltLeaf H tag (colDigest H tag c.col) c.salt) c.j c.path = root)
    (hp : groupPack H tag d (clearBytes ++ (encColumn c ++ restCols)) = .ok compact) :
    ∀ suffix, groupRead H tag g i root.toList (compact ++ suffix) =
      .ok (clearBytes ++ (encColumn c ++ restCols), suffix) := by
  intro suffix
  unfold groupPack at hp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
  obtain ⟨extent, hext, ⟨clr, native⟩, htake, hp⟩ := hp
  have htake' := takeAppend clearBytes (encColumn c ++ restCols) hclr
  rw [htake'] at htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj htake)
  split at hp
  · cases hp
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
    obtain ⟨⟨first, rem⟩, hcol, packed, hpack, hp⟩ := hp
    split at hp
    · cases hp
    · rename_i h32
      have hcompact : compact = clearBytes ++ leBytes 4 packed.length ++ packed := by
        simpa [pure, Except.pure] using (Except.ok.inj hp).symm
      have hd64 := (jOutColumnsLimit_val d.columns.count d.columns.rows d.columns.depth extent hext).2
      have hcol' := Block.rdColumn_enc d.columns.rows (2 ^ d.columns.depth) d.columns.depth c
        hcan hj hd64 hrows hpath restCols
      rw [hcol'] at hcol
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hcol)
      rw [hroot] at hpack
      have hcap := RetainedFrontier.pack_within_native_extent H tag d.columns root
        (encColumn c ++ restCols) packed extent hext hpack
      have hexp := RetainedFrontier.expand_of_pack H tag d.columns root
        (encColumn c ++ restCols) packed hpack
      have hlt32 : packed.length < 2 ^ 32 := Nat.lt_of_not_ge h32
      rw [hcompact]
      simp only [List.append_assoc]
      rw [restoreEnc_gen H tag g i d extent root clearBytes packed suffix hd hext hclr hcap hlt32, hexp]
      rfl

private theorem flatMap_const_len {α β : Type} (f : α → List β) (k : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
    omega

private theorem encFp2s_len_in (v : List Fp2) : (encFp2s v).length = v.length * 16 :=
  flatMap_const_len Fp2.toBytes 16 v (fun x _ => Block.fp2_toBytes_length x)

private theorem encCol_len_in (c : Column) (rows depth : ℕ)
    (hr : c.col.length = rows) (hp : c.path.length = depth) :
    (encColumn c).length = 8 + (rows * 8 + 32) + 32 * depth := by
  have h1 : (c.col.flatMap Fp.toBytes).length = rows * 8 := by
    rw [← hr]
    exact flatMap_const_len Fp.toBytes 8 c.col (fun x _ => by simp [Fp.toBytes, le64_length])
  have h2 : (c.path.flatMap (fun d => d.toList)).length = depth * 32 := by
    rw [← hp]
    exact flatMap_const_len (fun d : Dig => d.toList) 32 c.path (fun d _ => d.2)
  have hs : c.salt.toList.length = 32 := c.salt.2
  simp only [encColumn, List.length_append, le64_length, h1, h2, hs]
  omega

private theorem encSlots_len_aux :
    ∀ (ps : List SlotProof) (ss : List (ℕ × ℕ × ℕ)) (ts : List ℕ),
      ps.length = ss.length → ss.length = ts.length →
      (∀ (i : ℕ) (p : SlotProof) (s : ℕ × ℕ × ℕ) (t : ℕ), ps[i]? = some p → ss[i]? = some s →
        ts[i]? = some t → p.rounds.length = s.1 + s.2.1 ∧ (∀ r ∈ p.rounds, r.length = s.2.2 + 1) ∧ p.terms.length = t) →
      (ps.flatMap encSlot).length = ((ss.zip ts).map Block.slotLen).sum
  | [], [], [], _, _, _ => rfl
  | p :: ps, s :: ss, t :: ts, h1, h2, h => by
    have h0 := h 0 p s t rfl rfl rfl
    have hr : (p.rounds.flatMap encFp2s).length = (s.1 + s.2.1) * ((s.2.2 + 1) * 16) := by
      rw [← h0.1]
      exact flatMap_const_len encFp2s ((s.2.2 + 1) * 16) p.rounds (fun r hr' => by rw [encFp2s_len_in, h0.2.1 r hr'])
    have ht : (encFp2s p.terms).length = t * 16 := by rw [encFp2s_len_in, h0.2.2]
    have hslot : (encSlot p).length = Block.slotLen (s, t) := by
      simp only [encSlot, Block.slotLen, List.length_append, Block.fp2_toBytes_length, hr, ht]
      ring
    have ih := encSlots_len_aux ps ss ts (by simpa using h1) (by simpa using h2)
      (fun i p' s' t' hp hs ht' => h (i + 1) p' s' t' hp hs ht')
    simp only [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_append, hslot, ih]
  | [], _ :: _, _, h1, _, _ => by cases h1
  | _ :: _, [], _, h1, _, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2, _ => by cases h2

private theorem rdJHeader_in_enc (binding start : Dig) (rest : List UInt8) :
    ZK60.J.Blk.rdJHeader (blocks + 2) 0 binding start
      (ZK60.J.Blk.jMagic ++ (binding.toList ++ (le64 (UInt64.ofNat segments) ++
        (le64 (UInt64.ofNat 0) ++ (start.toList ++ rest))))) = .ok ((), rest) := by
  unfold ZK60.J.Blk.rdJHeader
  rw [Block.Rd.bnd_of_ok (Block.Rd.guard_enc (c := blocks + 2 ≤ 0) _ (by decide)),
    Block.Rd.bnd_of_ok (rdBytes_enc ZK60.J.Blk.jMagic _ 8 rfl),
    Block.Rd.bnd_of_ok (rdDig_enc binding _),
    Block.Rd.bnd_of_ok (rdU64_enc _ _),
    Block.Rd.bnd_of_ok (rdU64_enc _ _),
    Block.Rd.bnd_of_ok (rdDig_enc start _)]
  exact Block.Rd.guard_enc _ (by simp [segments])

/-- First column of an opening authenticates its Merkle path to `root` and lies within `2 ^ depth`. -/
def FirstColRoot (H : HIn → Dig) (tag : MTag) (depth : ℕ) (cols : List Column) (root : Dig) : Prop :=
  ∃ c cs, cols = c :: cs ∧ c.j < 2 ^ depth ∧
    foldPath H tag (saltLeaf H tag (colDigest H tag c.col) c.salt) c.j c.path = root

/-- **Parametric IN-C wire roundtrip**: for any hash `H`, tags `tag`, stage geometry `g`,
canonical shaped segment `s` whose four opening groups' first columns authenticate to
`s.core.maskRoot`, `s.core.aRoot`, `s.core.hRoot`, and the statement's `incoming` token root
(kept distinct from the bound J `root`), every accepted `encodeInstalledJIn` frame decodes back
via `decodeInstalledJIn` to `(s, root, endTag)`. -/
theorem decodeInstalledJIn_of_encode (H : HIn → Dig) (tag : MTag) (g : StageGeom) (s : StageSeg)
    (incoming root binding start endTag : Dig) (wire : List UInt8)
    (hgt : g.g.slots.length = g.g.terms.length)
    (hdom : g.g.maskDom ≤ 2 ^ 64) (henc : g.g.blk.encCols ≤ 2 ^ 64)
    (hcan : CoreCanon s.core) (hsh : CoreShape g.g s.core)
    (hcl : List.Forall₂ CloseOk g.closes s.closes)
    (hM0 : FirstColRoot H tag g.g.maskPath s.core.maskOpen.columns s.core.maskRoot)
    (hA0 : FirstColRoot H tag g.g.blk.path s.core.aOpen.columns s.core.aRoot)
    (hH0 : FirstColRoot H tag g.g.blk.path s.core.hOpen.columns s.core.hRoot)
    (hT0 : ∀ d k r oT, g.closes = [(d, k, r)] → s.closes = [oT] →
      FirstColRoot H tag d.path oT.columns incoming)
    (h : encodeInstalledJIn H tag g s root binding start endTag = .ok wire) :
    decodeInstalledJIn H tag g incoming binding start wire = .ok (s, root, endTag) := by
  unfold encodeInstalledJIn at h
  split at h
  · cases h
  · rename_i hgeomNot
    have hgeom : jInWireGeomOk g = true := by simpa using hgeomNot
    simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨_, hVal, h⟩ := h
    split at h
    · cases h
    · rename_i hPlainLenNot
      have hPlainLen : (encStage g binding start s endTag).length = g.len := by simpa using hPlainLenNot
      simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
      obtain ⟨⟨header, afterHeader⟩, hTakeH, ⟨body, afterBody⟩, hTakeB, ⟨packed, afterPacked⟩, hWrite,
        ⟨trailer, ending⟩, hTakeT, h⟩ := h
      split at h
      · cases h
      · rename_i hFinNot
        have hFinParts : ending = [] ∧ (inEnvelope header body packed trailer root).length ≤ jInWireLimit g := by
          simpa [Bool.or_eq_true] using hFinNot
        have hWireLim : ¬ jInWireLimit g < (inEnvelope header body packed trailer root).length :=
          Nat.not_lt.mpr hFinParts.2
        have hWireEq : wire = inEnvelope header body packed trailer root := by
          simpa [pure, Except.pure] using (Except.ok.inj h).symm
        subst hWireEq
        have hgeomParts : g.total = segments ∧ g.index = 0 ∧ g.magic = ZK60.J.Blk.jMagic ∧
            g.hasB = false ∧ g.closes.length = 1 := by
          simpa [jInWireGeomOk] using hgeom
        obtain ⟨hTot, hIdx, hMag, hHasB, hClLen⟩ := hgeomParts
        obtain ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩ := hsh
        cases hClEq : g.closes with
        | nil => simp [hClEq] at hClLen
        | cons clSpec clRest =>
          cases clRest with
          | cons _ _ => simp [hClEq] at hClLen
          | nil =>
            rcases clSpec with ⟨dT, kT, rT⟩
            rw [hClEq] at hcl
            cases hSClEq : s.closes with
            | nil => rw [hSClEq] at hcl; cases hcl
            | cons oT sClRest =>
              cases sClRest with
              | cons _ _ =>
                rw [hSClEq] at hcl
                cases (List.forall₂_cons.mp hcl).2
              | nil =>
                have hclT : CloseOk (dT, kT, rT) oT := by
                  rw [hSClEq] at hcl
                  exact (List.forall₂_cons.mp hcl).1
                have hBNone : s.bRoot = none := by
                  cases hbr : s.bRoot with
                  | none => rfl
                  | some b =>
                    unfold validateStageWireShape at hVal
                    dsimp only at hVal
                    split_ifs at hVal with h1 h2 h3
                    simp [hbr, hHasB] at h3
                -- Decompose encStage g binding start s endTag
                let headBytes := g.magic ++ (binding.toList ++ (le64 (UInt64.ofNat g.total) ++
                  (le64 (UInt64.ofNat g.index) ++ start.toList)))
                let bodyBytes := s.core.aRoot.toList ++ (s.core.hRoot.toList ++
                  (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot))
                let plainM := encMask s.core.maskOpen
                let plainA := encHiding s.core.aOpen
                let plainH := encHiding s.core.hOpen
                let plainT := encHiding oT
                have hStageEq : encStage g binding start s endTag =
                    headBytes ++ (bodyBytes ++ (plainM ++ (plainA ++ (plainH ++ (plainT ++ endTag.toList))))) := by
                  simp [encStage, encCore, headBytes, bodyBytes, plainM, plainA, plainH, plainT,
                    hBNone, encOpt, hSClEq, List.append_assoc]
                have hHeadLen : headBytes.length = ZK60.J.Blk.runHeader := by
                  simp only [headBytes, List.length_append, hMag, le64_length, ZK60.J.Blk.runHeader]
                  have hb : binding.toList.length = 32 := binding.2
                  have hs : start.toList.length = 32 := start.2
                  have hm : ZK60.J.Blk.jMagic.length = 8 := rfl
                  omega
                have hSlotsLen : (s.core.slots.flatMap encSlot).length = g.g.slotsLen := by
                  exact encSlots_len_aux s.core.slots g.g.slots g.g.terms hsl hgt hslot
                have hBodyLen : bodyBytes.length = jInWirePrefix g - ZK60.J.Blk.runHeader := by
                  simp only [bodyBytes, List.length_append, hSlotsLen, jInWirePrefix]
                  have ha : s.core.aRoot.toList.length = 32 := s.core.aRoot.2
                  have hh : s.core.hRoot.toList.length = 32 := s.core.hRoot.2
                  have hm : s.core.maskRoot.toList.length = 32 := s.core.maskRoot.2
                  omega
                rw [hStageEq] at hTakeH
                rw [takeAppend headBytes _ hHeadLen] at hTakeH
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeH)
                rw [takeAppend bodyBytes _ hBodyLen] at hTakeB
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hTakeB)
                -- Unpack writeGroups [0, 1, 2, 3]
                unfold writeGroups at hWrite
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite
                obtain ⟨_, h0d, e0, he0, ⟨p0, r0⟩, ht0, c0, hc0,
                  ⟨o1, tr1⟩, hWrite1, hW0⟩ := hWrite
                obtain rfl := Except.ok.inj h0d
                unfold writeGroups at hWrite1
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite1
                obtain ⟨_, h1d, e1, he1, ⟨p1, r1⟩, ht1, c1, hc1,
                  ⟨o2, tr2⟩, hWrite2, hW1⟩ := hWrite1
                obtain rfl := Except.ok.inj h1d
                unfold writeGroups at hWrite2
                simp only [groupAt, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite2
                obtain ⟨_, h2d, e2, he2, ⟨p2, r2⟩, ht2, c2, hc2,
                  ⟨o3, tr3⟩, hWrite3, hW2⟩ := hWrite2
                obtain rfl := Except.ok.inj h2d
                unfold writeGroups at hWrite3
                simp only [groupAt, hClEq, ZK60.ProtocolClassify.ex_bind_ok_iff] at hWrite3
                obtain ⟨_, h3d, e3, he3, ⟨p3, r3⟩, ht3, c3, hc3,
                  ⟨o4, tr4⟩, hWrite4, hW3⟩ := hWrite3
                obtain rfl := Except.ok.inj h3d
                have hW4 : o4 = [] ∧ tr4 = r3 := by
                  simpa [writeGroups] using (Except.ok.inj hWrite4).symm
                rcases hW4 with ⟨rfl, htr4⟩
                have hP3 : o3 = c3 ++ [] ∧ tr3 = r3 := by
                  simpa [pure, Except.pure, htr4] using (Except.ok.inj hW3).symm
                rcases hP3 with ⟨rfl, htr3⟩
                have hP2 : o2 = c2 ++ (c3 ++ []) ∧ tr2 = r3 := by
                  simpa [pure, Except.pure, htr3] using (Except.ok.inj hW2).symm
                rcases hP2 with ⟨rfl, htr2⟩
                have hP1 : o1 = c1 ++ (c2 ++ (c3 ++ [])) ∧ tr1 = r3 := by
                  simpa [pure, Except.pure, htr2] using (Except.ok.inj hW1).symm
                rcases hP1 with ⟨rfl, htr1⟩
                have hP0 : packed = c0 ++ (c1 ++ (c2 ++ (c3 ++ []))) ∧ afterPacked = r3 := by
                  simpa [pure, Except.pure, htr1] using (Except.ok.inj hW0).symm
                rcases hP0 with ⟨rfl, hap⟩
                rw [hap] at hTakeT
                -- Compute exact lengths of plainM, plainA, plainH, plainT
                have hMLen : plainM.length = 2 * g.g.maskVec * 16 + e0 := by
                  have hv0 := (jOutColumnsLimit_val _ _ _ _ he0).1
                  have hmc' : (s.core.maskOpen.columns.flatMap encColumn).length = e0 := by
                    rw [hv0, ← hmc]
                    exact flatMap_const_len encColumn _ s.core.maskOpen.columns (fun col hc =>
                      encCol_len_in col g.g.mRows g.g.maskPath (hmcol col hc).2.1 (hmcol col hc).2.2)
                  simp only [plainM, encMask, List.length_append, encFp2s_len_in, hmq, hmp, hmc']
                  omega
                have hALen : plainA.length = (g.g.aGroups + 1) * g.g.blk.vec * 16 + e1 := by
                  have hv1 := (jOutColumnsLimit_val _ _ _ _ he1).1
                  have haSh := hah s.core.aOpen (by simp)
                  have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                    rw [← haG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, haSh.2.1 v hv])
                  have hac : (s.core.aOpen.columns.flatMap encColumn).length = e1 := by
                    rw [hv1, ← haSh.2.2.1]
                    exact flatMap_const_len encColumn _ s.core.aOpen.columns (fun col hc =>
                      encCol_len_in col g.g.aRows g.g.blk.path (haR col hc) (haSh.2.2.2 col hc).2)
                  simp only [plainA, encHiding, List.length_append, hgv, encFp2s_len_in, haSh.1, hac]
                  ring
                have hHLen : plainH.length = (g.g.hGroups + 1) * g.g.blk.vec * 16 + e2 := by
                  have hv2 := (jOutColumnsLimit_val _ _ _ _ he2).1
                  have hhSh := hah s.core.hOpen (by simp)
                  have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                    rw [← hhG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, hhSh.2.1 v hv])
                  have hhc : (s.core.hOpen.columns.flatMap encColumn).length = e2 := by
                    rw [hv2, ← hhSh.2.2.1]
                    exact flatMap_const_len encColumn _ s.core.hOpen.columns (fun col hc =>
                      encCol_len_in col g.g.hRows g.g.blk.path (hhR col hc) (hhSh.2.2.2 col hc).2)
                  simp only [plainH, encHiding, List.length_append, hgv, encFp2s_len_in, hhSh.1, hhc]
                  ring
                have hTLen : plainT.length = (kT + 1) * dT.vec * 16 + e3 := by
                  have hv3 := (jOutColumnsLimit_val _ _ _ _ he3).1
                  have htSh : Block.HidingShape dT kT rT oT := hclT.2.1
                  have hgv : (oT.groupVecs.flatMap encFp2s).length = kT * (dT.vec * 16) := by
                    rw [← htSh.1]
                    exact flatMap_const_len encFp2s (dT.vec * 16) oT.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, htSh.2.1 v hv])
                  have htc : (oT.columns.flatMap encColumn).length = e3 := by
                    rw [hv3, ← htSh.2.2.2.1]
                    exact flatMap_const_len encColumn _ oT.columns (fun col hc =>
                      encCol_len_in col rT dT.path (htSh.2.2.2.2 col hc).2.1 (htSh.2.2.2.2 col hc).2.2)
                  simp only [plainT, encHiding, List.length_append, hgv, encFp2s_len_in, htSh.2.2.1, htc]
                  ring
                rw [takeAppend plainM _ hMLen] at ht0
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht0)
                rw [takeAppend plainA _ hALen] at ht1
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht1)
                rw [takeAppend plainH _ hHLen] at ht2
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht2)
                rw [takeAppend plainT _ hTLen] at ht3
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht3)
                have hEndLen : endTag.toList.length = 32 := endTag.2
                have hTakeEnd := takeAppend endTag.toList [] hEndLen
                simp only [List.append_nil] at hTakeEnd
                rw [hTakeEnd] at hTakeT
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Except.ok.inj hTakeT)
                -- Restore each of the 4 retained groups via groupPack_restores
                obtain ⟨cm, cms, hcmEq, hcmJ, hcmRoot⟩ := hM0
                have hMClr : (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox).length = 2 * g.g.maskVec * 16 := by
                  simp only [List.length_append, encFp2s_len_in, hmq, hmp]; omega
                have hMEq : plainM = (encFp2s s.core.maskOpen.q ++ encFp2s s.core.maskOpen.prox) ++
                    (encColumn cm ++ cms.flatMap encColumn) := by
                  simp [plainM, encMask, hcmEq, List.append_assoc]
                have hcmMem : cm ∈ s.core.maskOpen.columns := by rw [hcmEq]; exact List.mem_cons_self
                have hReadM := groupPack_restores H tag g 0 _ rfl _ _ c0 cm s.core.maskRoot
                  hMClr (hcan.2.1.2.2 cm hcmMem) hcmJ
                  (hmcol cm hcmMem).2.1 (hmcol cm hcmMem).2.2 hcmRoot
                  (by rw [← hMEq]; exact hc0)
                obtain ⟨ca, cas, hcaEq, hcaJ, hcaRoot⟩ := hA0
                have haSh := hah s.core.aOpen (by simp)
                have hAClr : (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec).length =
                    (g.g.aGroups + 1) * g.g.blk.vec * 16 := by
                  have hgv : (s.core.aOpen.groupVecs.flatMap encFp2s).length = g.g.aGroups * (g.g.blk.vec * 16) := by
                    rw [← haG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.aOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, haSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, haSh.1]; ring
                have hAEq : plainA = (s.core.aOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.aOpen.proxVec) ++
                    (encColumn ca ++ cas.flatMap encColumn) := by
                  simp [plainA, encHiding, hcaEq, List.append_assoc]
                have hcaMem : ca ∈ s.core.aOpen.columns := by rw [hcaEq]; exact List.mem_cons_self
                have hReadA := groupPack_restores H tag g 1 _ rfl _ _ c1 ca s.core.aRoot
                  hAClr (hcan.2.2.1.2.2 ca hcaMem) hcaJ
                  (haR ca hcaMem) (haSh.2.2.2 ca hcaMem).2 hcaRoot
                  (by rw [← hAEq]; exact hc1)
                obtain ⟨ch, chs, hchEq, hchJ, hchRoot⟩ := hH0
                have hhSh := hah s.core.hOpen (by simp)
                have hHClr : (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec).length =
                    (g.g.hGroups + 1) * g.g.blk.vec * 16 := by
                  have hgv : (s.core.hOpen.groupVecs.flatMap encFp2s).length = g.g.hGroups * (g.g.blk.vec * 16) := by
                    rw [← hhG]
                    exact flatMap_const_len encFp2s (g.g.blk.vec * 16) s.core.hOpen.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, hhSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, hhSh.1]; ring
                have hHEq : plainH = (s.core.hOpen.groupVecs.flatMap encFp2s ++ encFp2s s.core.hOpen.proxVec) ++
                    (encColumn ch ++ chs.flatMap encColumn) := by
                  simp [plainH, encHiding, hchEq, List.append_assoc]
                have hchMem : ch ∈ s.core.hOpen.columns := by rw [hchEq]; exact List.mem_cons_self
                have hReadH := groupPack_restores H tag g 2 _ rfl _ _ c2 ch s.core.hRoot
                  hHClr (hcan.2.2.2.2.2 ch hchMem) hchJ
                  (hhR ch hchMem) (hhSh.2.2.2 ch hchMem).2 hchRoot
                  (by rw [← hHEq]; exact hc2)
                obtain ⟨ct, cts, hctEq, hctJ, hctRoot⟩ := hT0 dT kT rT oT hClEq hSClEq
                have htSh : Block.HidingShape dT kT rT oT := hclT.2.1
                have hTClr : (oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec).length =
                    (kT + 1) * dT.vec * 16 := by
                  have hgv : (oT.groupVecs.flatMap encFp2s).length = kT * (dT.vec * 16) := by
                    rw [← htSh.1]
                    exact flatMap_const_len encFp2s (dT.vec * 16) oT.groupVecs
                      (fun v hv => by rw [encFp2s_len_in, htSh.2.1 v hv])
                  simp only [List.length_append, hgv, encFp2s_len_in, htSh.2.2.1]; ring
                have hTEq : plainT = (oT.groupVecs.flatMap encFp2s ++ encFp2s oT.proxVec) ++
                    (encColumn ct ++ cts.flatMap encColumn) := by
                  simp [plainT, encHiding, hctEq, List.append_assoc]
                have hctMem : ct ∈ oT.columns := by rw [hctEq]; exact List.mem_cons_self
                have hReadT := groupPack_restores H tag g 3
                  ⟨(kT + 1) * dT.vec * 16, ⟨dT.checks, rT, dT.path⟩⟩ (by simp [groupAt, hClEq]) _ _ c3 ct incoming
                  hTClr (hclT.1.2.2 ct hctMem) hctJ
                  (htSh.2.2.2.2 ct hctMem).2.1 (htSh.2.2.2.2 ct hctMem).2.2 hctRoot
                  (by rw [← hTEq]; exact hc3)
                -- Now run decodeInstalledJIn
                have hEnv : inEnvelope headBytes bodyBytes (c0 ++ (c1 ++ (c2 ++ (c3 ++ [])))) endTag.toList root =
                    headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))))) := by
                  simp [inEnvelope, List.append_assoc]
                have hHeadRd : ZK60.J.Blk.rdJHeader (blocks + 2) 0 binding start
                    (headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList))))))) =
                    .ok ((), root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))))) := by
                  have hHForm : headBytes = ZK60.J.Blk.jMagic ++ (binding.toList ++
                      (le64 (UInt64.ofNat segments) ++ (le64 (UInt64.ofNat 0) ++ start.toList))) := by
                    simp [headBytes, hMag, hTot, hIdx]
                  rw [hHForm]
                  simp only [List.append_assoc]
                  exact rdJHeader_in_enc binding start _
                have hJRoot : ZK60.J.Run.jDigOf root.toList = .ok root := by
                  simp [ZK60.J.Run.jDigOf]
                have hDecOpens : ZK60.J.Run.jDecOpens (groupRead H tag g) 0
                    [s.core.maskRoot.toList, s.core.aRoot.toList, s.core.hRoot.toList, incoming.toList]
                    (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList)))) =
                    .ok (plainM ++ (plainA ++ (plainH ++ (plainT ++ []))), endTag.toList) := by
                  simp only [ZK60.J.Run.jDecOpens, Bind.bind, Except.bind,
                    hReadM, ← hMEq, hReadA, ← hAEq, hReadH, ← hHEq, hReadT, ← hTEq]
                have hShFull : CoreShape g.g s.core :=
                  ⟨hsl, hslot, hmq, hmp, hmc, hmcol, hah, haG, hhG, haR, hhR⟩
                have hDecStage : decodeStage g binding start (encStage g binding start s endTag) = .ok (s, endTag) :=
                  decodeStage_enc g hgt hdom henc (by rw [hMag]; rfl) binding start s endTag hcan hShFull
                    (by rw [hBNone, hHasB]; rfl) (by rw [hClEq, hSClEq]; exact List.Forall₂.cons hclT .nil) hPlainLen
                have hRebuilt : (headBytes ++ (root.toList ++ (bodyBytes ++ (c0 ++ (c1 ++ (c2 ++ (c3 ++ endTag.toList))))))).take
                    ZK60.J.Blk.runHeader ++ (bodyBytes ++ ((plainM ++ (plainA ++ (plainH ++ (plainT ++ [])))) ++ endTag.toList)) =
                    encStage g binding start s endTag := by
                  rw [List.take_left' hHeadLen, hStageEq]
                  simp [List.append_assoc]
                unfold decodeInstalledJIn decodeJointIn
                rw [hEnv] at hWireLim ⊢
                simp only [hgeom, Bool.true_eq_false, ↓reduceIte, hWireLim, hHeadRd,
                  takeAppend root.toList _ root.2, hJRoot, takeAppend bodyBytes _ hBodyLen,
                  Bind.bind, Except.bind]
                have hTakeA : jTake 32 bodyBytes =
                    .ok (s.core.aRoot.toList, s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) :=
                  takeAppend s.core.aRoot.toList _ s.core.aRoot.2
                have hTakeH' : jTake 32 (s.core.hRoot.toList ++ (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot)) =
                    .ok (s.core.hRoot.toList, s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) :=
                  takeAppend s.core.hRoot.toList _ s.core.hRoot.2
                have hTakeM' : jTake 32 (s.core.maskRoot.toList ++ s.core.slots.flatMap encSlot) =
                    .ok (s.core.maskRoot.toList, s.core.slots.flatMap encSlot) :=
                  takeAppend s.core.maskRoot.toList _ s.core.maskRoot.2
                simp only [hTakeA, hTakeH', hTakeM', hDecOpens, hTakeEnd, ne_eq, not_true_eq_false, ↓reduceIte,
                  hRebuilt, hDecStage]

end ZK60.Lib.SegmentRun.JHonest.InWire
