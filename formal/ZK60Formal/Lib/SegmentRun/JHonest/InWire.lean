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

end ZK60.Lib.SegmentRun.JHonest.InWire
