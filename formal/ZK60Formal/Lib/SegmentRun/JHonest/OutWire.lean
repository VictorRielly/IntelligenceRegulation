/- Native OUT-C transport over the existing stage and attached-proof readers. -/
import ZK60Formal.JRunProf
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.OutWire

/-! ## OUT-C compact endpoint transport -/

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J
open ZK60.J.Run (jTake jDecOpens)

/-- `decode_joint_out` at the installed OUT-C index: retained M/A/H,
one exact-size attached joint proof, then the native trailer and no
trailing bytes. Retained opening and attached-proof codecs are local
components, as in the existing `decodeJointIn`. The ordinary stage
decoder still checks the reconstructed clear transport. -/
def decodeJOutEndpoint {Proof : Type} (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (proofDec : List UInt8 → Except String Proof)
    (binding start : Dig) (bytes : List UInt8) : Except String (StageSeg × Proof × Dig) :=
  if geomOk = false then .error "joint endpoint geometry does not match installed stage" else
  if limit < bytes.length then .error "joint endpoint exceeds its geometry" else
  ZK60.J.Blk.rdJHeader (blocks + 2) outIndex binding start bytes >>= fun hr =>
  jTake (pfx - ZK60.J.Blk.runHeader) hr.2 >>= fun body =>
  jTake 32 body.1 >>= fun pa =>
  jTake 32 pa.2 >>= fun ph =>
  jTake 32 ph.2 >>= fun pm =>
  jDecOpens opDec 0 [pm.1, pa.1, ph.1] body.2 >>= fun po =>
  jTake jointSize po.2 >>= fun att =>
  proofDec att.1 >>= fun proof =>
  jTake segTrailer att.2 >>= fun pt =>
  if pt.2 ≠ [] then .error "trailing joint endpoint bytes" else
  decodeStage g binding start (bytes.take ZK60.J.Blk.runHeader ++ (body.1 ++ (po.1 ++ pt.1))) >>= fun r =>
  .ok (r.1, proof, r.2)

/-- An accepted transport has the ordinary stage and trailer, plus an
attached proof decoded from a slice of the declared size. The proof and
the trailer belong to the same endpoint frame. -/
theorem decodeJOutEndpoint_spec {Proof : Type} (g : StageGeom) (geomOk : Bool)
    (pfx limit jointSize segTrailer : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8)
    (seg : StageSeg) (proof : Proof) (endTag : Dig)
    (h : decodeJOutEndpoint g geomOk pfx limit jointSize segTrailer opDec proofDec binding start bytes =
      .ok (seg, proof, endTag)) :
    ∃ plain raw, decodeStage g binding start plain = .ok (seg, endTag) ∧
      raw.length = jointSize ∧ proofDec raw = .ok proof := by
  unfold decodeJOutEndpoint at h
  split_ifs at h with hgeom hlim
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, po, _, att, hatt, pr, hproof, pt, _, h⟩ := h
  split_ifs at h with hend
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨r, hr, h⟩ := h
  have hlen : att.1.length = jointSize := by
    unfold jTake at hatt
    split at hatt
    · rename_i hb
      have e : att = (po.2.take jointSize, po.2.drop jointSize) := by simpa using hatt.symm
      rw [e, List.length_take, min_eq_left hb]
    · cases hatt
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, hr, hlen, hproof⟩

open ZK60.B6b.TowerExec (JointGeo LaterP LaterTail Shp jointWireLen decodeJoint)

/-- The installed Shield 3B J wire geometry from `JointConfig::SHIELD_3B`
and `JointTower::wire_shapes`. In order: bound source, W2, W3, BASE. -/
def shield3bOutJointGeo : JointGeo :=
  ⟨⟨.joint, logicalRows, width, 275, 275, 20⟩,
    ⟨⟨.w2, 33, 2 ^ 14, 120, 120, 18⟩, ⟨.w3, 17, 2 ^ 10, 120, 120, 14⟩,
      ⟨.w4, 1, 2 ^ 11, 120, 120, 15⟩⟩⟩

theorem shield3bOutJointGeo_len : jointWireLen shield3bOutJointGeo = 648400 := by decide

/-- OUT-C's native geometry check. There is no old boundary root or
boundary opening and the public index is fixed by the 28-frame run. -/
def jOutWireGeomOk (g : StageGeom) : Bool :=
  decide (g.total = segments ∧ g.index = outIndex ∧ g.magic = ZK60.J.Blk.jMagic ∧ g.hasB = false) &&
    g.closes.isEmpty

/-- Build the OUT-C wire geometry from the same public layout as the
stage verifier, with the joint magic, index and lack of old B fields. -/
def jOutStageGeom (publicStage : OutcPub) (bLogN : ℕ) (dim : Dim) : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, mGeom (outcLay publicStage bLogN) dim outcAGroups outcHGroups,
    false, [], segments, outIndex⟩

theorem jOutStageGeom_ok (publicStage : OutcPub) (bLogN : ℕ) (dim : Dim) :
    jOutWireGeomOk (jOutStageGeom publicStage bLogN dim) = true := by
  simp [jOutWireGeomOk, jOutStageGeom]

def jOutWirePrefix (g : StageGeom) : ℕ := ZK60.J.Blk.runHeader + 3 * 32 + g.g.slotsLen

/-- From native `joint_limit`: one attached proof and four length bytes
per retained group. The out-stage groups are exactly M, A and H. -/
def jOutWireLimit (g : StageGeom) (J : JointGeo) : ℕ := g.len + jointWireLen J + 4 * 3

/-- The prefix counts only the header, the three roots and the slots.
The native ordinary suffix is precisely M, A, H and the end tag. -/
theorem jOutWirePrefix_split (g : StageGeom) (h : jOutWireGeomOk g = true) :
    g.len = jOutWirePrefix g + g.g.maskLen + g.g.blk.openingLen g.g.aGroups g.g.aRows +
      g.g.blk.openingLen g.g.hGroups g.g.hRows + 32 := by
  simp only [jOutWireGeomOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨_, _, _, hb⟩, hclose⟩ := h
  simp [StageGeom.len, jOutWirePrefix, ZK60.J.Blk.runHeader, hb, hclose]

/-- Keep the exact attached bytes as well as their parse. The tower
verifier `jointVerifyX` takes bytes and decodes them itself, so a caller
must not substitute a re-encoding or a different prefix of this frame. -/
structure DecodedOutAttachment where
  bytes : List UInt8
  first : LaterP
  tail : LaterTail

private def decodeJAttachment (J : JointGeo) (bytes : List UInt8) : Except String DecodedOutAttachment :=
  match decodeJoint J bytes with
  | some (first, tail) => .ok ⟨bytes, first, tail⟩
  | none => .error "bad attached joint proof"

/-- `Columns::native_len` on the installed 64-bit target. The bound
includes the index, words, salt and path of each native column; it does
not include the opening's clear vectors. -/
def jOutColumnsLimit (count rows depth : ℕ) : Except String ℕ :=
  if count = 0 ∨ rows = 0 ∨ 30 < depth then .error "unsupported tree geometry" else
  let payload := rows * 8 + 32
  if 2 ^ 64 ≤ payload then .error "column too large" else
  let n := count * (8 + payload + 32 * depth)
  if 2 ^ 64 ≤ n then .error "opening too large" else .ok n

/-- Restore a retained M/A/H opening using the existing bounded reader.
The compact length is bounded by native columns alone, as in
`Opening::decode`. Only root-keyed expansion stays a local hook. -/
def jOutRetainedRead (g : StageGeom)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (i : ℕ) (key raw : List UInt8) : Except String (List UInt8 × List UInt8) :=
  match i with
  | 0 => ZK60.J.Blk.rdRestore (2 * g.g.maskVec * 16)
      (jOutColumnsLimit g.g.maskChecks g.g.mRows g.g.maskPath) (expand 0 key) raw
  | 1 => ZK60.J.Blk.rdRestore ((g.g.aGroups + 1) * g.g.blk.vec * 16)
      (jOutColumnsLimit g.g.blk.checks g.g.aRows g.g.blk.path) (expand 1 key) raw
  | 2 => ZK60.J.Blk.rdRestore ((g.g.hGroups + 1) * g.g.blk.vec * 16)
      (jOutColumnsLimit g.g.blk.checks g.g.hRows g.g.blk.path) (expand 2 key) raw
  | _ => .error "unexpected OUT-C retained group"

/-- Mount the executable JointWire decoder at the OUT-C attachment, not
at a second frame. The only transport step still supplied is expansion
of the retained column/path records under the corresponding root. -/
def decodeJointOut (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (binding start : Dig) (bytes : List UInt8) : Except String (StageSeg × DecodedOutAttachment × Dig) :=
  decodeJOutEndpoint g (jOutWireGeomOk g) (jOutWirePrefix g) (jOutWireLimit g J) (jointWireLen J) 32
    (jOutRetainedRead g expand) (decodeJAttachment J) binding start bytes

theorem decodeJointOut_spec (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (binding start : Dig) (bytes : List UInt8) (seg : StageSeg) (proof : DecodedOutAttachment) (endTag : Dig)
    (h : decodeJointOut g J expand binding start bytes = .ok (seg, proof, endTag)) :
    ∃ plain, decodeStage g binding start plain = .ok (seg, endTag) ∧
      proof.bytes.length = jointWireLen J ∧ decodeJoint J proof.bytes = some (proof.first, proof.tail) := by
  obtain ⟨plain, raw, hplain, hlen, hproof⟩ := decodeJOutEndpoint_spec g (jOutWireGeomOk g)
    (jOutWirePrefix g) (jOutWireLimit g J) (jointWireLen J) 32 (jOutRetainedRead g expand) (decodeJAttachment J)
    binding start bytes seg proof endTag h
  cases hq : decodeJoint J raw with
  | none => simp [decodeJAttachment, hq] at hproof
  | some q =>
    obtain ⟨first, tail⟩ := q
    have e : proof = ⟨raw, first, tail⟩ := by simpa [decodeJAttachment, hq] using hproof.symm
    subst proof
    exact ⟨plain, hplain, hlen, hq⟩

/-- `RunSteps.decodeOut` argument order, for the run instance whose
joint verifier consumes the raw attachment. The same bytes have already
passed the `JointWire` reader before being returned to the verifier. -/
def decodeJointOutBytes (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (bytes : List UInt8) (binding start : Dig) : Option (StageSeg × List UInt8 × Dig) :=
  match decodeJointOut g J expand binding start bytes with
  | .ok (seg, att, endTag) => some (seg, att.bytes, endTag)
  | .error _ => none

/-- The `RunSteps` adapter hands its tower verifier exactly the checked
attachment, and accepts the same reconstructed ordinary stage and end
tag as the richer endpoint reader. -/
theorem decodeJointOutBytes_some (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (bytes : List UInt8) (binding start : Dig) (seg : StageSeg) (jointBytes : List UInt8) (endTag : Dig)
    (h : decodeJointOutBytes g J expand bytes binding start = some (seg, jointBytes, endTag)) :
    ∃ plain first tail, decodeStage g binding start plain = .ok (seg, endTag) ∧
      jointBytes.length = jointWireLen J ∧ decodeJoint J jointBytes = some (first, tail) := by
  cases hd : decodeJointOut g J expand binding start bytes with
  | error e => simp [decodeJointOutBytes, hd] at h
  | ok r =>
    obtain ⟨s, att, ending⟩ := r
    have hs := decodeJointOut_spec g J expand binding start bytes s att ending hd
    have eq : (seg, jointBytes, endTag) = (s, att.bytes, ending) := by
      simpa [decodeJointOutBytes, hd] using h.symm
    cases eq
    obtain ⟨plain, hplain, hlen, hproof⟩ := hs
    exact ⟨plain, att.first, att.tail, hplain, hlen, hproof⟩

/-! ## OUT-C envelope writer -/

/-- Use the ordinary endpoint encoding for the header, roots, slots and
trailer, and rewrite exactly its three opening slices through the
retained codecs. The joint payload is the bounded bytes emitted by the
attached prover, and goes before the trailer of this same frame. -/
def encodeInstalledJOut (g : StageGeom) (J : JointGeo)
    (opEnc : ℕ → List UInt8 → Except String (List UInt8))
    (s : StageSeg) (jointBytes : List UInt8) (binding start endTag : Dig) : Except String (List UInt8) := do
  if !jOutWireGeomOk g then .error "joint endpoint geometry does not match installed stage" else
  if s.bRoot.isSome || !s.closes.isEmpty then .error "unexpected OUT-C boundary root or close" else
  if jointBytes.length ≠ jointWireLen J then .error "joint attachment extent" else
  let plain := encStage g binding start s endTag
  if plain.length ≠ g.len then .error "ordinary endpoint encoded extent" else
  let leading ← jTake (jOutWirePrefix g) plain
  let m ← jTake g.g.maskLen leading.2
  let cm ← opEnc 0 m.1
  let a ← jTake (g.g.blk.openingLen g.g.aGroups g.g.aRows) m.2
  let ca ← opEnc 1 a.1
  let h ← jTake (g.g.blk.openingLen g.g.hGroups g.g.hRows) a.2
  let ch ← opEnc 2 h.1
  let endBytes ← jTake 32 h.2
  let out := leading.1 ++ cm ++ ca ++ ch ++ jointBytes ++ endBytes.1
  if !endBytes.2.isEmpty || decide (jOutWireLimit g J < out.length) then .error "joint endpoint encoded extent" else
    pure out

/-- The three retained fragments are keyed by M, A, H respectively.
This hypothesis is a property of one local retained codec on one
fragment with a suffix, not whole-frame decoding or acceptance. -/
def RetainedOpeningRoundTrip
    (opEnc : ℕ → List UInt8 → Except String (List UInt8))
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (i : ℕ) (key plain : List UInt8) : Prop :=
  ∀ compact, opEnc i plain = .ok compact →
    ∀ suffix, opDec i key (compact ++ suffix) = .ok (plain, suffix)

theorem jDecOpens_three
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (km ka kh m a h pm pa ph suffix : List UInt8)
    (hm : opDec 0 km (m ++ a ++ h ++ suffix) = .ok (pm, a ++ h ++ suffix))
    (ha : opDec 1 ka (a ++ h ++ suffix) = .ok (pa, h ++ suffix))
    (hh : opDec 2 kh (h ++ suffix) = .ok (ph, suffix)) :
    jDecOpens opDec 0 [km, ka, kh] (m ++ a ++ h ++ suffix) = .ok (pm ++ pa ++ ph, suffix) := by
  simp only [List.append_assoc] at hm ha
  simp [jDecOpens, hm, ha, hh, Bind.bind, Except.bind, List.append_assoc]

/-! ## Transport diagnostic (small public geometry, not a proof acceptance) -/

open ZK60.B6b.TowerExec (jointMagic)

private def testRoot (v : UInt8) : Dig := ⟨List.replicate 32 v, by simp⟩

private def testShape : Shp := ⟨.joint, 1, 1, 0, 0, 0⟩

private def testJoint : JointGeo :=
  ⟨testShape, ⟨testShape.withRole .w2, testShape.withRole .w3, testShape.withRole .w4⟩⟩

private def testStage : StageGeom :=
  ⟨ZK60.J.Blk.jMagic, ⟨[(0, 0, 1)], [1], 1, 1, 1, 0, 1, ⟨1, 1, 1, 0⟩, 0, 1, 0, 1, 0⟩,
    false, [], segments, outIndex⟩

private def testColumn (i : ℕ) : Column :=
  ⟨0, [Fp.new (UInt64.ofNat (i + 1))], testRoot (UInt8.ofNat (64 + i)), []⟩

private def testSegment : StageSeg :=
  ⟨none, ⟨testRoot 17, testRoot 34, testRoot 51, [⟨Fp2.one, [], [Fp2.zero]⟩],
    ⟨[Fp2.zero], [Fp2.one], [testColumn 0]⟩, ⟨[], [Fp2.one], [testColumn 1]⟩,
    ⟨[], [Fp2.zero], [testColumn 2]⟩⟩, []⟩

private def testProof : List UInt8 := jointMagic ++ List.replicate (jointWireLen testJoint - 8) 0

/-- The transport probe uses the concrete retained framing, substituting
a one-byte marker only for the column/path expansion. This does not
establish native multiproof expansion correspondence. -/
private def testEncode (i : ℕ) (plain : List UInt8) : Except String (List UInt8) := do
  let p ← jTake (if i = 0 then 32 else 16) plain
  if p.2 = encColumn (testColumn i) then
    pure (p.1 ++ [1, 0, 0, 0, UInt8.ofNat (i + 1)])
  else .error "wrong native fixture column"

private def testExpand (i : ℕ) (key compact : List UInt8) : Except String (List UInt8) :=
  let keys := [testRoot 51, testRoot 17, testRoot 34]
  if key ≠ (keys.getD i (testRoot 0)).toList then .error "wrong retained key" else
  if compact = [UInt8.ofNat (i + 1)] then .ok (encColumn (testColumn i)) else .error "wrong retained marker"

private def probe (suffix : List UInt8) : Except String (StageSeg × List UInt8 × Dig × Dig × Dig) := do
  let bytes ← encodeInstalledJOut testStage testJoint testEncode testSegment testProof (testRoot 7) (testRoot 8) (testRoot 9)
  let (seg, attachment, endTag) ← decodeJointOut testStage testJoint testExpand (testRoot 7) (testRoot 8) (bytes ++ suffix)
  pure (seg, attachment.bytes, attachment.first.nextRoot, attachment.tail.base.maskRoot, endTag)

set_option maxRecDepth 8192 in
/-- The diagnostic reaches the ordinary stage and mounted joint decoder,
keeping both attachment ends separate from the nonzero stage trailer. -/
theorem outTransport_accepts_fixture : probe [] = .ok (testSegment, testProof, testRoot 0, testRoot 0, testRoot 9) := by first | rfl | decide +kernel

set_option maxRecDepth 8192 in
/-- The extra byte is within the loose envelope cap, so this reaches the
specific leftover rejection after the joint proof and the native trailer. -/
theorem outTransport_refuses_leftover_fixture : probe [0] = .error "trailing joint endpoint bytes" := by first | rfl | decide +kernel

private def oversizedColumnPayload : List UInt8 := List.replicate 49 207

/-- Only the selected section gets a 49-byte compact column, one byte
over its native column bound of 48. It remains below the old,
incorrect clear-plus-column bound. -/
private def oversizeEncode (target i : ℕ) (plain : List UInt8) : Except String (List UInt8) := do
  if i = target then
    let p ← jTake (if i = 0 then 32 else 16) plain
    pure (p.1 ++ [49, 0, 0, 0] ++ oversizedColumnPayload)
  else
    testEncode i plain

private def oversizeProbe (target : ℕ) : Except String Dig := do
  let bytes ← encodeInstalledJOut testStage testJoint (oversizeEncode target) testSegment testProof
    (testRoot 7) (testRoot 8) (testRoot 9)
  let (_, _, endTag) ← decodeJointOut testStage testJoint
    (fun i key compact =>
      if i = target then .error "oversized payload reached expansion" else testExpand i key compact)
    (testRoot 7) (testRoot 8) bytes
  pure endTag

set_option maxRecDepth 8192 in
/-- Reject each oversize retained section before expansion, even when
the enclosing frame is within its own limit. In each test other
sections retain their honest encodings. -/
theorem outTransport_refuses_oversized_columns_fixture :
    oversizeProbe 0 = .error "compact opening exceeds geometry" ∧
    oversizeProbe 1 = .error "compact opening exceeds geometry" ∧
    oversizeProbe 2 = .error "compact opening exceeds geometry" := by
  refine ⟨?_, ?_, ?_⟩ <;> first | rfl | decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List UInt8
  premises suffix := suffix = []
  honestAccepts suffix := probe suffix = .ok (testSegment, testProof, testRoot 0, testRoot 0, testRoot 9)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨[], rfl, outTransport_accepts_fixture⟩

/-- Geometry-only public inputs for the retained Shield 3B receipt. The
unused relation data is not a statement fixture or prover witness. -/
private def retainedLayoutPub : OutcPub where
  d := 3072
  dPad := 4096
  tPad := 128
  lt := 12
  limbs := 5
  c := 0
  ceps := 2439
  g0 := 127
  cn := 1024
  tn := 10
  wDelta := []
  wDigest := testRoot 0
  verdictRow := 124
  verdict := 0

/-- The public ordinary prefix and clear fragment counts coincide with
the read-only retained OUT-C envelope. The three compact lengths here
are observed counts, not asserted fixed lengths for other receipts. -/
theorem retainedOutc_envelope_counts :
    let g := jOutStageGeom retainedLayoutPub 19 ⟨256, 4352, 16384, 14⟩
    let m := 2 * g.g.maskVec * 16
    let a := (g.g.aGroups + 1) * g.g.blk.vec * 16
    let h := (g.g.hGroups + 1) * g.g.blk.vec * 16
    (jOutWirePrefix g, m, a, h) = (7096, 32768, 1183744, 417792) ∧
      jOutWirePrefix g + (m + 4 + 75488) + (a + 4 + 206624) + (h + 4 + 130096) = 2053620 ∧
      2053620 + jointWireLen shield3bOutJointGeo + 32 = 2702052 := by decide

/-- Helper exposing `decodeJointOut` when the underlying `decodeJOutEndpoint` steps succeed
and `decodeJoint J jointBytes = some (first, tail)` (append-only). -/
theorem decodeJointOut_of_eq (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (binding start : Dig) (bytes : List UInt8) (s : StageSeg)
    (jointBytes : List UInt8) (first : LaterP) (tail : LaterTail) (endTag : Dig)
    (hJoint : decodeJoint J jointBytes = some (first, tail))
    (hEnd : decodeJOutEndpoint g (jOutWireGeomOk g) (jOutWirePrefix g) (jOutWireLimit g J)
      (jointWireLen J) 32 (jOutRetainedRead g expand)
      (fun b => if b = jointBytes then .ok (DecodedOutAttachment.mk b first tail) else .error "")
      binding start bytes = .ok (s, DecodedOutAttachment.mk jointBytes first tail, endTag)) :
    decodeJointOut g J expand binding start bytes =
      .ok (s, DecodedOutAttachment.mk jointBytes first tail, endTag) := by
  unfold decodeJointOut
  unfold decodeJOutEndpoint at hEnd ⊢
  split_ifs at hEnd ⊢ with h1 h2
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hEnd
  obtain ⟨hr, hhr, body, hbody, pa, hpa, ph, hph, pm, hpm, po, hpo, att, hatt, pr, hpr, pt, hpt, hrest⟩ := hEnd
  split at hpr
  · rename_i hEq
    subst hEq
    have hpr' : pr = DecodedOutAttachment.mk att.1 first tail := (Except.ok.inj hpr).symm
    subst hpr'
    have hAtt : decodeJAttachment J att.1 = .ok (DecodedOutAttachment.mk att.1 first tail) := by
      simp [decodeJAttachment, hJoint]
    simp only [hhr, hbody, hpa, hph, hpm, hpo, hatt, hAtt, hpt, Bind.bind, Except.bind]
    exact hrest
  · cases hpr

end ZK60.Lib.SegmentRun.JHonest.OutWire
