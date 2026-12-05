/-
Assemble the receipt verifier from the deployed readers and original
J accept loop. This checker takes public inputs only, not producer
artifacts, private transcript cuts, or proof-generation callbacks.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.NativeWiring
import ZK60Formal.JRunBridge

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.WireVerify

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (jCfgV2 jCoreOf JParams)
open ZK60.B6b.TowerExec (BlockSrc FirstRungP FirstGeo Role SiteJ FirstBlock firstBlock JointCfg bindJoint
  firstJoint laterChain absorbTerminal decodeJoint jointVerifyX TermJ)

abbrev Layout (PublicBlock : Type) :=
  jSig BlockSrc (List UInt8) StageSeg StageSeg PublicBlock (List SiteJ) OutWire.DecodedOutAttachment

private abbrev Child := BlockSrc × Dig × List Fp2 × Tr

private def labelAt : ℕ → List (List TermJ × Fp2) → List SiteJ
  | _, [] => []
  | i, p :: ps => ⟨true, some i, p.2, p.1⟩ :: labelAt (i + 1) ps

private def labelSites (xs : List (List TermJ × Fp2)) : List SiteJ := labelAt 0 xs

private def claimPairs (sites : List SiteJ) : List (List TermJ × Fp2) :=
  sites.map (fun s => (s.terms, s.value))

/-- The verifier's child representation preserves every term and value
in order. Metadata is checked only in the real bind, before projection. -/
theorem labelSites_preserves_claims (xs : List (List TermJ × Fp2)) :
    claimPairs (labelSites xs) = xs := by
  have aux (n : ℕ) (ps : List (List TermJ × Fp2)) : claimPairs (labelAt n ps) = ps := by
    induction ps generalizing n with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨ts, value⟩
      change (ts, value) :: claimPairs (labelAt (n + 1) ps) = (ts, value) :: ps
      rw [ih]
  exact aux 0 xs

private theorem firstJoint_labeled (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) (xs : List SiteJ) :
    firstJoint H tags C (labelSites (claimPairs xs)) = firstJoint H tags C xs := by
  funext child ws root fr
  have hmap : (labelSites (claimPairs xs)).map (fun s => (s.terms, s.value)) = xs.map (fun s => (s.terms, s.value)) :=
    labelSites_preserves_claims (claimPairs xs)
  unfold firstJoint
  rw [hmap]
  cases xs <;> rfl

/-- Claims are already ordered and layout-checked by `bindJoint`. The
first-rung reader needs only the bound terms and values. The common
`jSig` child payload carries those pairs until the authenticated replay. -/
def jointTower (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg) :
    ZK60.B6b.TowerIface Tr Child Dig (List SiteJ) OutWire.DecodedOutAttachment where
  geom := ZK60.J.tower
  bind outer root sites := do
    let (parent, child, ws) ← bindJoint H C.kJoint C.geo C.evalSites outer root sites
    pure (parent, (⟨claimPairs sites, [], true⟩, root, ws, child))
  rungs state root proof := do
    guard (state.2.1 = root)
    let sites := labelSites state.1.a
    let b2 ← firstJoint H tags C sites state.2.2.2 state.2.2.1 root proof.first
    let terminal ← laterChain H tags C.nttLog C.geo.later proof.first.nextRoot b2 proof.tail
    pure (state.1, root, state.2.2.1, terminal)
  absorbTerminal parent state := absorbTerminal H parent state.2.2.2

/-- The split interface returns exactly the installed verifier's
terminal cut on the same proof bytes. The decoder hypothesis is not a
prover claim — it follows from `OutWire.decodeJointOut_spec`. -/
theorem jointTower_verifyDecoded (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (t : Tr) (root : Dig) (claims : List SiteJ) (proof : OutWire.DecodedOutAttachment)
    (h : decodeJoint C.geo proof.bytes = some (proof.first, proof.tail)) :
    ZK60.B6b.jointVerify (jointTower H tags C) root claims proof t =
      jointVerifyX H tags C t root claims proof.bytes := by
  unfold ZK60.B6b.jointVerify ZK60.B6b.TowerIface.verify jointVerifyX ZK60.B6b.TowerExec.jointVerify jointTower
  dsimp only
  rw [h]
  cases hb : bindJoint H C.kJoint C.geo C.evalSites t root claims with
  | none => simp
  | some bound =>
    obtain ⟨parent, child, weights⟩ := bound
    simp [guard, firstJoint_labeled]

/-- A parsed OUT-C attachment supplies the decoder equality required by
`jointTower_verifyDecoded`, so the split handoff cannot verify a
different proof from the one carried in the frame. -/
theorem jointTower_verifyWire (H : HIn → Dig) (tags : Role → MTag) (C : JointCfg)
    (g : StageGeom) (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (binding startTag : Dig) (bytes : List UInt8) (seg : StageSeg)
    (proof : OutWire.DecodedOutAttachment) (endTag : Dig) (t : Tr) (root : Dig) (claims : List SiteJ)
    (h : OutWire.decodeJointOut g C.geo expand binding startTag bytes = .ok (seg, proof, endTag)) :
    ZK60.B6b.jointVerify (jointTower H tags C) root claims proof t =
      jointVerifyX H tags C t root claims proof.bytes := by
  obtain ⟨_, _, _, hd⟩ := OutWire.decodeJointOut_spec g C.geo expand binding startTag bytes seg proof endTag h
  exact jointTower_verifyDecoded H tags C t root claims proof hd

/-- The common entry checks their public block statements using the
original pre-header and block checks in `ZK60.J.accept`. The entry
`Entry.transcript` is the sole starting cut for later wire reads. -/
structure PublicInstance (PublicBlock : Type) where
  entry : Entry (Layout PublicBlock)
  input : IncV
  output : OutcV
  blocksAt : ℕ → JParams BlockSrc FirstRungP
  tokenRoot : Dig
  load : ℕ → Option PublicBlock
  passed : ℕ → Bool
  stageOk : ℕ → PublicBlock → Bool
  layoutOk : ℕ → Bool
  inputLayoutOk : Bool
  outputLayoutOk : Bool
  stmtDigest : Dig → Dig
  blockDigest : ℕ → Dig
  maskTag : MTag
  tags : Role → MTag
  blockKey : Dig
  jointKey : Dig
  nttLog : ℕ

/-- The public pre-header checks and resident block statements. These
are the verifier's statement checks, not opening or acceptance hooks. -/
structure PublicRunData (PublicBlock : Type) where
  entry : Entry (Layout PublicBlock)
  load : ℕ → Option PublicBlock
  passed : ℕ → Bool
  stageOk : ℕ → PublicBlock → Bool
  layoutOk : ℕ → Bool
  inputLayoutOk : Bool
  outputLayoutOk : Bool

/-- Share one installed schedule between sender and reader. In
particular the same stage tag, keys, token commitment, A/H source layout
and active block circuits flow into the public verifier. -/
noncomputable def shieldPublic {PublicBlock : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock) :
    PublicInstance PublicBlock :=
  let C := NativeWiring.shieldConfig P
  { entry := R.entry, input := C.input, output := C.output
    blocksAt := fun k => TowerBackend.blockVerifier C.H C.towerTags C.blockKey C.nttLog
      (jPk C.stageTag P.ioIn P.ioOut P.checkOpening P.statement k) BlockSources.mapShieldClaims
    tokenRoot := C.tokenRoot, load := R.load, passed := R.passed, stageOk := R.stageOk
    layoutOk := R.layoutOk, inputLayoutOk := R.inputLayoutOk, outputLayoutOk := R.outputLayoutOk
    stmtDigest := C.statementDigest, blockDigest := C.blockDigest, maskTag := C.stageTag, tags := C.towerTags
    blockKey := C.blockKey, jointKey := C.jointKey, nttLog := C.nttLog }

variable {PublicBlock : Type}

private def runSteps (H : HIn → Dig) (V : PublicInstance PublicBlock) : RunSteps (Layout PublicBlock) where
  state := Tr.state
  pos := posTag H
  load := V.load
  passed := V.passed
  stageOk := V.stageOk
  boundary0 := V.inputLayoutOk
  boundaryL := V.outputLayoutOk
  decodeIn := InWire.decodeInstalledJInBytes H V.maskTag (InWire.jInStageGeom V.input) V.tokenRoot
  towerOk := true  -- fixed installed geometry, no user-supplied tower shape
  wireOk := true
  keyed t := t.key.isSome
  bindRoot := jBindRootC H V.stmtDigest
  layoutOk := V.layoutOk
  decodeFrame k bytes binding start := do
    guard (V.layoutOk k)
    if hk : k < blocks then
      let p := V.blocksAt k
      let (dec, ending) ← (BlockWire.decodeInstalledJBlock H V.maskTag p.P.geom p.revision2 ⟨k, hk⟩ binding start bytes).toOption
      some ((jCoreOf dec, some dec.tower), ending)
    else none
  absorbStage := jStageAbsC H V.blockDigest
  decodeOut bytes binding start :=
    let g := OutWire.jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk
    (OutWire.decodeJointOut g OutWire.shield3bOutJointGeo (RetainedFrontier.expandOut H V.maskTag g) binding start bytes).toOption
  evalClaims := WideExec.projectWide

private def stageSteps (H : HIn → Dig) (V : PublicInstance PublicBlock) : StageSteps (Layout PublicBlock) where
  inC s t := ((jIncVerify H V.input V.tokenRoot s t).toOption).map
    (fun ((ios, remaining), tr) => (tr, ios, remaining, s.bRoot))
  outC s t := ((jOutcVerify H V.output s t).toOption).map
    (fun ((ios, remaining), tr) => (tr, ios, remaining))

private def wireBlockTower (H : HIn → Dig) (V : PublicInstance PublicBlock) :
    ZK60.B6b.BlockTowerIface Tr Child Dig (BlockSrc × List Fp2 × List Fp2) (List UInt8) :=
  let cfg := jCfgV2 V.blockKey V.nttLog
  let G := TowerBackend.blockFirstGeometry V.blockKey V.nttLog
  let first := fun src => firstBlock H V.tags G V.blockKey V.nttLog true src (BlockFirstWire.decode H V.tags G)
  jBlockTower H V.tags cfg first

private def wireJointTower (H : HIn → Dig) (V : PublicInstance PublicBlock) :=
  jointTower H V.tags (InstalledProducer.attachmentCfg V.jointKey V.nttLog)

/-- Public, complete wire readback: the actual entry, block loop and
census, independent endpoint readers, and both tower verifiers. -/
def verifyReceipt (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8)) : Option Unit :=
  ZK60.J.accept V.entry (runSteps H V) (jBlockSteps H V.blocksAt) (stageSteps H V)
    (wireBlockTower H V) (wireJointTower H V) blocks frames

/-- The finite trace exposed by successful public verification is the
existing J trace, with every block and both public bookends. It does not
include the private construction witnesses. -/
theorem verifyReceipt_trace (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8))
    (h : verifyReceipt H V frames = some ()) :
    Nonempty (RunTrace V.entry (runSteps H V) (jBlockSteps H V.blocksAt) (stageSteps H V)
      (wireBlockTower H V) (wireJointTower H V) blocks frames) :=
  accept_trace V.entry (runSteps H V) (jBlockSteps H V.blocksAt) (stageSteps H V)
    (wireBlockTower H V) (wireJointTower H V) blocks frames h

theorem verifyReceipt_segments (H : HIn → Dig) (V : PublicInstance PublicBlock) (frames : List (List UInt8))
    (h : verifyReceipt H V frames = some ()) : frames.length = segments :=
  (verifyReceipt_trace H V frames h).elim fun checked => checked.hsegs

private def publish {Owner : Type} (check : List (List UInt8) → Option Unit)
    (tr : Trace Owner (List UInt8)) : Except Unit (List (List UInt8)) := do
  let frames ← tr.publicView
  match check frames with
  | some () => .ok frames
  | none => .error ()

/-- Optional release path for a native sender. A refused trace never
becomes a receipt, and a complete trace is published only after an
independent verification of the exact serialized frames. -/
def verifiedPublicView {Owner : Type} (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (tr : Trace Owner (List UInt8)) : Except Unit (List (List UInt8)) := publish (verifyReceipt H V) tr

theorem verifiedPublicView_accepts {Owner : Type} (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (tr : Trace Owner (List UInt8)) (frames : List (List UInt8))
    (h : verifiedPublicView H V tr = .ok frames) : tr.publicView = .ok frames ∧ verifyReceipt H V frames = some () := by
  unfold verifiedPublicView publish at h
  rw [ZK60.ProtocolClassify.ex_bind_ok_iff] at h
  obtain ⟨f, ht, h⟩ := h
  cases hv : verifyReceipt H V f with
  | none => simp [hv] at h
  | some u => cases u; simp [hv] at h; subst f; exact ⟨ht, hv⟩

theorem verifiedPublicView_noPrefix {Owner : Type} (H : HIn → Dig) (V : PublicInstance PublicBlock)
    (tr : Trace Owner (List UInt8)) (h : tr.publicView = .error ()) :
    verifiedPublicView H V tr = .error () := by
  simp [verifiedPublicView, publish, h, Bind.bind, Except.bind]

/-- Publish from the statement's actual entry transcript, never from
an independently supplied cut. Start refusal, a refused private trace
and public readback failure all publish the same empty refusal. -/
noncomputable def shieldReceipt {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample) :
    Except Unit (List JRunInterface.Frame) :=
  match R.entry.transcript with
  | none => .error ()
  | some t =>
    match NativeWiring.shieldTrace P L s t with
    | none => .error ()
    | some tr => verifiedPublicView P.H (shieldPublic P R) tr

/-- Successful release uses one witness-owned trace and accepted 28-frame
readback. This is release safety, not totality of native generation. -/
theorem shieldReceipt_accepts {Θ : Type} (P : NativeWiring.ShieldInstance) (R : PublicRunData PublicBlock)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c) (s : NativeWiring.NativeSample)
    (frames : List JRunInterface.Frame) (h : shieldReceipt P R L s = .ok frames) :
    ∃ t tr, R.entry.transcript = some t ∧ NativeWiring.shieldTrace P L s t = some tr ∧
      tr.publicView = .ok frames ∧ verifyReceipt P.H (shieldPublic P R) frames = some () := by
  cases ht : R.entry.transcript with
  | none => simp [shieldReceipt, ht] at h
  | some t =>
    cases hs : NativeWiring.shieldTrace P L s t with
    | none => simp [shieldReceipt, ht, hs] at h
    | some tr =>
      have hv : verifiedPublicView P.H (shieldPublic P R) tr = .ok frames := by
        simpa [shieldReceipt, ht, hs] using h
      exact ⟨t, tr, rfl, hs, verifiedPublicView_accepts P.H (shieldPublic P R) tr frames hv⟩

/-! Projection fixture only. An independent checker must see a
complete trace to publish the exact byte. -/
private def releaseToy (finished : Bool) : Except Unit (List (List UInt8)) :=
  publish (fun b => if b = [[7]] then some () else none)
    (.next () [7] (if finished then .done () else .refused ()))

theorem verifierProjection_fixture : releaseToy true = .ok [[7]] ∧ releaseToy false = .error () := by decide

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := releaseToy x = .ok [[7]]

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, verifierProjection_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.WireVerify
