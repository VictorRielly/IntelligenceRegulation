/-
Compose the native schedule from the owned slot loops and wire writers.
Only the local witness algorithms (commitment, scalar/round tables and
openings) are inputs. The public framing, routed census, wide projection,
and transcript advancement checks are fixed by the installed run.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.OwnedBlock
import ZK60Formal.Lib.SegmentRun.JHonest.WideExec
import ZK60Formal.B6bFirstExec

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.InstalledProducer

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.J.Blk (JParams)
open ZK60.HonestClassify (SlotData)
open ZK60.B6b.TowerExec (Role SiteJ JointCfg jointVerifyX)

/-- No field can return a stage, successor state or accepted proof
list. The only inputs beyond the installed instance are local witness
algorithms and the caller's sample space. -/
structure WitnessAlgorithms (Ω Source SrcC FP : Type) where
  input : IncV
  output : OutcV
  middle : Fin blocks → JParams SrcC FP
  inRoots : Ω → EndpointSlotRoots
  outRoots : Ω → EndpointSlotRoots
  blockRoots : Ω → Fin blocks → OwnedBlock.Roots
  inSlot : Ω → (ch : List Fp2) → (s : ℕ) → Fp2 →
    SlotData (atLog (input.bp (incCtx input.pub ch)) (incElog input.pub input.geo.bLogN s))
  outSlot : Ω → (s : ℕ) → Fp2 → SlotData (atLog output.bp output.bp.endpointLogN)
  blockSlot : Ω → (k : Fin blocks) → (s : ℕ) → Fp2 → SlotData (atLog (middle k).P (middle k).P.endpointLogN)
  inOpen : Ω → OwnedEndpoints.LocalOpenings
  outOpen : Ω → OwnedEndpoints.LocalOpenings
  tokenOpen : Ω → Dig → List Block.ZClaim → Tr → Except String Block.OpeningZk
  blockOpen : Ω → Fin blocks → OwnedBlock.Openers SrcC
  commit : Ω → List Fp → Option Source
  sourceRoot : Source → Dig
  jointOpen : Ω → Source → List SiteJ → Tr → Option (List UInt8)

/-- Geometry and site count for the attachment are not caller-supplied. -/
def attachmentCfg (key : Dig) (nttLog : ℕ) : JointCfg :=
  ⟨OutWire.shield3bOutJointGeo, sites, key, nttLog⟩

variable {Ω Source SrcC FP : Type}

/-- The ending tag is from executing the installed complete tower
verifier on the actual encoded proof and the source that was committed.
The prover's opening callback cannot supply a claimed ending cut. -/
def attachVerified (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (tags : Role → MTag)
    (key : Dig) (nttLog : ℕ) (ω : Ω) (source : Source) (w : List SiteJ) (t : Tr) :
    Option (List UInt8 × Tr) := do
  let bytes ← A.jointOpen ω source w t
  let ended ← jointVerifyX H tags (attachmentCfg key nttLog) t (A.sourceRoot source) w bytes
  some (bytes, ended)

/-- The packed source uses the same artifact root that the final replay
will read, including unused filler in the actual commitment input. -/
def startWithCommit (commit : List Fp → Option Source) (sourceRoot : Source → Dig) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) : Option (WireRun.RunState Source) := do
  let sealed ← Bookends.sealJSource (fun data => (commit data).map fun src => (src, sourceRoot src)) p filler
  some (Bookends.freshJState binding t sealed)

def start (A : WitnessAlgorithms Ω Source SrcC FP) (ω : Ω) (binding : Dig) (t : Tr)
    (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) : Option (WireRun.RunState Source) :=
  startWithCommit (A.commit ω) A.sourceRoot binding t p filler

/-- The /2 block geometry and root binding come from the same verifier
instance as the slot and opening replays. -/
def makePlan (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig) (maskTag : MTag) (tags : Role → MTag)
    (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig) (nttLog : ℕ) : WireRun.Plan Ω Source (List SiteJ) where
  H := H
  tag := maskTag
  stmtD := stmtD
  inGeom := InWire.jInStageGeom A.input
  outGeom := OutWire.jOutStageGeom A.output.pub A.output.geo.bLogN A.output.blk
  blockGeom k := (A.middle k).P.geom
  blockRev2 k := (A.middle k).revision2
  blockDigest := bdig
  makeIn ω := OwnedEndpoints.inc H A.input (A.inRoots ω) (A.inOpen ω) (A.inSlot ω) tokenRoot (A.tokenOpen ω)
  makeOut ω := OwnedEndpoints.outc H A.output (A.outRoots ω) (A.outOpen ω) (A.outSlot ω)
  makeBlock ω := OwnedBlock.prove H A.middle (A.blockRoots ω) (A.blockOpen ω) (A.blockSlot ω)
  evalClaims := WideExec.projectWide
  attach := attachVerified A H tags key nttLog

/-- Produce one private 28-frame run trace, which is the same object
used for receipt projection and for the J9 view decomposition. The
readiness and refusal law are still proved separately from generation. -/
def produceTrace {Θ : Type} (A : WitnessAlgorithms Ω Source SrcC FP) (H : HIn → Dig)
    (maskTag : MTag) (tags : Role → MTag) (stmtD : Dig → Dig) (bdig : ℕ → Dig) (tokenRoot key : Dig)
    (nttLog : ℕ) (L : ∀ c, WireRun.LocalReady Θ (makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) c)
    (ω : Ω) (binding : Dig) (t : Tr) (p : PreparedPairSource) (filler : Fin pairFillerCount → Fp) :
    Option (Trace (WireRun.RunState Source) JRunInterface.Frame) :=
  (start A ω binding t p filler).map (WireRun.drive (makePlan A H maskTag tags stmtD bdig tokenRoot key nttLog) L ω)

/-- The entry fixture checks that the sealed artifact and the unread
pair owner both survive entry, and no root is visible before the bind. -/
private def startFixture (permit : Bool) : Option (Option Dig × ℕ × ℕ × Dig) := do
  let p : PreparedPairSource :=
    ⟨List.replicate (planes * width) Fp.zero, List.replicate sites (Fp.zero, Fp.zero), by simp, by simp⟩
  let d : Dig := ⟨List.replicate 32 9, by simp⟩
  let t : Tr := ⟨d, 0, some d⟩
  let x ← startWithCommit (fun _ => if permit then some d else none) id d t p (fun _ => Fp.zero)
  some (x.root, x.joint.nextPair, x.owner.pairs.unread.length, x.owner.sourceSeal.root)

theorem sourceEntry_fixture : startFixture true = some (none, 0, sites, ⟨List.replicate 32 9, by simp⟩) ∧
    startFixture false = none := by
  constructor <;> rfl

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Bool
  premises x := x = true
  honestAccepts x := startFixture x = some (none, 0, sites, ⟨List.replicate 32 9, by simp⟩)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨true, rfl, sourceEntry_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledProducer
