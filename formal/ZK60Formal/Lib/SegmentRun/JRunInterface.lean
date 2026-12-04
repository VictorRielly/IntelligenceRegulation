/-
D102 Step 7, data seam for the installed J run. The producer carries
the bound root, its live owner and the ordered claim census in addition
to the transcript. The interface imposes no acceptance or privacy law.
-/
import ZK60Formal.Lib.SegmentRun.Trace
import ZK60Formal.JCensus

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunInterface

open ZK60.Exec ZK60.J

abbrev Frame := List UInt8

/-- The installed order. OUT-C includes finishing the census and emitting
the final joint opening. There is no additional joint-opening frame. -/
inductive Cursor
  | inC
  | block (k : Fin blocks)
  | outC
  | done
  deriving DecidableEq

def Cursor.stage : Cursor → Option Stage
  | .inC => some .inC
  | .block k => some (.block k)
  | .outC => some .outC
  | .done => none

def Cursor.wireIndex : Cursor → Option ℕ
  | .inC => some 0
  | .block k => some (k.val + 1)
  | .outC => some outIndex
  | .done => none

/-- The number of scheduled takes before this phase. A reached state's
pair cursor and census still have to be proved to agree with it. -/
def Cursor.firstPair : Cursor → ℕ
  | .inC => 0
  | .block k => 2 * k.val + 1
  | .outC => sites - 1
  | .done => sites

def Cursor.next : Cursor → Cursor
  | .inC => .block ⟨0, by decide⟩
  | .block k =>
      if h : k.val + 1 < blocks then .block ⟨k.val + 1, h⟩ else .outC
  | .outC | .done => .done

def orderedCursors : List Cursor :=
  [.inC] ++ (List.finRange blocks).map Cursor.block ++ [.outC]

/-- Project the live pair owner's next index and the census populated by
the sequential StageIo handles. During a terminal the two can briefly
differ. Their agreement at frame boundaries is a proof obligation. -/
structure JointProgress where
  nextPair : ℕ
  census : Census
  deriving DecidableEq

/-- State threaded through the installed framed run. The owner payload is
private producer data, including the sealed source and unread pairs.
The optional root is absent before segment zero binds the commitment. -/
structure State (Owner : Type) where
  cursor : Cursor
  transcript : Tr
  binding : Dig
  root : Option Dig
  joint : JointProgress
  owner : Owner

/-- Completed frames or a single refusal. This is only the trace
projection, not a law about callbacks, incomplete output directories,
or timing. The completed-publication boundary is proved separately. -/
def completedFrames {Owner : Type} (tr : Trace (State Owner) Frame) :
    Except Unit (List Frame) := tr.publicView

private def acceptCursor (c expected : Cursor) : Option Cursor :=
  if c = expected then some c.next else none

/-- The deployed phase list is accepted by the cursor's own transitions
and has exactly its installed frame numbering. This witnesses the
schedule data only, not a full prover or verifier execution. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Cursor
  premises cs := cs = orderedCursors
  honestAccepts cs := cs.foldlM acceptCursor .inC = some .done ∧
    cs.map Cursor.wireIndex = (List.range segments).map some

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨orderedCursors, rfl, by
    change orderedCursors.foldlM acceptCursor .inC = some .done ∧
      orderedCursors.map Cursor.wireIndex = (List.range segments).map some
    decide⟩

end ZK60.Lib.SegmentRun.JRunInterface
