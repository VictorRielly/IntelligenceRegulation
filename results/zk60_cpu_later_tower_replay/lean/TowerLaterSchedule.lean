import TowerLaterFold
import TowerLaterStart
import TowerLaterPositions
import TowerLaterPad
import TowerLaterReadColumns
import TowerLaterBind
import TowerLaterUpdate
import TowerLaterGenerator

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 140000
set_option maxRecDepth 128

namespace TowerLater

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Dig HIn Tr Fp2 ascii MTag)
open ZK60.B6b.TowerExec (Trans Role Batch LaterP Opened canon drawField laterT0 padded foldRounds
  laterT3 draws generatorWeights laterWeights)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 replayR laterColsR)
open SlotVerify (modelTr)
open SlotIrEval (toWord)
open TowerFold (modelRound)

def readBatch (batch : first_bat.OutgoingBatch) : Batch :=
  ⟨batch.rows.val, batch.width.val, batch.weights.val.map toWord, toWord batch.target,
    modelTr batch.tr, batch.allow_zero⟩

def readLaterProof (proof : later_rung.DecodedLater) : LaterP :=
  ⟨toExecDig proof.next_root, ⟨toWord proof.mask_sum, proof.rounds.val.map modelRound⟩,
    proof.columns.val.map openedView⟩

def LaterSchedule := Fp2 × List Fp2 × Fp2 × List Fp2 × List Nat × Tr

def laterSchedule (H : HIn → Dig) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    Option LaterSchedule := do
  guard (p.fold.rounds.length = T.src.rowVars)
  guard (b.width = T.src.width ∧ b.rows = T.src.rows)
  guard (canon p.fold.maskSum = true)
  let (eps, t) ← drawField H (laterT0 H T root b p) b.allowZero
  guard (b.weights.length = T.src.rows * T.src.width)
  let (point, target, ending, coeff) ←
    foldRounds H p.fold.rounds [] (p.fold.maskSum.add (eps.mul b.target)) t (padded T.src b.weights)
  let (positions, ending) ←
    (ending.absorb H (ascii "b6b-later-bind-next-before-old-positions") p.nextRoot.toList).challengeIndices
      H T.src.checks T.src.domain
  pure (eps, point, target, coeff, positions, ending)

def laterAfterSchedule (H : HIn → Dig) (tags : Role → MTag) (nttLog : Nat)
    (T : Trans) (root : Dig) (columns : List Opened) (allow : Bool) (plan : LaterSchedule) : Option Batch := do
  let (eps, point, target, coeff, positions, ending) := plan
  guard (positions.length = columns.length)
  let old ← laterColsR lrV2 H tags T root point positions columns
  let (scalar, destination, samples, t) ←
    draws H (laterT3 H ending target old) (ascii "b6b-later-bat-weights") target old allow
  let weights ← generatorWeights nttLog T.src T.src.maskWords T.nxt samples
  some ⟨T.nxt.rows, T.nxt.width, laterWeights T.src weights coeff point scalar eps, destination, t, allow⟩

theorem later_replay_split (H : HIn → Dig) (tags : Role → MTag) (nttLog : Nat)
    (T : Trans) (root : Dig) (batch : Batch) (proof : LaterP) :
    replayR lrV2 H tags nttLog T root batch proof =
      (laterSchedule H T root batch proof).bind
        (laterAfterSchedule H tags nttLog T root proof.cols batch.allowZero) := by
  simp only [replayR, laterSchedule, laterAfterSchedule, Option.bind_eq_bind, Option.bind_assoc]
  apply Option.bind_congr (o := guard (proof.fold.rounds.length = T.src.rowVars))
  intro _ _
  apply Option.bind_congr (o := guard (batch.width = T.src.width ∧ batch.rows = T.src.rows))
  intro _ _
  apply Option.bind_congr (o := guard (canon proof.fold.maskSum = true))
  intro _ _
  apply Option.bind_congr (o := drawField H (laterT0 H T root batch proof) batch.allowZero)
  rintro ⟨eps, t⟩ _
  apply Option.bind_congr (o := guard (batch.weights.length = T.src.rows * T.src.width))
  intro _ _
  apply Option.bind_congr (o := foldRounds H proof.fold.rounds []
    (proof.fold.maskSum.add (eps.mul batch.target)) t (padded T.src batch.weights))
  rintro ⟨point, target, ending, coeff⟩ _
  apply Option.bind_congr (o := (ending.absorb H (ascii "b6b-later-bind-next-before-old-positions")
    proof.nextRoot.toList).challengeIndices H T.src.checks T.src.domain)
  rintro ⟨positions, t⟩ _
  rfl

#print axioms later_replay_split

end TowerLater
