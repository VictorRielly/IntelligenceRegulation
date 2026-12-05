/-
Reassemble J public acceptance from the locally read fields of the
actual emitted frames. This is the reverse of the existing public
trace extraction, not a second verifier or an assumed receipt verdict.
-/
import ZK60Formal.JRunTrace
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.RunReplay

open ZK60.J ZK60.B6b

private theorem blockStep_ofFields {S : Sig} {R : RunSteps S} {B : BlockSteps S}
    {BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof}
    {segs : List S.Bytes} {binding : S.Dig} {k : ℕ} {tr tr' : S.TS} {c c' : Census}
    (q : BlockRun R B BT segs binding k tr c tr' c') :
    blockStep R B BT segs binding (tr, c) k = some (tr', c') := by
  have hin := q.hleft.1
  have hout := q.hleft.2
  cases hp : R.passed k
  · have hs := q.hstage hp
    simp [blockStep, q.hload, hp, hs, q.hlay, q.hraw, q.hdec, q.hrev, q.hpre, q.hA, q.hch, q.hH,
      q.hslots, q.hpush, q.hmask, q.htd, q.hsc, q.htower, hin, hout, q.htrail]
  · simp [blockStep, q.hload, hp, q.hlay, q.hraw, q.hdec, q.hrev, q.hpre, q.hA, q.hch, q.hH,
      q.hslots, q.hpush, q.hmask, q.htd, q.hsc, q.htower, hin, hout, q.htrail]

private theorem foldRange_from_states {A : Type} (step : A → ℕ → Option A) (state : ℕ → A) :
    ∀ n, (∀ k, k < n → step (state k) k = some (state (k + 1))) →
      (List.range n).foldlM step (state 0) = some (state n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := foldRange_from_states step state n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [List.range_succ, List.foldlM_append, ih]
    simpa using h n (Nat.lt_succ_self n)

/-- This is the existing public statement-only pass in J, ahead of
opening any frame. The legacy stack can skip it exactly as `accept`
does. Nothing in this definition inspects a private trace or its bytes. -/
def statementPreHeader {S : Sig} (R : RunSteps S) (n : ℕ) : Option PUnit := do
  for k in List.range n do
    let blk ← R.load k
    guard (R.stageOk k blk)

/-- Every assembled trace of local public reads gives the original J
acceptance, with the public statement prepass as the only separately
named check. This theorem does not assume an end-to-end verifier bit. -/
theorem trace_accept {S : Sig} {E : Entry S} {R : RunSteps S} {B : BlockSteps S}
    {I : StageSteps S} {BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof}
    {JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof} {l : ℕ} {frames : List S.Bytes}
    (T : RunTrace E R B I BT JT l frames)
    (hentry : E.legacyStack = false → statementPreHeader R l = some PUnit.unit) :
    Accepts E R B I BT JT l frames := by
  have hb : (List.range blocks).foldlM (blockStep R B BT frames (R.state T.tr0)) (T.tr1, T.c0) =
      some (T.st blocks) := by
    rw [← T.hst0]
    apply foldRange_from_states
    intro k hk
    simpa only [Prod.mk.eta] using blockStep_ofFields (T.blk k hk)
  obtain ⟨hr, ht, hf, hn, hntt, htables, hj⟩ := T.hentry
  have hcount : frames.length = l + 2 := by rw [T.hsegs, T.hl]; rfl
  have hin := T.hinC
  have hout := T.houtC
  rw [T.hpending] at hin
  rw [T.hic] at hout
  have hseg : blocks + 2 = segments := rfl
  unfold Accepts accept
  simp only [T.hraw0, T.hrawO]
  cases hs : E.legacyStack
  · have hpre := hentry hs
    simp only [statementPreHeader, T.hl, Option.bind_eq_bind, Option.pure_def] at hpre
    simp [hr, ht, hf, hn, hcount, hntt, htables, hpre, T.htr0, hj, T.hl, hseg, T.hb0,
      T.hdecIn, T.htowerOk, T.hkeyed, hin, T.hpushIn, T.htrail0, hb, T.hwire, T.hdecOut, T.hbL, hout,
      T.hpushOut, T.hfin, T.heval, T.hJ, T.htrailF]
  · simp [hr, ht, hf, hn, hcount, hntt, htables, T.htr0, hj, T.hl, hseg, T.hb0,
      T.hdecIn, T.htowerOk, T.hkeyed, hin, T.hpushIn, T.htrail0, hb, T.hwire, T.hdecOut, T.hbL, hout,
      T.hpushOut, T.hfin, T.heval, T.hJ, T.htrailF]

private def fixtureStep (st k : ℕ) : Option ℕ := if st = k then some (k + 1) else none

/-- Readback starts at the actual previous state and uses each slot
exactly once. A wrong initial state cannot yield the same completion. -/
theorem readbackFold_fixture : (List.range 4).foldlM fixtureStep 0 = some 4 ∧
    (List.range 4).foldlM fixtureStep 1 = none := ⟨rfl, rfl⟩

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Nat
  premises st := st = 0
  honestAccepts st := (List.range 4).foldlM fixtureStep st = some 4

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(0 : Nat), rfl, readbackFold_fixture.1⟩

end ZK60.Lib.SegmentRun.JHonest.RunReplay
