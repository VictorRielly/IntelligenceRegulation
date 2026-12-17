/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, part 2: **the recording census replay `RbC2`**: the
census replay `SBRb.RbC`, then the joint later verification run AND recorded (the recording first rung
`SBFjT.firstJointOCAT`, then the recording later chain `TwRung.jcLaterChainOCT`), so the census window's heads can be
read off the replay's own output.

* the run's replay `P2` returns the joint frame's later tail too (`PreOut2`); `preOf P2` forgets it (`dropT`), and
  `RbC (preOf P2)` is the census replay of `SBRb`;
* **`jVerT`** (the recording joint verification from the child transcript: first rung, then the later chain at
  `J.later` on the first rung's batch), **`RbC2 au tags C nL P2 kJ J b`** (its output: the prover's output `b`, `RbC`'s
  result, and the verification's `(terminal?, record)`);
* `RbC2_fst`, **`RbC2_snd`** (the second component is `RbC (preOf P2)`'s), **`RbC2_log`** (the log is `RbC (preOf
  P2)`'s followed by the verification's, `extLog`), **`bindRbC2_prefix`** (at the prover `A`: `A.bind (RbC (preOf
  P2))`'s log is a prefix of `A.bind (RbC2 ..)`'s);
* **`RbC2_bounded`** at a leaf computation's authenticator (`qPre + (1200 + (7500 + chainB lo.bd J.later))`);
* the room check (ruling (a)): **`chainJ_eq`** (`chainB 1 shield3bOutJointGeo.later = 9289`) and **`bV2_room`**
  (`qPre ≤ 2^25 → qPre + (1200 + (7500 + 9289)) ≤ 2^26`): the census computation's growth fits `SBUz.cenZ_units`'
  `qp ≤ 2^26` room, so the constant is unchanged.

No premise carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the replay that refuses at once the recording census replay asks no
query and returns `(b, none, (none, []))`; failure control: its second component is never `some` there.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFjT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBAuS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (bindJointOC bindJointOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf jcLaterChainOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT firstJointOCAT_bounded bounded_of_prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbC RbOut RbC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (prj_laterChainA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (laterChainOC_bounded chainB)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)

/-! ## 1. The recording census replay -/

section Rb2

variable {L : ℕ} {σ : Type}

/-- The run's replay's result with the joint frame's later tail. -/
abbrev PreOut2 := Tr × Dig × List SiteJ × LaterP × LaterTail

/-- Forget the later tail. -/
def dropT (x : PreOut2) : Tr × Dig × List SiteJ × LaterP := (x.1, x.2.1, x.2.2.1, x.2.2.2.1)

/-- **The run's replay without the later tail** (the `PreOC` of `SBRb.RbC`). -/
def preOf (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8)) :
    OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)) :=
  (P2 b).bind fun r => OC.ret (r.map dropT)

/-- The verification's result: the terminal transcript (if accepted) and the operations applied to the child
transcript. -/
abbrev JRec := Option Tr × List Op

/-- **The recording joint verification** from the child transcript: the recording first rung, then the recording
later chain at `J.later` on its batch (the w2 root is the frame's next root). -/
def jVerT (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (J : JointGeo) (sites : List SiteJ)
    (child : Tr) (ws : List Fp2) (root : Dig) (fr : LaterP) (tail : LaterTail) : OC (QB L) Dig JRec :=
  wOBind (firstJointOCAT au tags C sites child ws root fr) fun b2 =>
    jcLaterChainOCT au tags nL J.later fr.nextRoot b2 tail

/-- **THE RECORDING CENSUS REPLAY**: `P2 b`, the outer bind to the anchor, then the recording joint verification on
the child transcript; the output keeps `b` and `RbC`'s result. -/
def RbC2 (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)
    (b : σ × List (List UInt8)) : OC (QB L) Dig ((σ × List (List UInt8)) × RbOut × JRec) :=
  (P2 b).bind fun r =>
    match r with
    | none => OC.ret (b, none, (none, []))
    | some x => (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).bind fun y =>
      match y with
      | none => OC.ret (b, some (dropT x, none), (none, []))
      | some z => (jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).bind fun v =>
        OC.ret (b, some (dropT x, some z), v)

variable (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ)
  (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig) (J : JointGeo)

/-- The verification's log after the census replay (empty unless the replay and the bind both return). -/
def extLog (b : σ × List (List UInt8)) (G : QB L → Dig) : List (QB L × Dig) :=
  match (P2 b).run G with
  | none => []
  | some x =>
    match (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G with
    | none => []
    | some z => ((jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2.1 x.2.2.2.2).runLog G).2

theorem preOf_run (b : σ × List (List UInt8)) (G : QB L → Dig) :
    (preOf P2 b).run G = ((P2 b).run G).map dropT := by
  unfold preOf
  rw [OC.run_bind]
  rfl

theorem preOf_log (b : σ × List (List UInt8)) (G : QB L → Dig) :
    ((preOf P2 b).runLog G).2 = ((P2 b).runLog G).2 := by
  unfold preOf
  rw [OC.runLog_bind]
  simp [OC.runLog]

/-- **The output keeps the prover's output.** -/
theorem RbC2_fst (b : σ × List (List UInt8)) (G : QB L → Dig) : ((RbC2 au tags C nL P2 kJ J b).run G).1 = b := by
  unfold RbC2
  simp only [OC.run_bind]
  rcases (P2 b).run G with _ | x
  · rfl
  · simp only [OC.run_bind]
    rcases (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G with _ | z
    · rfl
    · simp only [OC.run_bind, OC.run]

/-- **The second component is the census replay's result.** -/
theorem RbC2_snd (b : σ × List (List UInt8)) (G : QB L → Dig) :
    ((RbC2 au tags C nL P2 kJ J b).run G).2.1 = ((RbC (preOf P2) kJ J b).run G).2 := by
  unfold RbC2 RbC
  simp only [OC.run_bind, preOf_run]
  rcases (P2 b).run G with _ | x
  · rfl
  · simp only [Option.map_some, OC.run_bind, dropT]
    rcases (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G with _ | z
    · rfl
    · simp only [OC.run_bind, OC.run]

/-- **The log: the census replay's, then the verification's.** -/
theorem RbC2_log (b : σ × List (List UInt8)) (G : QB L → Dig) :
    ((RbC2 au tags C nL P2 kJ J b).runLog G).2
      = ((RbC (preOf P2) kJ J b).runLog G).2 ++ extLog au tags C nL P2 kJ J b G := by
  unfold RbC2 RbC extLog
  simp only [OC.runLog_bind, preOf_log, preOf_run]
  rcases (P2 b).run G with _ | x
  · simp [OC.runLog]
  · simp only [Option.map_some, OC.runLog_bind, dropT]
    rcases (bindJointOC (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).run G with _ | z
    · simp [OC.runLog]
    · simp [OC.runLog_bind, OC.runLog, List.append_assoc]

/-- **At the prover: the census replay's log is a prefix of the recording census replay's.** -/
theorem bindRbC2_prefix (A : OC (QB L) Dig (σ × List (List UInt8))) (G : QB L → Dig) :
    ((A.bind (RbC (preOf P2) kJ J)).runLog G).2 <+: ((A.bind (RbC2 au tags C nL P2 kJ J)).runLog G).2 := by
  rw [OC.runLog_bind, OC.runLog_bind, RbC2_log]
  exact ⟨extLog au tags C nL P2 kJ J (A.run G) G, by rw [List.append_assoc]⟩

/-- The run's replay's budget carries to `preOf`. -/
theorem preOf_bounded (qPre : ℕ) (hPre : ∀ b, (P2 b).Bounded qPre) (b : σ × List (List UInt8)) :
    (preOf P2 b).Bounded qPre := by
  have h := (hPre b).bind (q := 0) (k := fun r => OC.ret (r.map dropT)) (fun _ => trivial)
  rw [Nat.add_zero] at h
  exact h

end Rb2

/-! ## 2. The query bound at a leaf computation's authenticator -/

section Bd

variable {L : ℕ} {σ : Type} {lr : LeafRule}

/-- The recording later chain at a leaf computation's authenticator asks at most `chainB lo.bd Gm` queries. -/
theorem laterChainT_bounded (lo : LeafOC lr L) (tags : Role → MTag) (nL : ℕ) (Gm : LaterGeo) (w2Root : Dig)
    (b2 : Batch) (p : LaterTail) : (jcLaterChainOCT (auLeaf lo.oc) tags nL Gm w2Root b2 p).Bounded (chainB lo.bd Gm) :=
  bounded_of_prj _ _ (by rw [prj_laterChainA]; exact laterChainOC_bounded lo tags nL Gm w2Root b2 p)

theorem jVerT_bounded (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq) (tags : Role → MTag)
    (C : JointCfg) (nL : ℕ) (J : JointGeo) (sites : List SiteJ) (child : Tr) (ws : List Fp2) (root : Dig)
    (fr : LaterP) (tail : LaterTail) :
    (jVerT (auLeaf lo.oc) tags C nL J sites child ws root fr tail).Bounded (7500 + chainB lo.bd J.later) := by
  unfold jVerT wOBind wBind
  refine (firstJointOCAT_bounded ac tags C sites child ws root fr).bind fun p => ?_
  rcases p with ⟨_ | b2, l⟩
  · exact trivial
  · exact (laterChainT_bounded lo tags nL J.later fr.nextRoot b2 tail).bind (q := 0) (fun _ => trivial)

/-- **THE RECORDING CENSUS REPLAY'S BUDGET**: `qPre + (1200 + (7500 + chainB lo.bd J.later))`. -/
theorem RbC2_bounded (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq) (tags : Role → MTag)
    (C : JointCfg) (nL : ℕ) (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (kJ : Dig)
    (J : JointGeo) (qPre : ℕ) (hPre : ∀ b, (P2 b).Bounded qPre) (b : σ × List (List UInt8)) :
    (RbC2 (auLeaf lo.oc) tags C nL P2 kJ J b).Bounded (qPre + (1200 + (7500 + chainB lo.bd J.later))) := by
  unfold RbC2
  refine (hPre b).bind fun r => ?_
  rcases r with _ | x
  · exact trivial
  · refine (bindJointOC_bounded (L := L) kJ J 54 x.1 x.2.1 x.2.2.1).bind fun y => ?_
    rcases y with _ | z
    · exact trivial
    · exact (jVerT_bounded lo ac tags C nL J _ _ _ _ _ _).bind (q := 0) (fun _ => trivial)

/-- The joint later chain's budget at the v2 leaf (one query per leaf), closed. -/
theorem chainJ_eq : chainB 1 shield3bOutJointGeo.later = 9289 := by decide +kernel

/-- **THE ROOM CHECK (ruling (a))**: with `qPre ≤ 2^25` the recording census replay's budget at S's leaf is at most
`2^26`, inside `SBUz.cenZ_units`' `qp ≤ 2^26`. -/
theorem bV2_room (qPre : ℕ) (h : qPre ≤ 2 ^ 25) : qPre + (1200 + (7500 + chainB 1 shield3bOutJointGeo.later)) ≤ 2 ^ 26 := by
  rw [chainJ_eq]
  omega

end Bd

/-! ## Non-vacuity -/

/-- The refusing replay. -/
def pre02 : Unit × List (List UInt8) → OC (QB 64) Dig (Option PreOut2) := fun _ => OC.ret none

/-- The component's non-vacuity (gate convention): at the replay that refuses at once, the recording census replay asks
no question and returns `(b, none, (none, []))`; failure control: its second component is never `some`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Dig
  premises _ := ∀ b, (pre02 b).Bounded 0
  honestAccepts d := ∀ (b : Unit × List (List UInt8)) (G : QB 64 → Dig),
    (RbC2 (fun _ _ _ _ _ => .ret true) (fun _ => MTag.legacy) ⟨shield3bOutJointGeo, 54, d, 0⟩ 0 pre02 d
        shield3bOutJointGeo b).Bounded 0
      ∧ (RbC2 (fun _ _ _ _ _ => .ret true) (fun _ => MTag.legacy) ⟨shield3bOutJointGeo, 54, d, 0⟩ 0 pre02 d
        shield3bOutJointGeo b).run G = (b, none, (none, []))
      ∧ ∀ x, ((RbC2 (fun _ _ _ _ _ => .ret true) (fun _ => MTag.legacy) ⟨shield3bOutJointGeo, 54, d, 0⟩ 0 pre02 d
        shield3bOutJointGeo b).run G).2.1 ≠ some x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroDig, fun _ => trivial, fun _ _ => ⟨trivial, rfl, fun x h => by cases h⟩⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2
