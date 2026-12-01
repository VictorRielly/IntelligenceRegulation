/-
D63 for profile J (`w16b6j-dev-v1`), lane J1: the VERIFIER INTERFACE of a B6b attached tower, abstract. What
`towerVerify` (the block's two-source tower) and `jointVerify` (J's single-source tower) take and return, as functions
over abstract components; NOT a model of the `wide/` crate's rungs. Definitions and one unfolding lemma.

Read 2026-12-01 at head 974aab818 (paths relative to `ops/zkp-mvp/gpu-metal/`; nothing there is changed):
* the block tower: `wide/row_fold/native/tower.rs:858-901` (`verify_attached`, `verify_attached_with`,
  `absorb_terminal`), `wide/row_fold/native/source.rs:250-271` (`bind_with_zero_policy`);
* J's tower: `wide/row_fold/native/tower/joint.rs:90-129` (`bind`), `:226-239` (`verify_attached`);
* the callers: `hashline/src/private_block/block_compact.rs:140-144` (`verify`),
  `hashline/src/private_block/joint_boundary.rs:327-330` (`VerifierRun::finish`).

Both verifiers have the same three-part shape, which is all this file fixes:
1. `bind`: on a CLONE of the outer (run) transcript (`try_clone_state`, refused as `CallerState` if it cannot be
   cloned), absorb the roots and every claim value (and, for J, every claim term), draw one batching weight per claim
   (zero allowed in /2), then key a fresh CHILD transcript from the profile key, the clone's state and its draw counter
   (`source.rs:263-268`, `tower/joint.rs:120-128`). Refusals: no profile key, a malformed claim list, a non-canonical
   value, a zero draw when zero is not allowed.
2. `rungs`: the whole rung chain on the child transcript (the masked first fold and its column test, each code switch,
   BASE), returning the child's terminal transcript. Opaque here; J2 (soundness), J3 (zero knowledge) and J5 (the
   executable verifier) model it.
3. `absorbTerminal`: the clone absorbs the child's terminal state and counter (`tower.rs:898-901`); on acceptance the
   clone REPLACES the outer transcript (`*outer = trial`). On refusal the outer transcript is left as it was, which
   does not matter: the run verifier returns the error.
The abstract types: `TS` the run transcript, `CS` a child transcript, `Roots` the bound roots (two for a block, one for
J), `Claims` the claims as the caller hands them (`SourceClaims` for a block, J's `(Claim, value)` list), `Proof` the
decoded tower proof.
-/
import ZK60Formal.B6bTowerGeom

namespace ZK60.B6b

/-- One attached tower's verifier, as three abstract components over a fixed geometry. -/
structure TowerIface (TS CS Roots Claims Proof : Type) where
  /-- the installed geometry this verifier replays (`Tower::wire_shapes`, `JointTower::wire_shapes`) -/
  geom : TowerGeom
  /-- clone the outer transcript, bind roots and claims, draw the batching weights, key the child; `none` on any
  refusal (`source.rs:250-271`, `tower/joint.rs:90-129`) -/
  bind : TS → Roots → Claims → Option (TS × CS)
  /-- the rung chain on the child transcript, returning its terminal state; `none` on any refusal
  (`tower.rs:889-890` via `verify_inner_with`; `tower/joint.rs:229-234`) -/
  rungs : CS → Roots → Proof → Option CS
  /-- the parent absorbs the child's terminal state and draw counter (`tower.rs:898-901`) -/
  absorbTerminal : TS → CS → TS

variable {TS CS Roots Claims Proof : Type}

/-- `verify_attached`: bind, replay the rungs, absorb the terminal; the result replaces the outer transcript. -/
def TowerIface.verify (T : TowerIface TS CS Roots Claims Proof) (roots : Roots) (claims : Claims) (proof : Proof)
    (outer : TS) : Option TS :=
  (T.bind outer roots claims).bind fun pc =>
    (T.rungs pc.2 roots proof).map fun terminal => T.absorbTerminal pc.1 terminal

/-- The block's two-source tower (`block_compact::verify`, `block_compact.rs:140-144`): roots `(A, H)`. -/
abbrev BlockTowerIface (TS CS Dig SrcClaims Proof : Type) := TowerIface TS CS (Dig × Dig) SrcClaims Proof

/-- `towerVerify`: the block's tower on the roots of A and H and the source claims built from the slots' A and H
claims (`block_compact.rs:122-128`, `:143`). -/
def towerVerify {Dig SrcClaims : Type} (T : BlockTowerIface TS CS Dig SrcClaims Proof) (a h : Dig)
    (claims : SrcClaims) (proof : Proof) (outer : TS) : Option TS :=
  T.verify (a, h) claims proof outer

/-- `jointVerify`: J's single-source tower on J's root and the census's 54 claims (`joint_boundary.rs:327-330`,
`tower/joint.rs:226-239`). -/
def jointVerify {Dig WideClaims : Type} (T : TowerIface TS CS Dig WideClaims Proof) (root : Dig)
    (claims : WideClaims) (proof : Proof) (outer : TS) : Option TS :=
  T.verify root claims proof outer

/-- The three-part shape, unfolded: a tower accepts exactly when its bind and its rungs accept, and the new outer
transcript is the clone after the terminal absorb. -/
theorem TowerIface.verify_eq_some_iff (T : TowerIface TS CS Roots Claims Proof) (roots : Roots) (claims : Claims)
    (proof : Proof) (outer out : TS) :
    T.verify roots claims proof outer = some out ↔
      ∃ parent child terminal, T.bind outer roots claims = some (parent, child) ∧
        T.rungs child roots proof = some terminal ∧ T.absorbTerminal parent terminal = out := by
  unfold TowerIface.verify
  constructor
  · intro h
    obtain ⟨⟨parent, child⟩, hb, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨terminal, ht, he⟩ := Option.map_eq_some_iff.mp hr
    exact ⟨parent, child, terminal, hb, ht, he⟩
  · rintro ⟨parent, child, terminal, hb, ht, he⟩
    rw [hb]
    simp [ht, he]

end ZK60.B6b
