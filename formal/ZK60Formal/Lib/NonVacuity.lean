/-!
# Honest-run non-vacuity of reusable components

In a concrete component file `ZK60Formal/Lib/Path/Name.lean`, export
`ZK60.Lib.Path.Name.nonVacuitySpec` and a theorem at
`ZK60.Lib.Path.Name.nonVacuity : NonVacuityWitness nonVacuitySpec`.
The fixture should be small, but its premises and honest-run acceptance
must be those of the actual component instance, with transcript and input
conditions included when applicable. Do not replace acceptance with an
unrelated fact. A failure/refusal fixture may be useful as a separate check
but is not a substitute for the accepting honest run.

`cargo zk lean` checks that the file itself declares both names, checks the
proof term at the exact spec, and applies the axiom gate. The independent
reading checks that the spec actually references the component; existence of
a proof of the declared predicates cannot establish that modeling choice.
This support file and import-only aggregation files are not components.
-/

universe u

namespace ZK60.Lib

/-- A concrete instance of a component's premises and honest acceptance. -/
structure NonVacuitySpec where
  Fixture : Type u
  premises : Fixture → Prop
  honestAccepts : Fixture → Prop

/-- One and the same concrete fixture must satisfy both predicates. -/
def NonVacuityWitness (spec : NonVacuitySpec.{u}) : Prop :=
  ∃ x : spec.Fixture, spec.premises x ∧ spec.honestAccepts x

end ZK60.Lib
