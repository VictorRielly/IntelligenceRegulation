import ZK60Formal.FSRbr

namespace ZK60.Sound

/-- The full-list prefix encoder cannot have a finite target when there is a
statement and a message/challenge pair. Its left inverse preserves the length
of every prefix, including arbitrarily long prefixes of the same pair. -/
theorem finiteFSEncImpossible {X M Ch Q : Type} [Finite Q]
    (x : X) (m : M) (c : Ch) : IsEmpty (FSEnc X M Ch Q) := by
  constructor
  intro E
  let prefixes := fun n : ℕ => E.enc x (List.replicate n (m, c)) m
  have inj : Function.Injective prefixes := by
    intro a b h
    change E.enc x (List.replicate a (m, c)) m = E.enc x (List.replicate b (m, c)) m at h
    have dec := congrArg E.dec h
    rw [E.dec_enc, E.dec_enc] at dec
    have len := congrArg (fun z : X × List (M × Ch) × M => z.2.1.length) (Option.some.inj dec)
    simpa only [List.length_replicate] using len
  exact (Finite.of_injective prefixes inj).false

/-- Typeclass version for the inhabited interactive schedule. This is not a
claim that `FSEnc` is empty for every specialization of its four types. -/
theorem finiteFSEncImpossibleInhabited {X M Ch Q : Type} [Finite Q]
    [Nonempty X] [Nonempty M] [Nonempty Ch] : IsEmpty (FSEnc X M Ch Q) :=
  finiteFSEncImpossible (Classical.choice ‹Nonempty X›)
    (Classical.choice ‹Nonempty M›) (Classical.choice ‹Nonempty Ch›)

/-- Negative control: with no challenge, only the empty prefix can occur.
The existence of this finite specialization does not help positive-round FS. -/
def finiteFSEncWithoutChallenge : FSEnc Unit Unit Empty Unit where
  enc _ _ _ := ()
  dec _ := some ((), [], ())
  dec_enc x τ m := by
    cases x
    cases m
    cases τ with
    | nil => rfl
    | cons p _ => exact Empty.elim p.2

#print axioms finiteFSEncImpossible
#print axioms finiteFSEncImpossibleInhabited
#print axioms finiteFSEncWithoutChallenge

end ZK60.Sound
