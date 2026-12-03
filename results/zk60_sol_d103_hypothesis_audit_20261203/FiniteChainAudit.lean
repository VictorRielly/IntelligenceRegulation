import ZK60Formal.FSChainRbr

namespace ZK60.Sound

/-- A globally left-invertible link encoder into a finite query type cannot
encode an item type containing an injection from the natural numbers. -/
theorem finiteChainEncImpossible {It Q D : Type} [Finite Q] [Nonempty D]
    (ofNat : ℕ → It) (itemsInjective : Function.Injective ofNat) :
    IsEmpty (ChainEnc It Q D) := by
  constructor
  intro C
  let d : D := Classical.choice (inferInstance : Nonempty D)
  have linkInjective : Function.Injective (fun n => C.link d (ofNat n)) := by
    intro a b hab
    have decoded := congrArg C.ldec hab
    change C.ldec (C.link d (ofNat a)) = C.ldec (C.link d (ofNat b)) at decoded
    rw [C.ldec_link, C.ldec_link] at decoded
    exact itemsInjective (congrArg Prod.snd (Option.some.inj decoded))
  exact (Finite.of_injective _ linkInjective).false

/-- The unbounded squeeze constructor supplies exactly such an injection. -/
theorem finitePItemChainEncImpossible {X M Q D : Type} [Fintype Q] [Nonempty D] :
    IsEmpty (ChainEnc (PItem X M) Q D) :=
  finiteChainEncImpossible PItem.sq (by
    intro a b h
    exact PItem.sq.inj h)

#print axioms finitePItemChainEncImpossible

end ZK60.Sound
