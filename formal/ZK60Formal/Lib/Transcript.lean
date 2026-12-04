/-
D102 step 2 (`ZK60_D102_LEAN_COMPONENTS.md` §4), the eighth foundation adapter: **the transcript chain through the
codec, as a Fiat–Shamir channel.**

`IOPComponent.fs_sound` (`Lib/IOPComponent.lean`) hashes a component's items through a codec (`PCodec`, faithful below
a squeeze counter `K`) on a chain (`ChainEnc`, a link with a left inverse). The pair is the transcript layer every
component shares, so it is bundled here as data:

* **`FSChannel Stmt Msg Q D`**: the chain's item type, the codec's counter bound `K`, the codec and the chain on the
  oracle domain `Q` with digests `D`.
* **`IOPComponent.fs_sound_ch`**: Fiat–Shamir soundness of any component on any channel whose codec is faithful
  below the component's last counter: `q·εmax + Σ err + collBound T + collBound (T + 1)` (`fs_sound`).
* **`ChainEnc.card_lt`** (D103's size check, stated once for every chain): the start and the links are distinct and
  the links injective (`ldec` is a left inverse), so on a finite oracle domain `|D × It| < |Q|`. A family that
  injects an infinite item type into a finite `Q` is therefore empty; the two channels below are constructed terms
  (`chainEncB` on bounded byte strings), so they exist.
* **The code's channels**: `smallChannel X M` (`finCodec` for types of at most `256` elements, on `chainEncB` at
  `QB 64` read with `Dg` digests) and `bytesChannel` (`jBytesCodec` on `chainEncB` at `QB 2^20`: the code's statement
  and message sizes, digests `Dig`).
* **Witness**: through `smallChannel Unit Unit`, the honest run of a one-round component is accepted under the
  constant oracle (`Transcript.nonVacuity`: its chain reads back as the statement, the message and one squeeze).
* **False-claim fixtures**: `channel_fs_sound_false` applies `fs_sound_ch` to the false sumcheck claim of
  `Lib/Sumcheck.lean` through `smallChannel` (bound `< 1`: `sumcheck_false_bound_lt_one`); `bytes_fs_sound_false`
  applies it through `bytesChannel` to a false byte-string claim (a non-empty statement claimed empty), and
  `bytes_false_bound_lt_one` evaluates that bound below `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.Sumcheck
import ZK60Formal.FSPathCodec
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib

open scoped ENNReal
open Finset ZK60.Sound

/-- **A Fiat–Shamir channel**: the chain's item type, a codec of the component's items faithful below the counter
`K`, and the chain on the oracle domain `Q` with digests `D`. -/
structure FSChannel (Stmt Msg Q D : Type) where
  It : Type
  K : ℕ
  cd : PCodec Stmt Msg It K
  C : ChainEnc It Q D

/-- **The chain's size check**: a chain on a finite oracle domain has strictly more queries than (digest, item)
pairs (the start and the injective links). -/
theorem ChainEnc.card_lt {It Q D : Type} [Fintype It] [Fintype Q] [Fintype D] (C : ChainEnc It Q D) :
    Fintype.card (D × It) < Fintype.card Q := by
  classical
  let f : Option (D × It) → Q := fun o => o.elim C.start (fun p => C.link p.1 p.2)
  have hf : Function.Injective f := by
    intro a b hab
    have h : C.ldec (f a) = C.ldec (f b) := congrArg C.ldec hab
    rcases a with _ | ⟨d, it⟩ <;> rcases b with _ | ⟨d', it'⟩
    · rfl
    · simp [f, C.ldec_link, C.ldec_start] at h
    · simp [f, C.ldec_link, C.ldec_start] at h
    · simp only [f, Option.elim, C.ldec_link, Option.some.injEq] at h
      rw [h]
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_option] at this
  omega

/-- **Fiat–Shamir soundness of a component on a channel** (`IOPComponent.fs_sound` on the channel's codec and chain). -/
theorem IOPComponent.fs_sound_ch {Stmt Msg Q D : Type} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Q]
    [DecidableEq Q] (c : IOPComponent Stmt Msg D) (ch : FSChannel Stmt Msg Q D) (hK : ctr c.width c.rounds ≤ ch.K)
    {Mf : Type} (m₀ : Msg) (εmax : ℝ≥0∞) (hε : ∀ i, i < c.rounds → c.err i ≤ εmax) (q : ℕ)
    (A : OC Q D (Stmt × List Msg × Mf)) (hA : A.Bounded q) :
    prH (fun H => ¬ c.lang (A.run H).1
        ∧ ch.cd.acceptsW c.rounds c.width c.width_pos c.hasMsg m₀ (fun x τ (_ : Mf) => c.accepts x τ) ch.C H
          (A.run H).1 (A.run H).2.1 (A.run H).2.2)
      ≤ (q : ℝ≥0∞) * εmax + ∑ i ∈ range c.rounds, c.err i
        + collBound (q + ℓW c.rounds c.width + 1) D + collBound (q + ℓW c.rounds c.width + 1 + 1) D :=
  c.fs_sound ch.cd hK ch.C m₀ εmax hε q A hA

/-- **The code's channel for small types**: `finCodec` on `chainEncB` at `QB 64`, read with `Dg` digests. -/
noncomputable def smallChannel (X M : Type) [Fintype X] [Fintype M] [Inhabited X] [Inhabited M]
    (hX : Fintype.card X ≤ 256) (hM : Fintype.card M ≤ 256) : FSChannel X M (ZK60.Exec.QB 64) Dg :=
  ⟨_, _, finCodec X M hX hM, bitChainDg⟩

/-- **The code's channel at the code's statement and message sizes**: `jBytesCodec` on `chainEncB` at `QB 2^20`. -/
def bytesChannel : FSChannel (ByteStr (jL - 49)) (ByteStr (jL - 49)) (ZK60.Exec.QB jL) ZK60.Exec.Dig :=
  ⟨_, _, jBytesCodec, jBytesChain⟩

/-! ## The witness: a one-round component through the small channel -/

section Witness

/-- The one-round component for the claim `True` on `Unit`, on the `Dg` digests. -/
def unitIOP : IOPComponent Unit Unit Dg := oneRoundIOP (fun _ : Unit => True)

/-- The honest run's items: the statement, the message, the round's one squeeze. -/
theorem unitIOP_items :
    (pHeadsW unitIOP.rounds unitIOP.width unitIOP.hasMsg () [()]).flatMap
      (pSteps unitIOP.rounds unitIOP.width unitIOP.width_pos).items = [.stmt (), .msg (), .sq 0] := by
  show ([PItem.stmt (), PItem.msg (), PItem.sq (ctr unitIOP.width 0)] : List (PItem Unit Unit)).flatMap
    (pSteps unitIOP.rounds unitIOP.width unitIOP.width_pos).items = _
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, pSteps_items_stmt, pSteps_items_msg,
    pSteps_items_sq, sqWidth_ctr unitIOP.width_pos (show 0 < unitIOP.rounds from Nat.one_pos)]
  rfl

end Witness

/-! ## False-claim fixtures -/

section FalseClaim

/-- **The false sumcheck claim through the small channel** (the cheating prover of `Lib/Sumcheck.lean`). -/
theorem channel_fs_sound_false :
    prH (fun H => ¬ gfSumcheckF.lang (cheatProver16.run H).1
        ∧ (smallChannel Unit (Fin 2 → GF16) (by simp) card_msg16_le).cd.acceptsW gfSumcheckF.rounds
          gfSumcheckF.width gfSumcheckF.width_pos gfSumcheckF.hasMsg cheatMsg16
          (fun x τ (_ : Unit) => gfSumcheckF.accepts x τ) (smallChannel Unit (Fin 2 → GF16) (by simp) card_msg16_le).C
          H (cheatProver16.run H).1 (cheatProver16.run H).2.1 (cheatProver16.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * sumcheckErr (Fintype.card GF16) 1 4 + ∑ i ∈ range gfSumcheckF.rounds, gfSumcheckF.err i
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1) Dg
        + collBound (0 + ℓW gfSumcheckF.rounds gfSumcheckF.width + 1 + 1) Dg :=
  gfSumcheckF.fs_sound_ch (smallChannel Unit (Fin 2 → GF16) (by simp) card_msg16_le) (by decide) cheatMsg16 _
    (fun _ _ => le_rfl) 0 cheatProver16 trivial

/-- The false byte-string statement: `32` bytes, claimed empty by `IOPComponent.bytesIOP`. -/
def bytesStmt : ByteStr (jL - 49) := ⟨List.replicate 32 7, by rw [List.length_replicate]; decide⟩

theorem bytesStmt_false : ¬ IOPComponent.bytesIOP.lang bytesStmt := by
  show ¬ (List.replicate 32 (7 : UInt8) = [])
  simp

/-- **A false byte-string claim through the code's channel at the code's sizes** (`IOPComponent.bytesProver`, which
outputs `bytesStmt` and a `1024`-byte message). -/
theorem bytes_fs_sound_false :
    prH (fun H => ¬ IOPComponent.bytesIOP.lang (IOPComponent.bytesProver.run H).1
        ∧ bytesChannel.cd.acceptsW IOPComponent.bytesIOP.rounds IOPComponent.bytesIOP.width
          IOPComponent.bytesIOP.width_pos IOPComponent.bytesIOP.hasMsg ⟨[], Nat.zero_le _⟩
          (fun x τ (_ : Unit) => IOPComponent.bytesIOP.accepts x τ) bytesChannel.C H
          (IOPComponent.bytesProver.run H).1 (IOPComponent.bytesProver.run H).2.1
          (IOPComponent.bytesProver.run H).2.2)
      ≤ ((0 : ℕ) : ℝ≥0∞) * 0 + ∑ i ∈ range IOPComponent.bytesIOP.rounds, IOPComponent.bytesIOP.err i
        + collBound (0 + ℓW IOPComponent.bytesIOP.rounds IOPComponent.bytesIOP.width + 1) ZK60.Exec.Dig
        + collBound (0 + ℓW IOPComponent.bytesIOP.rounds IOPComponent.bytesIOP.width + 1 + 1) ZK60.Exec.Dig :=
  IOPComponent.bytesIOP.fs_sound_ch bytesChannel (by decide) ⟨[], Nat.zero_le _⟩ 0 (fun _ _ => le_rfl) 0
    IOPComponent.bytesProver trivial

/-- **The evaluated bound is below `1`**: no round error, two collision terms on `2^256` digests. -/
theorem bytes_false_bound_lt_one :
    ((0 : ℕ) : ℝ≥0∞) * 0 + ∑ i ∈ range IOPComponent.bytesIOP.rounds, IOPComponent.bytesIOP.err i
        + collBound (0 + ℓW IOPComponent.bytesIOP.rounds IOPComponent.bytesIOP.width + 1) ZK60.Exec.Dig
        + collBound (0 + ℓW IOPComponent.bytesIOP.rounds IOPComponent.bytesIOP.width + 1 + 1) ZK60.Exec.Dig < 1 := by
  rw [collBound_card_eq card_Dig, collBound_card_eq card_Dig]
  exact fs_bound_lt_one 0 (by
    show ∑ _i ∈ range 1, (0 : ℝ≥0∞) ≤ _
    simp) (by norm_num) (by decide)

end FalseClaim

/-! ## The standard non-vacuity witness (D103 gate convention, `Lib/NonVacuity.lean`) -/

namespace Transcript

/-- **Premises and honest acceptance of the small channel**: the fixture is an oracle on `QB 64`; the premise: the
codec is faithful below the component's last counter; honest acceptance: the verifier, hashing on the channel's chain
under that oracle, accepts the honest run of `unitIOP` (statement `()`, one message `()`). -/
noncomputable def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := ZK60.Exec.QB 64 → Dg
  premises _ := ctr unitIOP.width unitIOP.rounds ≤ (smallChannel Unit Unit (by simp) (by simp)).K
  honestAccepts G := (smallChannel Unit Unit (by simp) (by simp)).cd.acceptsW unitIOP.rounds unitIOP.width
    unitIOP.width_pos unitIOP.hasMsg () (fun x τ (_ : Unit) => unitIOP.accepts x τ)
    (smallChannel Unit Unit (by simp) (by simp)).C G () [()] ()

/-- The constant oracle: the honest chain reads back as one whole round. -/
theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨fun _ => (0, 0), (by decide : ctr unitIOP.width unitIOP.rounds ≤ 2 ^ 64), rfl, ?_⟩
  have hK : ctr unitIOP.width unitIOP.rounds ≤ 2 ^ 64 := by decide
  have hv := (finCodec Unit Unit (by simp) (by simp)).chain_view bitChainDg (fun _ => (0, 0)) _
    ((finCodec Unit Unit (by simp) (by simp)).faithful_pHeadsW unitIOP.rounds unitIOP.width unitIOP.width_pos hK
      (hasMsg := unitIOP.hasMsg) () [()])
  dsimp only [smallChannel]
  rw [hv, unitIOP_items]
  exact ⟨_, rfl, trivial, rfl⟩

end Transcript

end ZK60.Lib
