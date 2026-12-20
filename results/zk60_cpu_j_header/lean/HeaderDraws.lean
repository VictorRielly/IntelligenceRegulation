import HeaderSource

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.Header

open Aeneas Aeneas.Std Result slot_ir_eval
open ZK60.Exec (HIn Dig Tr Fp2)

def three (H : HIn → Dig) (t : Tr) : (Fp2 × Fp2 × Fp2) × Tr :=
  let b := t.challengeFp2 H
  let g := b.2.challengeFp2 H
  let a := g.2.challengeFp2 H
  ((b.1, g.1, a.1), a.2)

def nativeChallenges (p : Fp2 × Fp2 × Fp2) : header.Challenges :=
  ⟨SlotIrEval.fromWord p.1, SlotIrEval.fromWord p.2.1, SlotIrEval.fromWord p.2.2⟩

def modelChallenges (p : header.Challenges) : Fp2 × Fp2 × Fp2 :=
  (SlotIrEval.toWord p.beta, SlotIrEval.toWord p.gamma, SlotIrEval.toWord p.alpha)

@[simp] theorem model_native_challenges (p : Fp2 × Fp2 × Fp2) : modelChallenges (nativeChallenges p) = p := by
  simp [modelChallenges, nativeChallenges]

@[simp] theorem native_counter (t : Tr) : (nativeTr t).counter.val = t.counter.toNat := rfl
@[simp] theorem model_counter (t : Transcript) : (modelTr t).counter.toNat = t.counter.val := rfl

theorem next_counter (H : HIn → Dig) (t : Tr) (room : t.counter.toNat < U64.max) :
    (t.challengeFp2 H).2.counter.toNat = t.counter.toNat + 1 := by
  have maxVal : U64.max = 2 ^ 64 - 1 := by scalar_tac
  have bound : t.counter.toNat + 1 < 2 ^ 64 := by omega
  change (t.counter + 1).toNat = _
  simpa only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.one_mod] using Nat.mod_eq_of_lt bound

theorem draws_refines {Backend : Type} (step : StepHash Backend) (hash : Backend)
    (H : HIn → Dig) (agrees : HashAgrees step hash H) (t : Transcript)
    (room : t.counter.val + 3 ≤ U64.max) :
    header.draws step hash t = ok (nativeChallenges (three H (modelTr t)).1, nativeTr (three H (modelTr t)).2) := by
  let b := (modelTr t).challengeFp2 H
  let g := b.2.challengeFp2 H
  let a := g.2.challengeFp2 H
  have bRoom : (modelTr t).counter.toNat < U64.max := by simp; omega
  have bCount : b.2.counter.toNat = t.counter.val + 1 := by
    simpa only [b, model_counter] using next_counter H (modelTr t) bRoom
  have gRoom : b.2.counter.toNat < U64.max := by omega
  have gCount : g.2.counter.toNat = t.counter.val + 2 := by
    change (b.2.challengeFp2 H).2.counter.toNat = _
    rw [next_counter H b.2 gRoom, bCount]
  have aRoom : g.2.counter.toNat < U64.max := by omega
  have rb := challenge_refines step hash H agrees t (by omega)
  have rg := challenge_refines step hash H agrees (nativeTr b.2) (by simpa using gRoom)
  have ra := challenge_refines step hash H agrees (nativeTr g.2) (by simpa using aRoom)
  simp only [modelTr_nativeTr] at rg ra
  change Transcript.challenge_fp2 step t hash = ok (SlotIrEval.fromWord b.1, nativeTr b.2) at rb
  change Transcript.challenge_fp2 step (nativeTr b.2) hash = ok (SlotIrEval.fromWord g.1, nativeTr g.2) at rg
  change Transcript.challenge_fp2 step (nativeTr g.2) hash = ok (SlotIrEval.fromWord a.1, nativeTr a.2) at ra
  rw [header.draws, rb, bind_ok]
  change Std.bind (Transcript.challenge_fp2 step (nativeTr b.2) hash) (fun gv =>
    Std.bind (Transcript.challenge_fp2 step gv.2 hash) (fun av =>
      ok (header.Challenges.mk (SlotIrEval.fromWord b.1) gv.1 av.1, av.2))) = _
  rw [rg, bind_ok]
  change Std.bind (Transcript.challenge_fp2 step (nativeTr g.2) hash) (fun av =>
    ok (header.Challenges.mk (SlotIrEval.fromWord b.1) (SlotIrEval.fromWord g.1) av.1, av.2)) = _
  rw [ra, bind_ok]
  rfl

theorem three_counter (H : HIn → Dig) (t : Tr) (room : t.counter.toNat + 3 ≤ U64.max) :
    (three H t).2.counter.toNat = t.counter.toNat + 3 := by
  have first := next_counter H t (by omega)
  have second := next_counter H (t.challengeFp2 H).2 (by omega)
  have third := next_counter H ((t.challengeFp2 H).2.challengeFp2 H).2 (by omega)
  change (((t.challengeFp2 H).2.challengeFp2 H).2.challengeFp2 H).2.counter.toNat = _
  omega

end SlotVerify.Header

#print axioms SlotVerify.Header.draws_refines
#print axioms SlotVerify.Header.three_counter
