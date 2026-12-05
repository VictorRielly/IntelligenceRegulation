/-
The installed sender's source reads the actual 27-plane Shield3B
trajectory from one admissible token input. The two sites for any plane
read the same message entries and use different scheduled coin pairs.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.WireVerify
import ZK60Formal.HonestShieldU1BlockArith

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.ShieldSample

open ZK60.Exec ZK60.J
open ZK60.RunShape (classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.HonestShield (OutcRand outcWitness_of_adm shdP_epTable)
open ZK60.HonestShieldU1 (IncRandU1 BlkU1Rand shdU1_blkWitnessAt shdU1_blkState)
open ZK60.ProtocolClassify (EpxSalt)

/-- Exact native flattened plane order: 128 tokens by 4096 padded
channels, including actual zero cells after channel 3071. -/
def planeWord (state : shieldS0.Pos → ℤ) (i : Fin width) : Fp :=
  let tok : shieldS0.Tok := ⟨i.val / 4096, by
    have hi := i.isLt
    change i.val < 524288 at hi
    change i.val / 4096 < 128
    omega⟩
  if hc : i.val % 4096 < 3072 then Fp.fromI64 (state (tok, ⟨i.val % 4096, hc⟩)) else Fp.zero

private theorem flatLanes_length {α : Type} {n m : ℕ} (f : Fin n → Fin m → α) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.length = n * m := by
  rw [List.length_flatten, List.map_ofFn]
  have h : (List.length ∘ fun k => List.ofFn (f k)) = fun _ => m := by
    funext k
    exact List.length_ofFn
  rw [h, List.ofFn_const, List.sum_replicate_nat]

/-- Only one list of message planes is committed. The pair list is in
the exact site order, not per-stage order chosen by a witness caller. -/
def prepare (trajectory : Fin planes → shieldS0.Pos → ℤ) (pair : Fin sites → Fp2) : PreparedPairSource where
  message := (List.ofFn fun k => List.ofFn (planeWord (trajectory k))).flatten
  pairs := List.ofFn fun i => ((pair i).c0, (pair i).c1)
  messageLength := flatLanes_length (fun k => planeWord (trajectory k))
  pairCount := by simp

/-- The exact pair read by either neighboring slot is the pair freshly
sampled for that ordinal, in the source artifact's actual limb order. -/
theorem preparedPair_at (trajectory : Fin planes → shieldS0.Pos → ℤ) (pair : Fin sites → Fp2) (i : Fin sites) :
    (prepare trajectory pair).packed[(maskPair i.val).1]? = some (pair i).c0 ∧
    (prepare trajectory pair).packed[(maskPair i.val).2]? = some (pair i).c1 := by
  let p := prepare trajectory pair
  have hi : i.val < p.pairs.length := p.pairCount.symm ▸ i.isLt
  obtain ⟨h0, h1⟩ := packOwned_pair p.message p.pairs p.messageLength i.val hi
  have hp : p.pairs[i.val] = ((pair i).c0, (pair i).c1) := by
    simp [p, prepare, List.getElem_ofFn]
  simpa only [PreparedPairSource.packed, hp] using And.intro h0 h1

/-- Fresh fields new to J are named explicitly. The legacy B boundary
commitments are not built here. The older circuit and endpoint witnesses
supply message cells, not a second copy of the trajectory or J pairs. -/
structure Draws where
  pairs : Fin sites → Fp2
  jointUnused : Fin pairFillerCount → Fp
  joint : TowerBackend.JointSample
  token : EpxSalt 6
  input : IncRandU1
  block : Fin blocks → BlkU1Rand
  compact : Fin blocks → NativeWiring.CompactBlockCoins
  output : OutcRand

/-- One admissible `x`, one coin record, and the existing checked model
trajectory determine all run witnesses. The public verdict is tied to
the same `x`, and the legacy slot-table constructors are reused only for
their unchanged circuits and opening shapes. -/
noncomputable def fromAdmissible (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid) (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws) : NativeWiring.NativeSample := by
  have hx : (classifyModelP P.statement).admissible tok := ⟨P.verdict, hv⟩
  exact {
    prepared := prepare (shdU1_blkState P.statement hR hWeights hIn tok hx) d.pairs
    unusedJoint := d.jointUnused, joint := d.joint
    input := NativeWiring.inOfWitness P.statement P.embeddingDigest tok d.input.toR13
    token := shdP_epTable (Hdr := Unit) P.stageTag tok d.token
    output := NativeWiring.outOfWitness P.statement (outcWitness_of_adm P.statement hOut tok hx) d.output
    middle := fun k => NativeWiring.blockOfWitness
      (shdU1_blkWitnessAt P.statement hR hWeights hIn (fun b hb => (hWeights b hb).act0) tok hx k.val k.isLt)
      (d.block k) (d.compact k) }

/-- The installed honest public entry, with a full sample constructed
from the admissible input. This keeps `LocalReady` as the remaining
explicit phase-law argument, rather than accepting proof bytes or
another pre-prepared source as inputs. -/
noncomputable def receiptFromAdmissible {B Θ : Type} (P : NativeWiring.ShieldInstance) (R : WireVerify.PublicRunData B)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws) :
    Except Unit (List JRunInterface.Frame) :=
  WireVerify.shieldReceipt P R L (fromAdmissible P hR hWeights hIn hOut tok hv d)

theorem receiptFromAdmissible_accepts {B Θ : Type} (P : NativeWiring.ShieldInstance) (R : WireVerify.PublicRunData B)
    (L : ∀ c, WireRun.LocalReady Θ (NativeWiring.shieldPlan P) c)
    (hR : ShieldU1Run P.statement) (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict) (d : Draws)
    (frames : List JRunInterface.Frame)
    (h : receiptFromAdmissible P R L hR hWeights hIn hOut tok hv d = .ok frames) :
    WireVerify.verifyReceipt P.H (WireVerify.shieldPublic P R) frames = some () ∧ frames.length = segments := by
  let s := fromAdmissible P hR hWeights hIn hOut tok hv d
  obtain ⟨_, _, _, _, _, hr⟩ := WireVerify.shieldReceipt_accepts P R L s frames h
  exact ⟨hr, WireVerify.verifyReceipt_segments P.H (WireVerify.shieldPublic P R) frames hr⟩

private def wireToy (i : Fin width) : Fp :=
  planeWord (fun p => -((p.1.val + p.2.val + 5 : ℕ) : ℤ)) i

/-- Exercise both sides of the large-column padding boundary and the
first cell of the next token, without constructing the full tape. -/
theorem nativePlane_fixture : wireToy ⟨3071, by decide⟩ = Fp.fromI64 (-3076) ∧
    wireToy ⟨3072, by decide⟩ = Fp.zero ∧ wireToy ⟨4096, by decide⟩ = Fp.fromI64 (-6) := by
  decide +kernel

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := wireToy ⟨4096, by decide⟩ = Fp.fromI64 (-6)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), trivial, nativePlane_fixture.2.2⟩

end ZK60.Lib.SegmentRun.JHonest.ShieldSample
