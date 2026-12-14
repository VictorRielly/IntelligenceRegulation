/-
`MaskTrueJ.SlotMaskArith` at a PRIVATE and at a HOSTED slot of J's installed data, from the legacy per-slot facts
(item 2 of the J8 lane record, session 13; OUT-C slots `1`, `3` are private, `2`, `4` host them).

* `scalar_priv_toK`, `scalar_host_toK`: J's slot scalar read in `K` at a private / hosted slot.
* `priv_maskArith`: a private slot's `SlotMaskArith` needs only the degree bound, an empty hosted list and canonical
  circuit outputs (its scalar already carries the polynomial's cube sum).
* `host_maskArith`: a slot hosting slot `k` with coefficient `κ`: its `SlotMaskArith` from `cubeSum Q = κ·X` and the
  accumulator fact `scalars[k] = X + cs[k]·G_k` (what slot `k`'s private scalar wrote).
* `slotC_canon`: the slot challenge is canonical.

Non-vacuity: `HostAcc` at a one-slot accumulator; failure control: the empty accumulator fails it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotAccJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.SlotKindsJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.Circuit ZK60.Sound ZK60.J ZK60.J.Run
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestShield ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.SlotArithJ
open ZK60.Lib.SegmentRun.JHonest.MaskTrueJ

theorem slotC_canon (H : HIn → Dig) (P : BlockParams) (s : ℕ) (t : Tr) : (slotC H P s t).Canon :=
  canon_challengeFp2Of _

section Kinds

variable (P : BlockParams) (assign : Hist → Block.Cm → Block.ZClaim → shdP_K)
  (select : ℕ → Option Lane) (plane : Lane → List Fp) (pair : Fp2)
  (S : ℕ) (a : Fin S → Fin 512 → Fp2) (bRe bIm uRe uIm : Fin 1024 → GF) (salts : ℕ → Dig)

/-- The cube sum of J's committed mask at slot `k`. -/
noncomputable abbrev gJ (k : ℕ) : shdP_K := cubeSum (jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) k)

/-- **J's scalar at a private slot**, in `K`. -/
theorem scalar_priv_toK (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (hk : P.kind s = .priv) :
    ((sdJ P assign select plane pair S a bRe bIm uRe uIm salts).scalar s hist acc df c).toK shdP_U =
      cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df) +
        c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s := by
  show (ofK shdP_U shdP_hbij (match P.kind s with
    | .standalone => c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s
    | .priv => cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df) +
        c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s
    | .host => c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s - (df.hosted.map fun hk =>
        hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U * gJ P S a bRe bIm uRe uIm salts hk.1).sum)).toK
      shdP_U = _
  rw [hk]
  exact toK_ofK shdP_U shdP_hbij _

/-- **J's scalar at a hosted slot**, in `K`. -/
theorem scalar_host_toK (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (hk : P.kind s = .host) :
    ((sdJ P assign select plane pair S a bRe bIm uRe uIm salts).scalar s hist acc df c).toK shdP_U =
      c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s - (df.hosted.map fun hk =>
        hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U * gJ P S a bRe bIm uRe uIm salts hk.1).sum := by
  show (ofK shdP_U shdP_hbij (match P.kind s with
    | .standalone => c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s
    | .priv => cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df) +
        c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s
    | .host => c.toK shdP_U * gJ P S a bRe bIm uRe uIm salts s - (df.hosted.map fun hk =>
        hk.2.toK shdP_U * (acc.cs.getD hk.1 Fp2.zero).toK shdP_U * gJ P S a bRe bIm uRe uIm salts hk.1).sum)).toK
      shdP_U = _
  rw [hk]
  exact toK_ofK shdP_U shdP_hbij _

/-- **A private slot's `SlotMaskArith`** from the degree bound, an empty hosted list and canonical outputs. -/
theorem priv_maskArith (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2)
    (hk : P.kind s = .priv) (hd1 : 1 ≤ slotD P s)
    (hdeg : IndDegLE (slotD P s)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df))
    (hh : df.hosted = []) (hcan : ∀ vals, (df.poly vals).Canon) :
    SlotMaskArith P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  refine ⟨IndDegLE.add_smul hdeg (ZK60.Exec.Link.maskPoly_indDeg _ s _ _ hd1) _, ?_, hcan, ?_⟩
  · intro claimed hcl
    rw [hh] at hcl
    simp only [hostedSum, Except.ok.injEq] at hcl
    subst hcl
    refine ⟨ofK_canon shdP_U shdP_hbij _, ?_⟩
    rw [scalar_priv_toK P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c hk]
    exact (cubeSum_add_smul _ _ _).symm
  · intro hk' hm
    rw [hh] at hm
    cases hm

/-- The accumulator fact a hosted slot reads: slot `k`'s scalar is `X + cs[k]·G_k`. -/
def HostAcc (acc : Acc) (k : ℕ) (X G : shdP_K) : Prop :=
  k < acc.scalars.length ∧ (acc.scalars.getD k Fp2.zero).toK shdP_U = X + (acc.cs.getD k Fp2.zero).toK shdP_U * G

/-- **A slot hosting slot `k` with coefficient `κ`**: its `SlotMaskArith` from `cubeSum Q = κ·X` and the
accumulator fact `scalars[k] = X + cs[k]·G_k`. -/
theorem host_maskArith (s : ℕ) (hist : Hist) (acc : Acc) (df : SlotDef) (c : Fp2) (k : ℕ) (κ : Fp2) (X : shdP_K)
    (hk : P.kind s = .host) (hd1 : 1 ≤ slotD P s)
    (hdeg : IndDegLE (slotD P s)
      (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df))
    (hh : df.hosted = [(k, κ)]) (hcan : ∀ vals, (df.poly vals).Canon)
    (hz : cubeSum (ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df) =
      κ.toK shdP_U * X)
    (hacc : HostAcc acc k X (gJ P S a bRe bIm uRe uIm salts k))
    (hshape : k < S ∧ 0 < slotN P k ∧ slotN P k < 64 ∧ slotN P k * slotD P k + 2 ≤ 512) :
    SlotMaskArith P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c := by
  obtain ⟨hlen, hinv⟩ := hacc
  refine ⟨IndDegLE.add_smul hdeg (ZK60.Exec.Link.maskPoly_indDeg _ s _ _ hd1) _, ?_, hcan, ?_⟩
  · intro claimed hcl
    rw [hh] at hcl
    simp only [hostedSum, if_pos hlen, Except.ok.injEq] at hcl
    subst hcl
    refine ⟨Fp2.canon_add _ _, ?_⟩
    have hsK := scalar_host_toK P assign select plane pair S a bRe bIm uRe uIm salts s hist acc df c hk
    rw [hh] at hsK
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsK
    have hscC : ((sdJ P assign select plane pair S a bRe bIm uRe uIm salts).scalar s hist acc df c).Canon :=
      ofK_canon shdP_U shdP_hbij _
    rw [Fp2.toK_add shdP_U _ _ hscC (Fp2.canon_mul _ _), Fp2.toK_mul shdP_U shdP_hU, hsK, hinv]
    show _ = cubeSum (fun x => ConcreteSlots.slotPolynomial shdP_U shdP_hbij P (assign hist) (select s) plane pair s df x +
      c.toK shdP_U * jMask shdP_U P (mkMTable S a bRe bIm uRe uIm salts) s x)
    rw [cubeSum_add_smul, hz]
    ring
  · intro hk' hm
    rw [hh] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact hshape

end Kinds

/-! ## Non-vacuity -/

/-- Witness: an accumulator whose slot-`0` scalar is `1` and challenge `0` meets `HostAcc` at `X = 1`; failure control:
the empty accumulator does not (no slot `0`). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Acc
  premises acc := acc = { cs := [Fp2.zero], scalars := [Fp2.one] }
  honestAccepts acc := HostAcc acc 0 1 0 ∧ ¬ HostAcc {} 0 1 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨{ cs := [Fp2.zero], scalars := [Fp2.one] }, rfl, ⟨by decide, ?_⟩, fun h => absurd h.1 (by decide)⟩
  simp [Fp2.toK_one, Fp2.toK_zero]

end ZK60.Lib.SegmentRun.JHonest.SlotKindsJ
