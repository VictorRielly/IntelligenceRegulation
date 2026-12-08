/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-cen3 and on the block lane's matching finding (the
coordinator's rulings): **the first rung's bind statement read from the prover log** (piece 1 of the log-read W2
statement; generic in the reader, shared by the census and the block towers).

The joint first rung's weighted terms come from the outer bind (`bindJoint` draws `ws` and absorbs the sites on the
run transcript); the census window's chain (the child from `Tr.newTagged (ascii jointOpening) kJ`) only absorbs the
outer anchor. A header-only `JFirst.xOf₁` cannot read them, so the bind statement becomes a LOG reader:

* **`jcAtL J0 xR P`**: the base instance `J0` with `xOf₁ := xR P` (every other field `J0`'s); `jcAtL_childX`;
* **`XRFrozen .. a₁ xR`**: the reader's one premise: once a chain's first `a₁` entries are logged, the reader at
  every prefix of a step-family reading of the chain does not move when the log grows (`ljFamJ`'s readers' form);
* **`xRFrozen_oRd`**: a cut reader at a header absorb `p < a₁` (`LaterFamJ.oRd` at `Block.absAt hdr p`) meets it;
* `lmEq2_refl`, **`lmEq2_trans`** (to chain the reader's congruence with `ljSix_mem`);
* the census reader: **`ancTs C sJ cut anc`** (the bind's draws and sites traced back from the anchor,
  `FirstJointJCov.traceBindFromOuterAnchor`, batched by `claimBatch` as `firstJointR` does), **`tsRdS`** (the cut
  reader at the anchor's header position), **`tsRdS_frozen`**.

No premise carries a conclusion. No probability bound; no constant change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the census reader at a header whose anchor position is an absorb of
bytes naming no digest is the default for every log, while the positional reader returns the bytes; failure control:
at a squeeze the positional reader returns nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterFamJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (LMemEq2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (cutRdD oRd oRd_abs absAny)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (traceBindFromOuterAnchor R_J Ks_J)

/-! ## 1. The base instance at a log -/

section Inst

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F]

/-- **The first rung at the log `P`**: the base instance `J0` whose bind statement is the log reader `xR P`. -/
def jcAtL {Lg : Type} (J0 : JFirst F μ ν Qc M₁ M₂ Sx Q) (xR : Lg → List (TItem × Dig) → Sx) (P : Lg) :
    JFirst F μ ν Qc M₁ M₂ Sx Q :=
  { J0 with xOf₁ := xR P }

variable [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The child's statement at the log `P`**: the base instance's draws, the reader's bind statement. -/
theorem jcAtL_childX {Lg : Type} (J0 : JFirst F μ ν Qc M₁ M₂ Sx Q) (xR : Lg → List (TItem × Dig) → Sx) (P : Lg)
    (hdr : List (TItem × Dig)) :
    (jcAtL J0 xR P).childX hdr = (J0.bindDraws hdr).map (fun θ => (xR P (hdr.take J0.a₁), θ)) := rfl

/-- Every field but the bind statement is the base instance's: the child's window. -/
theorem jcAtL_a₂ {Lg : Type} (J0 : JFirst F μ ν Qc M₁ M₂ Sx Q) (xR : Lg → List (TItem × Dig) → Sx) (P : Lg) :
    (jcAtL J0 xR P).a₂ = J0.a₂ := rfl

end Inst

/-! ## 2. The reader's premise -/

section Frozen

variable {L : ℕ} (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)

/-- **The log reader is frozen on the step family**: when the chain (queries logged in `P`) has at least `a₁` entries,
at every prefix of a step-family reading the reader at any extension `P'` of `P` is the reader at `P`. -/
def XRFrozen {Sx : Type} (a₁ : ℕ) (xR : List (QB L × Dig) → List (TItem × Dig) → Sx) : Prop :=
  ∀ (c : ι) (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItF R Ks L × Dig)) (qs : List (QB L)),
    ((forestJ R Ks L st hinj hst).toEnc c).Chain H τ qs → (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' →
    ∀ Lr : List (TItem × Dig), JFam (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) τ Lr → a₁ ≤ τ.length →
      ∀ n, xR P' (Lr.take n) = xR P (Lr.take n)

/-- The positional reader at `p < a` reads the same off a header and off its first `a` entries. -/
theorem absAt_takeL (Lr : List (TItem × Dig)) {p a : ℕ} (hp : p < a) :
    Block.absAt (Lr.take a) p = Block.absAt Lr p := by
  unfold Block.absAt
  rw [List.getElem?_take_of_lt hp]

/-- **A cut reader at a header absorb before `a₁` is frozen** (`LaterFamJ.oRd_abs`). -/
theorem xRFrozen_oRd {γ β : Type} (A : OC (QB L) Dig γ) (x : List (QB L × Dig) → Dig → β) (dflt : β) (a₁ p : ℕ)
    (hp : p < a₁) :
    XRFrozen R Ks off st hinj hst Wf hW hW64 a₁ (fun P hdr => oRd A x dflt P (Block.absAt hdr p)) := by
  intro c H P P' τ qs hc hq hpre Lr hLr hlen n
  show oRd A x dflt P' (Block.absAt (Lr.take n) p) = oRd A x dflt P (Block.absAt (Lr.take n) p)
  by_cases hpn : p < n
  · rw [absAt_takeL Lr hpn]
    exact oRd_abs A R Ks off st hinj hst Wf hW hW64 x dflt H c hc P P' hq hpre Lr hLr p (by omega)
  · have hnone : Block.absAt (Lr.take n) p = none := by
      unfold Block.absAt
      rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
    rw [hnone]
    rfl

end Frozen

/-! ## 3. The member relation is an equivalence -/

section Mem

variable {D : Type} (W : UInt64 → ℕ)

theorem lmEq2_refl (τ : List (TItem × D)) (c : CSub D) : LMemEq2 W τ c c :=
  ⟨rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem lmEq2_trans {τ : List (TItem × D)} {c c' c'' : CSub D} (h1 : LMemEq2 W τ c c')
    (h2 : LMemEq2 W τ c' c'') : LMemEq2 W τ c c'' := by
  refine ⟨h1.a_eq.trans h2.a_eq, fun ha => (h1.al ha).trans (h2.al (h1.a_eq ▸ ha)), fun ha => ?_⟩
  exact (h1.st0 ha).trans (h2.st0 (h1.a_eq ▸ ha))

theorem lmEq2_forall₂_trans {τ : List (TItem × D)} :
    ∀ {cs cs' cs'' : List (CSub D)}, List.Forall₂ (LMemEq2 W τ) cs cs' → List.Forall₂ (LMemEq2 W τ) cs' cs'' →
      List.Forall₂ (LMemEq2 W τ) cs cs''
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (lmEq2_trans W h1 h2) (lmEq2_forall₂_trans t1 t2)

end Mem

/-! ## 4. The census reader: the terms traced back from the outer anchor -/

section Census

variable {L : ℕ} {ι : Type}

/-- **The joint first rung's weighted terms at a log** traced back from the outer anchor `anc`: the bind's `54`
squeeze digests and its sites (`traceBindFromOuterAnchor`), the draws `challengeFp2Of` of the digests, the terms of
`claimBatch` at the joint source shape `sJ` with zero draws allowed (`firstJointR`'s batch). -/
def ancTs (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp) (cut : List (QB L × Dig)) (anc : Dig) :
    Option (List WTerm) := do
  let (wsD, _, wc) ← traceBindFromOuterAnchor C cut anc
  let (_, ts) ← claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))]
    (wsD.map challengeFp2Of)
  pure ts

/-- **The census bind statement at the log `P`**: `ancTs` on the prover's log cut at the anchor's first absorption,
the anchor read at the header's position `pA` (`none` without one). -/
def tsRdS {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp) (pA : ℕ)
    (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) : Option (List WTerm) :=
  oRd A (ancTs C sJ) none P (Block.absAt hdr pA)

/-- **The census reader is frozen** at every bind window past the anchor's position. -/
theorem tsRdS_frozen {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp)
    (pA a₁ : ℕ) (hp : pA < a₁) {ι' : Type} (st : ι' → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k)
    (hW64 : ∀ k, Wf k ≤ 2 ^ 64) :
    XRFrozen R_J Ks_J off st hinj hst Wf hW hW64 a₁ (tsRdS A C sJ pA) :=
  xRFrozen_oRd R_J Ks_J off st hinj hst Wf hW hW64 A (ancTs C sJ) none a₁ pA hp

/-- At a header absorb naming the digest `r`, the census reader is `ancTs` on the log cut at `r`. -/
theorem tsRdS_eq {γ : Type} (A : OC (QB L) Dig γ) (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (sJ : Shp)
    (pA : ℕ) (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (lbl m : List UInt8) (d r : Dig)
    (he : hdr[pA]? = some (TItem.absorb lbl m, d)) (hr : digOf? m = some r) :
    tsRdS A C sJ pA P hdr = ancTs C sJ (cutAt absAny r (proverLog A P)) r := by
  unfold tsRdS Block.absAt
  rw [he]
  show cutRdD A (ancTs C sJ) none P m = _
  unfold cutRdD
  rw [hr]

end Census

/-! ## Non-vacuity -/

/-- The fixture header: an absorb of bytes naming no digest, then a squeeze. -/
def sblHdr : List (TItem × Dig) := [(.absorb [1] [7, 8], zeroDig), (.squeeze 0, zeroDig)]

/-- **The census reader at the anchor position of the fixture header is the default for every log, while the
positional reader returns the bytes**; failure control: at the squeeze the positional reader returns nothing. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises pA := pA = 0
  honestAccepts pA := Block.absAt sblHdr pA = some [7, 8]
    ∧ (∀ (A : OC (QB 64) Dig Unit) (C : ChainEncF Unit (ItF R_J Ks_J 64) (QB 64) Dig) (sJ : Shp)
        (P : List (QB 64 × Dig)), tsRdS A C sJ pA P sblHdr = none)
    ∧ Block.absAt sblHdr (pA + 1) = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : ℕ), rfl, rfl, fun A C sJ P => ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ.cutRdD_short A (ancTs C sJ) none P,
    rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLr
