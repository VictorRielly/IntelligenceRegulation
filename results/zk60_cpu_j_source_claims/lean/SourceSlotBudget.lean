import SourcePreparedSpace
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace ClaimSource

open Aeneas.Std slot_ir_eval
open ZK60.Exec (HIn Dig Fp2 Tr)
open ZK60.Exec.Block (ZClaim Claims4 Acc Tab Priv BlockParams Hist SlotProof SlotRec buildClaim histOf)
open ZK60.J (Lane TermClaim)
open ZK60.J.Blk (jSlotStep jSlotsLoop jSlotStep_ok selected)
open ZK60.Lib.SegmentRun.JHonest.AuditJ (pushedPrivs Built jSlotClaims_built)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (shieldA shieldH)
open SlotVerify.Accumulate (modelClaim)

def ClaimPartBound (cap : Nat) (claims : Claims4) : Prop :=
  (∀ claim ∈ claims.a, claim.parts.length ≤ cap) ∧ (∀ claim ∈ claims.h, claim.parts.length ≤ cap)

def DefinedPartBound (cap : Nat) (P : BlockParams) : Prop :=
  ∀ slot history draws definition, P.define slot history draws = .ok definition →
    ∀ table, Tab.priv table ∈ definition.tabs → table.slices.length + 2 ≤ cap

private theorem pushed_priv_present (sel : Option Lane) (cm : ZK60.Exec.Block.Cm) (table : Priv) :
    ∀ tabs, table ∈ pushedPrivs sel cm tabs → Tab.priv table ∈ tabs := by
  intro tabs
  induction tabs with
  | nil => simp [pushedPrivs]
  | cons head tail ih =>
    cases head with
    | eq _ _ =>
      intro present
      exact List.mem_cons_of_mem _ (ih present)
    | pub _ =>
      intro present
      exact List.mem_cons_of_mem _ (ih present)
    | priv priv =>
      intro present
      simp only [pushedPrivs, List.mem_append] at present
      rcases present with first | later
      · split at first
        · exact List.mem_cons.mpr (Or.inl (congrArg Tab.priv (List.mem_singleton.mp first)))
        · simp at first
      · exact List.mem_cons_of_mem _ (ih later)

private theorem built_parts_bounded (P : BlockParams) (rho es : List Fp2) (cap : Nat)
    {tables : List Priv} {claims : List ZClaim}
    (paired : List.Forall₂ (Built P rho es) tables claims)
    (limit : ∀ p ∈ tables, p.slices.length + 2 ≤ cap) : ∀ z ∈ claims, z.parts.length ≤ cap := by
  induction paired with
  | nil => simp
  | @cons p z tail more built paired ih =>
    intro claim member
    rcases List.mem_cons.mp member with first | later
    · subst claim
      obtain ⟨_, eq⟩ := built
      simpa [eq, buildClaim] using limit p List.mem_cons_self
    · exact ih (fun table present => limit table (List.mem_cons_of_mem _ present)) claim later

theorem slot_parts_bounded (H : HIn → Dig) (P : BlockParams) (k slot : Nat) (hist : Hist)
    (proof : SlotProof) (acc : Acc) (t : Tr)
    (result : SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (ran : jSlotStep H P k slot hist proof acc t = .ok result) (cap : Nat)
    (initial : ClaimPartBound cap acc.claims) (defines : DefinedPartBound cap P) :
    ClaimPartBound cap result.2.1.claims := by
  rcases result with ⟨r, next, routed, ending⟩
  obtain ⟨_, _, definition, claims, _, verified, reads, rfl⟩ :=
    jSlotStep_ok H P k slot hist proof acc t r next routed ending ran
  obtain ⟨a, h, aEq, hEq, aBuilt, hBuilt⟩ := jSlotClaims_built P (selected k slot)
    r.rho r.es r.terms definition.tabs 0 acc.claims [] claims routed reads
  have newA := built_parts_bounded P r.rho r.es cap aBuilt
    (fun table member => defines slot hist r.draws definition verified table
      (pushed_priv_present (selected k slot) .a table definition.tabs member))
  have newH := built_parts_bounded P r.rho r.es cap hBuilt
    (fun table member => defines slot hist r.draws definition verified table
      (pushed_priv_present (selected k slot) .h table definition.tabs member))
  constructor
  · change ∀ claim ∈ claims.a, _
    rw [aEq]
    intro claim member
    exact (List.mem_append.mp member).elim (initial.1 claim) (newA claim)
  · change ∀ claim ∈ claims.h, _
    rw [hEq]
    intro claim member
    exact (List.mem_append.mp member).elim (initial.2 claim) (newH claim)

/-- Part caps on the verifier-owned definitions are maintained by the complete native model slot loop. -/
theorem slot_loop_parts_bounded (H : HIn → Dig) (P : BlockParams) (k : Nat) (b g a : Fp2)
    (cap : Nat) (defines : DefinedPartBound cap P) :
    ∀ proofs : List SlotProof, ∀ recs slot acc routed t
      (output : List SlotRec × Acc × List (Lane × TermClaim) × Tr),
      jSlotsLoop H P k b g a recs slot proofs acc routed t = .ok output →
      ClaimPartBound cap acc.claims → ClaimPartBound cap output.2.1.claims := by
  intro proofs
  induction proofs with
  | nil =>
    intro recs slot acc routed t output ran initial
    simp only [jSlotsLoop, Except.ok.injEq] at ran
    subst output
    exact initial
  | cons proof rest ih =>
    intro recs slot acc routed t output ran initial
    simp only [jSlotsLoop] at ran
    split at ran
    · cases ran
    · rename_i record next new ending checked
      exact ih (recs ++ [record]) (slot + 1) next (routed ++ new) ending output ran
        (slot_parts_bounded H P k slot (histOf b g a recs) proof acc t _ checked cap initial defines)

private theorem sum_bound_by_elem (xs : List Nat) (cap : Nat)
    (bounded : ∀ n ∈ xs, n ≤ cap) : xs.sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    have lower := bounded head List.mem_cons_self
    have remainder := ih (fun x member => bounded x (List.mem_cons_of_mem _ member))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add lower remainder).trans (Nat.le_of_eq (Nat.add_comm _ _))

/-- The fixed 64-bit verifier has ample term storage for a bounded installed A/H claim census. -/
theorem prepared_budget_of_parts_64 (a h : List accumulator.Claim) (balance : accumulator.Claim)
    (architecture : System.Platform.numBits = 64)
    (aCount : a.length ≤ 111) (hCount : h.length ≤ 44)
    (aParts : ∀ claim ∈ a, claim.parts.val.length ≤ 4)
    (hParts : ∀ claim ∈ h, claim.parts.val.length ≤ 4)
    (balanceParts : balance.parts.val.length ≤ 88) :
    preparedTermBudget a h balance ≤ Usize.max := by
  have aBound := sum_bound_by_elem (a.map (siteTermBound shieldA)) (4 * shieldA.messageWords + 2)
    (by
      intro value member
      obtain ⟨claim, present, rfl⟩ := List.mem_map.mp member
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (aParts claim present)) 2)
  have hBound := sum_bound_by_elem (h.map (siteTermBound shieldH)) (4 * shieldH.messageWords + 2)
    (by
      intro value member
      obtain ⟨claim, present, rfl⟩ := List.mem_map.mp member
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hParts claim present)) 2)
  rw [List.length_map] at aBound hBound
  have sumA := aBound.trans (Nat.mul_le_mul_right _ aCount)
  have sumH := hBound.trans (Nat.mul_le_mul_right _ hCount)
  have sumBalance := Nat.mul_le_mul_right shieldH.messageWords balanceParts
  unfold preparedTermBudget
  refine (Nat.add_le_add (Nat.add_le_add sumA sumH) sumBalance).trans ?_
  rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, architecture]
  decide +kernel

end ClaimSource

#print axioms ClaimSource.slot_loop_parts_bounded
#print axioms ClaimSource.prepared_budget_of_parts_64
