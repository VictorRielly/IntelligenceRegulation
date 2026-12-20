import SitePlan
import SlotAccModel

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace ClaimSource

open Aeneas Aeneas.Std slot_ir_eval
open ZK60.Exec (Fp2)
open ZK60.B6b.TowerExec (TermJ)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (SourceLayout siteClaims)
open SlotVerify.Accumulate (modelClaim)
open private oneSite from ZK60Formal.Lib.SegmentRun.JHonest.BlockSources

/-- Match the native order of building accepted sites while checking each visited ordinal. -/
def collectFreshSites (g : SourceLayout) (seen : List Nat) :
    List accumulator.Claim → Option (List (Nat × List TermJ × Fp2))
  | [] => some []
  | claim :: rest => do
    let site ← oneSite g (modelClaim claim)
    guard (site.1 ∉ seen)
    let tail ← collectFreshSites g (site.1 :: seen) rest
    some (site :: tail)

private theorem fresh_cons (ord : Nat) (ords seen : List Nat) :
    (ord ∉ seen ∧ ords.Nodup ∧ ∀ key ∈ ords, key ∉ ord :: seen) ↔
      ((ord :: ords).Nodup ∧ ∀ key ∈ ord :: ords, key ∉ seen) := by
  constructor
  · rintro ⟨fresh, nodup, rest⟩
    refine ⟨List.nodup_cons.mpr ⟨fun repeated => rest ord repeated List.mem_cons_self, nodup⟩, ?_⟩
    intro key membership
    rcases List.mem_cons.mp membership with keyEquals | inRest
    · simpa [keyEquals] using fresh
    · exact fun already => rest key inRest (List.mem_cons_of_mem _ already)
  · rintro ⟨allDistinct, allFresh⟩
    obtain ⟨different, tailDistinct⟩ := List.nodup_cons.mp allDistinct
    refine ⟨allFresh ord List.mem_cons_self, tailDistinct, ?_⟩
    intro key inRest shared
    rcases List.mem_cons.mp shared with same | old
    · exact different (same ▸ inRest)
    · exact allFresh key (List.mem_cons_of_mem _ inRest) old

/-- Checking each ordinal once during the loop is equivalent to the model's final uniqueness check. -/
theorem collect_fresh_sites_eq (g : SourceLayout) (raw : List accumulator.Claim) (seen : List Nat) :
    collectFreshSites g seen raw = (do
      let built ← raw.mapM (fun claim => oneSite g (modelClaim claim))
      guard ((built.map Prod.fst).Nodup ∧ ∀ key ∈ built.map Prod.fst, key ∉ seen)
      some built) := by
  induction raw generalizing seen with
  | nil => simp [collectFreshSites, guard]
  | cons claim rest ih =>
    cases head : oneSite g (modelClaim claim) with
    | none =>
      simp [collectFreshSites, List.mapM_cons, head, Option.bind_eq_bind]
    | some site =>
      cases restRun : rest.mapM (fun claim => oneSite g (modelClaim claim)) with
      | none =>
        simp [collectFreshSites, List.mapM_cons, head, ih, restRun, guard, Option.bind_eq_bind]
      | some sites =>
        let ords := sites.map Prod.fst
        let tailOk := ords.Nodup ∧ ∀ key ∈ ords, key ∉ site.1 :: seen
        let allOk := (site.1 :: ords).Nodup ∧ ∀ key ∈ site.1 :: ords, key ∉ seen
        have relation : (site.1 ∉ seen ∧ tailOk) ↔ allOk := fresh_cons site.1 ords seen
        simp only [collectFreshSites, List.mapM_cons, head, ih, restRun, Option.bind_eq_bind, Option.bind_some]
        change (do guard (site.1 ∉ seen); let tail ← (do guard tailOk; some sites); some (site :: tail)) =
          (do guard allOk; some (site :: sites))
        by_cases fresh : site.1 ∉ seen <;> by_cases tail : tailOk
        · have complete := relation.mp ⟨fresh, tail⟩
          simp [guard, Option.bind_eq_bind, fresh, tail, complete]
        · have rejected : ¬ allOk := fun accepted => tail (relation.mpr accepted).2
          simp [guard, Option.bind_eq_bind, fresh, tail, rejected]
        · have rejected : ¬ allOk := fun accepted => fresh (relation.mpr accepted).1
          simp [guard, Option.bind_eq_bind, fresh, rejected]
        · have rejected : ¬ allOk := fun accepted => fresh (relation.mpr accepted).1
          simp [guard, Option.bind_eq_bind, fresh, rejected]

theorem site_claims_eq_fresh (g : SourceLayout) (raw : List accumulator.Claim) :
    siteClaims g (raw.map modelClaim) = (do
      guard (raw.length = g.count)
      let terms ← collectFreshSites g [] raw
      some (terms.map Prod.snd)) := by
  rw [siteClaims, collect_fresh_sites_eq, List.length_map, List.mapM_map]
  by_cases count : raw.length = g.count
  · cases built : raw.mapM (fun claim => oneSite g (modelClaim claim)) with
    | none => simp [guard, count, built, Option.bind_eq_bind, Function.comp_def]
    | some claims =>
      by_cases distinct : (claims.map Prod.fst).Nodup <;>
        simp [guard, count, built, distinct, Option.bind_eq_bind, Function.comp_def]
  · simp [guard, count, Option.bind_eq_bind]

end ClaimSource

#print axioms ClaimSource.collect_fresh_sites_eq
#print axioms ClaimSource.site_claims_eq_fresh
