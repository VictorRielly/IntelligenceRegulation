import ZK60Formal.Lib.SegmentRun.JHonest.BlkTowerTrueJ

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

namespace ClaimBind

open ZK60.Exec (Fp2)
open ZK60.Exec.Block (ZClaim)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims)
open ZK60.Lib.SegmentRun.JHonest.BlkTowerTrueJ (mapShield_facts siteClaims_facts openingInput_facts)
open ZK60.Lib.SegmentRun.JHonest.OwnedBlock (openingInput)

theorem installed_publication_values (a h : List ZClaim) (balance : ZClaim)
    (src : BlockSrc) (aValues hValues : List Fp2)
    (reads : openingInput mapShieldClaims a (h ++ [balance]) = .ok (src, aValues, hValues)) :
    aValues = src.a.map Prod.snd ∧ hValues = src.h.map Prod.snd ∧
      aValues.length = 111 ∧ hValues.length = 45 ∧ src.auditOk = true := by
  obtain ⟨sourceRead, aView, hView⟩ := openingInput_facts mapShieldClaims a h balance src aValues hValues reads
  obtain ⟨aSites, hSites, _, ha, hh, _, _, rfl⟩ := mapShield_facts sourceRead
  obtain ⟨aCount, _, aList⟩ := siteClaims_facts ha
  obtain ⟨hCount, _, hList⟩ := siteClaims_facts hh
  rw [← aList] at aView
  rw [← hList] at hView
  refine ⟨aView, ?_, ?_, ?_, rfl⟩
  · simpa only [List.map_append, List.map_singleton] using hView
  · rw [aView, List.length_map, aCount]
    rfl
  · rw [hView, List.length_append, List.length_map, hCount]
    rfl

end ClaimBind

#print axioms ClaimBind.installed_publication_values
