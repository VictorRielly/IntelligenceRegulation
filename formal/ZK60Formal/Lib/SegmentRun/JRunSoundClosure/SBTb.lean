/-
Profile J v2 (D109), lane J7b: **the outer bind's trace-back at ANY start digest** (the census reader fact `hR`).

`FirstJointJCov.traceBindFromOuterAnchor_of_chain` states the trace-back at the start digest `digOfNat 0` with chain
premises naming the digests `digOfNat n` (a fixture form: on an oracle run the chain's digests are the oracle's
answers). **`tbfoaG`** is its twin at any start digest `d0`, the anchor being the chain's own last digest: on a log
whose entries are oracle answers with no collision, holding every query of the bind's absorb chain from `d0` and its
`54` squeezes, `traceBindFromOuterAnchor` at the last digest returns the squeeze digests, the root and the sites.

No premise carries a conclusion (the premises are the log's queries and answers, the bind's shape). No probability
bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `FirstJointJCov`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstJointJCov
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBTb

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov

/-- **THE OUTER BIND'S TRACE-BACK AT ANY START DIGEST** (module header). -/
theorem tbfoaG {L : ℕ} {ι : Type}
    (C : ChainEncF ι (ItF R_J Ks_J L) (QB L) Dig) (H : QB L → Dig) (P : List (QB L × Dig))
    (hP : ∀ e ∈ P, e.2 = H e.1)
    (hnc : NoCollL P)
    (key : Option Dig) (root : Dig) (wc : List SiteJ)
    (hb : ∀ o ∈ bindSitesOps wc root, match o with
      | .absorb l x => l.length < 2 ^ 64 ∧ x.length < 2 ^ 64 ∧ 48 + l.length + x.length ≤ L
      | .squeeze => 48 ≤ L)
    (hdec : decBindOps (opsToPairs (bindSitesOps wc root)) = some (root, wc))
    (absIts : List (ItF R_J Ks_J L)) (it0 : ItF R_J Ks_J L) (tail : List (ItF R_J Ks_J L))
    (sqIts : List (ItF R_J Ks_J L)) (ws : List Dig) (d0 : Dig)
    (hits_eq : absIts = it0 :: tail)
    (habs_eq : absIts = opsToIts (L := L) key (bindSitesOps wc root) hb)
    (h0 : isBindRootIt it0 = true)
    (htail_f : ∀ it ∈ tail, isBindRootIt it = false)
    (hlen_tail : tail.length + 1 ≤ 1136)
    (hsq_chain : sqDigsOf (chainSeg C H [] (chainSeg C H [] d0 absIts).2 sqIts).1 = some ws)
    (hsq_len : sqIts.length = 54)
    (habs_sub : ∀ q ∈ chainSegQs C H d0 absIts, q ∈ P.map Prod.fst)
    (hsq_sub : ∀ q ∈ chainSegQs C H (chainSeg C H [] d0 absIts).2 sqIts, q ∈ P.map Prod.fst) :
    traceBindFromOuterAnchor C P (chainSeg C H [] (chainSeg C H [] d0 absIts).2 sqIts).2 =
      some (ws, root, wc) := by
  have htb_sq := traceBackStep_chain C H hP hnc (chainSeg C H [] d0 absIts).2 sqIts hsq_sub
  rw [hsq_len] at htb_sq
  have htb_abs := traceBackUntil_chain C H hP hnc isBindRootIt d0 it0 h0 tail 1136
    hlen_tail htail_f (by simpa [hits_eq] using habs_sub)
  have habs_src := absPairsOf_chainSeg_opsToIts C H key (bindSitesOps wc root)
    hb (bindSitesOps_all_absorb _ _) d0
  have habs' : absPairsOf (chainSeg C H [] d0 (it0 :: tail)).1 =
      some (opsToPairs (bindSitesOps wc root)) := by
    rw [← hits_eq, habs_eq]; exact habs_src
  unfold traceBindFromOuterAnchor
  dsimp only [bind, Option.bind, Pure.pure]
  rw [htb_sq]
  dsimp only
  rw [hsq_chain]
  dsimp only
  rw [hits_eq, htb_abs]
  dsimp only
  rw [habs']
  dsimp only
  rw [hdec]

/-! ## Non-vacuity -/

/-- The source module's non-vacuity (`FirstJointJCov`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBTb
