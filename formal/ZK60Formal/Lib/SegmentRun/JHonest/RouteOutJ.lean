/-
The OUT-C route clause at J (item 4 of the J8 lane record): `HonestCursorJG2.hOutDet`'s route conjunct, unconditional.

* `outc_route_J`: at every OUT-C slot `i`, history and transcript, `jStRoute` accepts. Unselected slots route
  trivially; at the selected slot 0 the installed `define` is `outcDefIO`, which never refuses (`outcDefIO_ok`: its
  table list is fixed), and its only IO table is the `Inp` table, so `routeOk .input` holds.

Non-vacuity: `routeOk .input` holds on a list whose only IO table is one `Inp` table (fixture); failure control: an
extra `Out` table makes it fail.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RouteIncJ
import ZK60Formal.RunStgShieldDg

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.RouteOutJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs outInstanceV)
open ZK60.Lib.SegmentRun.JHonest.RouteIncJ (jStRoute_some_of jStRoute_none)

/-- **The OUT-C route clause**: at every OUT-C slot, history and transcript, the route check accepts. -/
theorem outc_route_J (P : NativeWiring.ShieldInstance) (i : ℕ) (hist : Hist) (t : Tr) :
    jStRoute P.H (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN) (jOutcSel i) i hist t =
      .ok () := by
  by_cases h0 : i = 0
  · subst h0
    rw [show jOutcSel 0 = some .input from rfl]
    have hdf : (StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).define 0 hist
        (t.challengeFp2Vec P.H ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws 0)).1 =
        StageV.outcDefIO (rcVerdict (shdP_outcPub P.statement P.weightsDigest) P.verdict) (shdP_outcGeo P.outRow)
          (t.challengeFp2Vec P.H ((StageV.atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN).draws 0)).1 :=
      rfl
    rw [outcDefIO_ok] at hdf
    refine jStRoute_some_of P.H _ .input 0 hist t _ hdf ?_
    simp [routeOk, ioLane]
  · rw [show jOutcSel i = none by simp [jOutcSel, h0]]
    exact jStRoute_none P.H _ i hist t

/-! ## Non-vacuity -/

/-- One `Inp` table after an `A` table. -/
def fxRouteIn : List Tab := [.priv ⟨.a, [(0, Fp2.one)], 3, [], 0, 0⟩, .priv ⟨.inp, [(0, Fp2.one)], 3, [], 0, 0⟩]

/-- Non-vacuity: `routeOk .input` holds on `fxRouteIn`; failure control: an extra `Out` table makes it fail. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises l := l = fxRouteIn
  honestAccepts l := routeOk .input l = true ∧
    routeOk .input (l ++ [.priv ⟨.out, [(0, Fp2.one)], 3, [], 0, 0⟩]) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨fxRouteIn, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.RouteOutJ
