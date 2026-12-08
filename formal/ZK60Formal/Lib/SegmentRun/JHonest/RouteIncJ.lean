/-
The IN-C route clause at J (item 4 of the J8 lane record; the weakened clause of `CursorJGR.HonestCursorJG2`).

* `inc_route_J`: at every IN-C slot `i` and transcript, wherever the installed IN-C `define` accepts at the transcript's
  draws, `jStRoute` accepts. Unselected slots route trivially; at the selected slot 1 the definition is
  `incDefQZC`'s table list (`incDefQZC_eq_of_ok`), whose only IO table is the `Out` table, so `routeOk .output` holds.
* `inc_route_forall`: the clause in the form `HonestCursorJG2.hInDet` asks, at every cursor.

Non-vacuity: `routeOk .output` holds on a table list whose only IO table is one `Out` table (fixture); failure
control: two `Out` tables fail it.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.SlotClaimsHonest
import ZK60Formal.HonestShieldStageInArith

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.RouteIncJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.HonestShield ZK60.ProtocolClassify ZK60.HonestOpen
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (cfgAlgs inInstanceV)

/-- The route check at a selected lane accepts where `define` accepts with a routable table list (abstract in the
parameters, so no concrete `define` is unfolded). -/
theorem jStRoute_some_of (H : HIn → Dig) (P : BlockParams) (ln : Lane) (s : ℕ) (hist : Hist) (t : Tr) (df : SlotDef)
    (hdf : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 = .ok df) (hr : routeOk ln df.tabs = true) :
    jStRoute H P (some ln) s hist t = .ok () := by
  unfold jStRoute
  rw [hdf]
  simp [hr]

/-- The route check at an unselected slot accepts. -/
theorem jStRoute_none (H : HIn → Dig) (P : BlockParams) (s : ℕ) (hist : Hist) (t : Tr) :
    jStRoute H P none s hist t = .ok () := rfl

/-- **The IN-C route clause**: wherever the installed IN-C `define` accepts at the transcript's draws, the route
check accepts. -/
theorem inc_route_J (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (ch : List Fp2) (i : ℕ) (hist : Hist) (t : Tr) (df : SlotDef)
    (hdf : (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i hist
        (Tr.challengeFp2Vec P.H t ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df) :
    jStRoute P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
      (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (jIncSel i) i hist t = .ok () := by
  by_cases h1 : i = 1
  · subst h1
    have hroute : routeOk .output df.tabs = true := by
      have hvi : inInstanceV P = shdVi P.stageTag P.statement P.embeddingDigest P.inRow := by
        unfold inInstanceV cfgAlgs NativeWiring.algorithms NativeWiring.shieldConfig
        dsimp only
        rw [hEmb]
      have hdf' := hdf
      rw [hvi] at hdf'
      have hti : (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)).tiLog = 12 :=
        (shdP_incPub_logs P.statement P.embeddingDigest (embFoldL P.statement.inp)).1
      have hdl : (Tr.challengeFp2Vec P.H t ((StageV.atLog ((shdVi P.stageTag P.statement P.embeddingDigest
          P.inRow).bp (incCtx (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub ch))
          (incElog (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).pub
            (shdVi P.stageTag P.statement P.embeddingDigest P.inRow).geo.bLogN 1)).draws 1)).1.length = 17 := by
        rw [chalVec_length]
        show incDraws (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) 1 = 17
        simp [incDraws, hti]
      change StageV.incDefQZC (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp))
          (shdP_incGeo P.inRow) (incCtx (shdP_incPub P.statement P.embeddingDigest (embFoldL P.statement.inp)) ch)
          _ = .ok df at hdf'
      have hEq := incDefQZC_eq_of_ok _ _ _ hti _ hdl (chalVec_canon _ _ _) df hdf'
      rw [hEq]
      dsimp only
      simp [routeOk, ioLane]
    rw [show jIncSel 1 = some .output from rfl]
    exact jStRoute_some_of P.H _ .output 1 hist t df hdf hroute
  · rw [show jIncSel i = none by simp [jIncSel, h1]]
    exact jStRoute_none P.H _ i hist t

/-- The weakened route clause of `HonestCursorJG2.hInDet` at every IN-C cursor. -/
theorem inc_route_forall (P : NativeWiring.ShieldInstance) (hEmb : P.embeddingFold = embFoldL P.statement.inp)
    (ch : List Fp2) (i : ℕ) (recs : List SlotRec) (t : Tr) :
    ∀ df, (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).define i (histOf Fp2.zero Fp2.zero Fp2.zero recs)
        (Tr.challengeFp2Vec P.H t ((StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
          (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)).draws i)).1 = .ok df →
      jStRoute P.H (StageV.atLog ((inInstanceV P).bp (incCtx (inInstanceV P).pub ch))
        (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN i)) (jIncSel i) i
        (histOf Fp2.zero Fp2.zero Fp2.zero recs) t = .ok () :=
  fun df hdf => inc_route_J P hEmb ch i _ t df hdf

/-! ## Non-vacuity -/

/-- One `Out` table after an `A` table. -/
def fxRoute : List Tab := [.priv ⟨.a, [(0, Fp2.one)], 3, [], 0, 0⟩, .priv ⟨.out, [(0, Fp2.one)], 3, [], 0, 0⟩]

/-- Non-vacuity: `routeOk .output` holds on `fxRoute`; failure control: with a second `Out` table it fails. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List Tab
  premises l := l = fxRoute
  honestAccepts l := routeOk .output l = true ∧
    routeOk .output (l ++ [.priv ⟨.out, [(0, Fp2.one)], 3, [], 0, 0⟩]) = false

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨fxRoute, rfl, rfl, rfl⟩

end ZK60.Lib.SegmentRun.JHonest.RouteIncJ
