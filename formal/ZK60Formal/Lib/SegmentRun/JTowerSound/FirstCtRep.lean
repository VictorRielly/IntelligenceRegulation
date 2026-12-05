/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), fifth piece: **the plan, anchor
and run chains as members of the verifier's logged chains** (the open premise of the assembly, in the form the
closure lane's replay listing `rep` and its `hrep` give).

`FirstCtOrd.stM_run` takes the three chains as `Chain` facts with every query in the run's log. The closure lane's
assembly (`FinJH.jrun_JH`) names a replay listing `rep G : List (ι × List It)` and `hrep` (every query of every listed
chain's recomputation is in the run's log). Here:

* **`rep_chain`**: a listed chain `(c, hds) ∈ rep` is a `Chain` of its recomputation's queries, all in the log;
* **`stM_rep`**: `stM_run` with the plan, anchor and run chains given as listed members `(cp, hdsP)`, `(ca, hdsA)`,
  `(cr, hdsR)` of `rep`: the statement behind the parent message is `J.childX` of the run chain's reading.

So the assembly's open premise is exactly: **the plan, anchor and run chains are listed in `rep G`** (three membership
facts, the form of `TailRepG.HListG` for `c_T`), plus the readers' facts `hiP`, `hiA` (the plan's item `iP` absorbs
the anchor's last digest, the anchor's item `iA` the run chain's) and the parent message naming the plan's last digest.

Named premises (none carrying a conclusion): `hrep` (the assembly's own), the three memberships, `hiP`, `hiA`, `hm`, the
fuel bounds; the side events `hng` (no guess) and `hnc` (no collision) as in `stM_run`. No probability bound.

Witness (`nonVacuity`): the listed-chain fact at the one-item fixture of `FirstCtCarry` (`tRemC_ok`) and the
membership of a listed pair (`repX_mem`); failure fixture `repX_not`: a pair not listed is not a member.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtOrd
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtCarry

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtRep

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower (JFirst)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ stM_run)

/-! ## 1. A listed chain -/

section Rep

variable {ι It Q D : Type}

/-- **A listed chain is a chain of logged queries**: `(c, hds) ∈ rep` and `hrep` give the chain of `hds`'s items from
the root `c` with its recomputation's queries, all in the log. -/
theorem rep_chain (C : ChainEncF ι It Q D) (Stp : Steps It) (H : Q → D) (rep : List (ι × List It))
    (Lg : List (Q × D))
    (hrep : ∀ q ∈ rep, ∀ z ∈ OC.queries H ((C.toEnc q.1).chainOC (q.2.flatMap Stp.items)), z ∈ Lg.map Prod.fst)
    (c : ι) (hds : List It) (hmem : (c, hds) ∈ rep) :
    (C.toEnc c).Chain H ((C.toEnc c).chainFrom H [] (hds.flatMap Stp.items))
        (OC.queries H ((C.toEnc c).chainOC (hds.flatMap Stp.items)))
      ∧ ∀ y ∈ OC.queries H ((C.toEnc c).chainOC (hds.flatMap Stp.items)), y ∈ Lg.map Prod.fst := by
  refine ⟨?_, hrep (c, hds) hmem⟩
  have h := (C.toEnc c).chain_chainFrom H (hds.flatMap Stp.items) [] [(C.toEnc c).start] .nil
  rw [ChainEnc.chainOC, OC.queries_ask]
  simpa using h

end Rep

/-! ## 2. The statement on `c_T` from the listing -/

section J

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))

/-- **The statement on `c_T` from the listed plan, anchor and run chains** (`FirstCtOrd.stM_run` with the three chains
taken from the replay listing `rep`). -/
theorem stM_rep {γ : Type} (A : OC (QB L) Dig γ) (iP iA f : ℕ) (lbl : List UInt8) (H : QB L → Dig)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2) (hnc : NoCollL (A.runLog H).2) (m : List UInt8)
    (Stp : Steps (ItF R Ks L)) (rep : List (ι × List (ItF R Ks L)))
    (hrep : ∀ q ∈ rep, ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc q.1).chainOC (q.2.flatMap Stp.items)),
      z ∈ (A.runLog H).2.map Prod.fst)
    (cp ca cr : ι) (hdsP hdsA hdsR : List (ItF R Ks L))
    (hmP : (cp, hdsP) ∈ rep) (hmA : (ca, hdsA) ∈ rep) (hmR : (cr, hdsR) ∈ rep)
    (hiP : absAtR ((((forestJ R Ks L st hinj hst).toEnc cp).chainFrom H [] (hdsP.flatMap Stp.items)).map
        (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H
        (((forestJ R Ks L st hinj hst).toEnc ca).chainFrom H [] (hdsA.flatMap Stp.items))))
    (hiA : absAtR ((((forestJ R Ks L st hinj hst).toEnc ca).chainFrom H [] (hdsA.flatMap Stp.items)).map
        (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H
        (((forestJ R Ks L st hinj hst).toEnc cr).chainFrom H [] (hdsR.flatMap Stp.items))))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H
      (((forestJ R Ks L st hinj hst).toEnc cp).chainFrom H [] (hdsP.flatMap Stp.items))))
    (hfp : (((forestJ R Ks L st hinj hst).toEnc cp).chainFrom H [] (hdsP.flatMap Stp.items)).length + 1 ≤ f)
    (hfa : (((forestJ R Ks L st hinj hst).toEnc ca).chainFrom H [] (hdsA.flatMap Stp.items)).length + 1 ≤ f)
    (hfr : (((forestJ R Ks L st hinj hst).toEnc cr).chainFrom H [] (hdsR.flatMap Stp.items)).length + 1 ≤ f) :
    stM J R Ks off st hinj hst A iP iA f lbl (A.runLog H).2 m
      = J.childX ((((forestJ R Ks L st hinj hst).toEnc cr).chainFrom H [] (hdsR.flatMap Stp.items)).map
        (toTE (toTFK R Ks L off))) := by
  obtain ⟨hp, hqp⟩ := rep_chain (forestJ R Ks L st hinj hst) Stp H rep (A.runLog H).2 hrep cp hdsP hmP
  obtain ⟨ha, hqa⟩ := rep_chain (forestJ R Ks L st hinj hst) Stp H rep (A.runLog H).2 hrep ca hdsA hmA
  obtain ⟨hr, hqr⟩ := rep_chain (forestJ R Ks L st hinj hst) Stp H rep (A.runLog H).2 hrep cr hdsR hmR
  exact stM_run R Ks off st hinj hst J A iP iA f lbl H hng hnc m cp ca cr hp ha hr hqp hqa hqr hiP hiA hm hfp hfa hfr

end J

/-! ## Fixtures -/

section NonVac

/-- A two-entry listing. -/
def repX : List (Fin 2 × List Bool) := [(0, [true]), (1, [])]

theorem repX_mem : ((1 : Fin 2), ([] : List Bool)) ∈ repX := by decide

/-- **Failure fixture**: a pair not listed is not a member. -/
theorem repX_not : ((0 : Fin 2), ([] : List Bool)) ∉ repX := by decide

/-- The component's non-vacuity (gate convention, module header): a listed pair is a member (`repX_mem`) and the
shift fixture `FirstCtCarry.tRemC_ok`; failure fixture `repX_not`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 64
  premises _ := ((0 : Fin 2), ([] : List Bool)) ∉ repX
  honestAccepts d := ((1 : Fin 2), ([] : List Bool)) ∈ repX
    ∧ tRem FirstCtCarry.wC [(TItem.absorb [] [], d)] = some 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(0 : Fin 64), repX_not, repX_mem, FirstCtCarry.tRemC_ok 0⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtRep
