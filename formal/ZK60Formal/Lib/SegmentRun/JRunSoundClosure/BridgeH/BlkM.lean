/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the H-INDEXED FIRST RUNG, part 5 (first block-bound
transfer): **`M`'s bound `jM_bound` with J's block verifier at the oracle-indexed first rung** (`JBlockM.lean`
untouched).

`jM_bound` is `measure_mono` into two events that do not read the first rung (`EvMJ`, `EvXJ`: `M`'s chain event and
the extraction failure at `M`'s columns) plus the pointwise cover `jm_cover`, whose premises `hdec`/`hsq` are stated
at a fixed `J`. At the oracle-indexed first rung the event is `evM` at `jcJpH J fH G` per oracle; the cover is applied
at `J := jcJpH J fH G` for the oracle `G` at hand, with `M`'s profile transported field-wise (`jcPrH`: a `JMProf`
reads `J.P` only) and the two events identified with the original profile's by `rfl` (`evMJ_jpH`, `evXJ_jpH`; checked
cheap: 3.7 GiB). So:

* **`jM_boundH`**: `prH (fun G => ∃ bga rs acc, JAccW key domain (jcJpH J fH G) k … ∧ ¬ MTrue …) ≤ jMEps …`, the SAME
  bound as `jM_bound`. Premises as `jM_bound`'s, except `hdec`/`hsq`, stated for the parameters at every oracle
  (`∀ G₀ G, JBlockAcc key domain (jcJpH J fH G₀) k … G … → …`); at J these come from the frame decoder and the run's
  header (R1b `jcDec_inst`, `hsq` by the header), which do not read the first rung.
* `evM_jcAtH`: `jrun_knowledge_H`'s `hM` event IS `jM_boundH`'s at `bi.jp = J` (`rfl` up to `hjp`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the transported profile at `BlkRep.ncJP`-style parameters keeps every
field (`jcPrH_S`, `jcPrH_hdrLen`), and the constant family gives back the original parameters (`Run.jcJpH_const`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b.TowerExec (FirstBlock)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
open scoped ENNReal

/-! ## 1. `M`'s profile at the oracle-indexed parameters -/

section Prof

variable {L : ℕ} {SrcC FP : Type} {J : JParams SrcC FP}

/-- **`M`'s profile transported** to the parameters at oracle `G` (it reads `J.P` only). -/
def jcPrH (pr : JMProf J) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) : JMProf (jcJpH J fH G) :=
  ⟨pr.tag, pr.S, pr.hdrLen, pr.hdrSq, pr.hS, pr.hlen, pr.hsq⟩

theorem jcPrH_S (pr : JMProf J) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcPrH pr fH G).S = pr.S := rfl

theorem jcPrH_hdrLen (pr : JMProf J) (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G : QB L → Dig) :
    (jcPrH pr fH G).hdrLen = pr.hdrLen := rfl

end Prof

/-! ## 2. The two events do not read the first rung -/

section Ev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

theorem evMJ_jpH (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) {SrcC FP : Type}
    {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (G₀ : QB L → Dig) (A : OC (QB L) Dig JOut) (G : QB L → Dig) :
    EvMJ U hbij (jcPrH pr fH G₀) L h64 key domain hs hL A G = EvMJ U hbij pr L h64 key domain hs hL A G := rfl

end Ev

/-! ## 3. `M`'s bound at the oracle-indexed first rung -/

section Bound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **`hM` at the oracle-indexed first rung**: the probability that J's block verifier, with the first rung
`fH (liftH G)`, accepts while some functional `M` received is false of `msX`'s table is at most `jMEps` (the bound of
`jM_bound`). -/
theorem jM_boundH (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (L : ℕ) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k : ℕ) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hgt : J.P.geom.slots.length = J.P.geom.terms.length)
    (hgeomL : ∀ j, j < J.P.geom.slots.length → 1 ≤ (slotShape J.P j).2.2
      ∧ 56 + 16 * ((slotShape J.P j).2.2 + 1) ≤ L ∧ 55 + 16 * slotTerms J.P j ≤ L)
    (hrowsM : 8 * (2 * pr.S + 4) ≤ L) (hk : 0 < J.P.nFunctionals)
    (msX : Cuts3 L → RootsO → List (ℕ × List Fp2) → K)
    (hms : ∀ cu rt ts, msX cu rt ts = Link.msOfTab U pr.S (Link.colsC pr.tag L (by omega) cu.2.1 rt.2.1) ts)
    (q : ℕ) (A : OC (QB L) Dig JOut) (hA : A.Bounded q) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hdec : ∀ G₀ G : QB L → Dig, JBlockAcc key domain (jcJpH J fH G₀) k pr.hdrLen G (A.run G) →
      CoreCanon (A.run G).2 ∧ CoreShape J.P.geom (A.run G).2)
    (hsq : ∀ G₀ G : QB L → Dig, JBlockAcc key domain (jcJpH J fH G₀) k pr.hdrLen G (A.run G) →
      Link.sqN (A.run G).1.1 = pr.hdrSq) :
    prH (fun G : QB L → Dig => ∃ bga rs acc, JAccW key domain (jcJpH J fH G) k pr.hdrLen G (A.run G) bga rs acc
      ∧ ¬ MTrue U (msX (cutsOf key domain hs hL A G) (rootsOf (A.run G).2)) (acc.fs ++ acc.hostFs))
      ≤ jMEps (K := K) J.P.nFunctionals pr.S q := by
  have h64 : 64 ≤ L := by omega
  have hbij := ZK60.Hiding.fp2_bijective hK2 hU seven_not_square
  refine le_trans (MeasureTheory.measure_mono ?_) ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add (evMJ_bound U hbij pr L h64 key domain hs hL hL64 hk q A hA)
      (extract_fail_jm pr.tag L h64 key domain hs hL 256 12 q A hA)))
  intro G hG
  rw [Set.mem_ofPred_eq] at hG
  exact jm_cover U hU hbij (jcPrH pr fH G) L hL20 hL64 key domain hs hL k hPm hgt hgeomL hrowsM msX hms A
    (fun G' h => hdec G G' h) (fun G' h => hsq G G' h) G hG

/-- **`jrun_knowledge_H`'s `hM` event is `jM_boundH`'s** at a block instance whose parameters are `J`. -/
theorem evM_jcAtH {L : ℕ} (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
    {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf} {SrcC FP : Type} (bi : BlkInst K L SrcC FP S Lay)
    (fH : (HIn → Dig) → SrcC → FirstBlock FP) (k : ℕ) (G : QB L → Dig) :
    evM U key domain hs hL k (jcAtH bi fH G) G
      = ∃ bga rs acc, JAccW key domain (jcJpH bi.jp fH G) k bi.hdrLen G (bi.A.run G) bga rs acc
        ∧ ¬ MTrue U (bi.msX (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) (acc.fs ++ acc.hostFs) := rfl

end Bound

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- `M`'s fixture profile on `ncJP` (no slots, `S = 0`, header length 0). -/
def ncPr : JMProf ncJP where
  tag := MTag.legacy
  S := 0
  hdrLen := 0
  hdrSq := 0
  hS := by norm_num
  hlen := by decide
  hsq := by decide

/-- The component's non-vacuity (gate convention): the transported profile at two oracles keeps `M`'s size and header
length, and the constant family gives back the parameters. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := jcJpH (L := 256) ncJP (fun _ => ncJP.first) ncG0 = ncJP
  honestAccepts _ := (jcPrH ncPr ncFH ncG0).S = (jcPrH ncPr ncFH ncG1).S
    ∧ (jcPrH ncPr ncFH ncG0).hdrLen = ncPr.hdrLen

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), jcJpH_const _ _, rfl, rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.BlkM
