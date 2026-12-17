/-
Profile J v2 (D109), lane J7b, the census data `co` (the coordinator's ruling (4) of 12:10Z), part 0: **the replay
group of `CenOpAS.J7CenOpS` at S's replay** `PreOC := SBX.PreOCS Lq cfg (KcS.kcS Lq cfg Xs (KcS.RpS ..) (KcS.BpS ..))`
(the final instance's replay; the hashing steps by queries `Xs` are the reduction lane's `XsS`).

* **`qPreC cs`** `:= 14,695 + (kcTailB cs + 0)` (the replay's prefix and the continuation's tail budget at the
  components' costs `cs`);
* **`hPreC`** (`J7CenOpS.hPre`): at every statement and frames the replay asks at most `qPreC cs` queries, from the
  components' budgets `hb` (`QLVAcc.BoundedBy` of `Xs s` at `cs`) and the IN-C shape `hIn` (`QCntS.PreOCS_bounded`,
  `KcSB.kcS_bounded`);
* **`hqPreC`** (`J7CenOpS.hqPre`): from the numeric fit `14,695 + (kcTailB cs + 0) ≤ 2^25`;
* **`hPreMC`** (`J7CenOpS.hPreM`): `KcS.kcS_hPreMS` at the census's frames `(advF A).run G` and the public facts read
  off `hdom`; one instance input, the named fact `hX` (`Xs s` runs as S's records at every oracle);
* **`NoTraceC`**, **`PreWC`**: the exact statements of the fields `hPre_no_trace` and `hPreW` at S's families (the
  reduction lane's item: key and tag separation of the replay's queries), so the owner proves them in this form.

No premise carries a conclusion: `hX`, `hb`, `hIn` are component facts of `Xs`, `hfit` a numeric fit, `hdom` the
public domain pin. No probability bound; the constant is untouched (`qPre` enters `J7CenOpS.bound` only through
`hqPre`).

Satisfiability: `hfit` holds at the reduction lane's verifier costs (`kcTailB ≤ 1,217,439`, so `qPre ≤ 1,232,134`);
`hX`, `hb`, `hIn` are the reduction lane's `XsS` facts.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the concrete budget `KcSB.fxCs 2` the fit holds (`qPreC = 15,012`);
failure control: at slot cost `2^25` it fails.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KcSB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenOpAS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FarDepSJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBC0

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify ZK60.Exec.Link
open ZK60.Exec.StageV (IncV)
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b
open ZK60.B6b.TowerExec (LaterP LaterTail decodeJoint SiteJ jointOpening)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JPrivacy.JDeployedConstsJ (jRunDomainBytes)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt Costs BoundedBy)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS hs_of_domS hL_of_domS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcS RpS BpS kcS_hPreMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcSB (kcTailB kcS_bounded fxCs fxB_two)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (PreOCS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (noCollB traceBindAbs traceFirstFromSq forestJ1)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)

/-! ## 1. The replay's budget and the replay equation at S -/

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **The census replay's query count at the components' costs `cs`**: the prefix (`14,695`) and the continuation's
tail. -/
def qPreC (cs : Costs (SigJ PB (viDS cfg) (pDS cfg))) : ℕ := 14695 + (kcTailB cs + 0)

/-- **`J7CenOpS.hPre` AT S**: the final instance's replay asks at most `qPreC cs` queries at every statement and
frames, given the components' budgets `hb` and the IN-C shape `hIn`. -/
theorem hPreC (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (cs : Costs (SigJ PB (viDS cfg) (pDS cfg)))
    (hb : ∀ s, BoundedBy (RpS Lq hL20 cfg s) (BpS Lq cfg s) (Xs s) cs)
    (hIn : ∀ d : JInSeg (viDS cfg) (pDS cfg), cs.PIn d) :
    ∀ o : ClsStmt Hdr × List (List UInt8),
      (PreOCS Lq cfg (kcS Lq cfg Xs (RpS Lq hL20 cfg) (BpS Lq cfg)) o).Bounded (qPreC cfg cs) :=
  fun o => PreOCS_bounded cfg Lq _ (kcTailB cs + 0)
    (fun b t0 d x => kcS_bounded Lq cfg Xs (RpS Lq hL20 cfg) (BpS Lq cfg) cs hb hIn b t0 d x) o

/-- **`J7CenOpS.hqPre` AT S** from the numeric fit. -/
theorem hqPreC (cs : Costs (SigJ PB (viDS cfg) (pDS cfg))) (hfit : 14695 + (kcTailB cs + 0) ≤ 2 ^ 25) :
    qPreC cfg cs ≤ 2 ^ 25 := hfit

/-- **`J7CenOpS.hPreM` AT S** (at the final instance's families `cfg.pubAt`, `icsDS hL20 cfg`, `cfg.baseEntry`,
`cfg.hw`, `cfg.key`, `cfg.domain`, any prover `A`): on every trace over the prover's frames whose joint attachment
decodes to `(fr, tail)`, the replay returns `(T.tr2, T.root, T.wc, fr)`. Named instance fact: `hX`. -/
theorem hPreMC (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (hdom : cfg.domain = jRunDomainBytes)
    (hX : ∀ s G, RunsAt G (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G)
      (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
      (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) (Xs s))
    (A : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) :
    ∀ s G
      (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
        (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
        (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
        (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
      (PreOCS Lq cfg (kcS Lq cfg Xs (RpS Lq hL20 cfg) (BpS Lq cfg)) (s, (advF A).run G)).run G
        = some (T.tr2, T.root, T.wc, fr) :=
  fun s G T fr tail hJ =>
    kcS_hPreMS Lq hL20 cfg Xs (hs_of_domS hdom) (hL_of_domS hdom hL20) s G ((advF A).run G) (hX s G) T fr tail hJ

end AtS

/-! ## 2. The two fields owned by the reduction lane, in the exact field form -/

section Owned

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}

/-- **`J7CenOpS.hPre_no_trace`'s statement** at a replay `PreOC` and joint key `kJ` (the reduction lane's item: the
replay's fresh queries carry no `forestJ1` bind or first trace). -/
def NoTraceC (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) : Prop :=
  ∀ o G t (ht : t < ((PreOC o).runLog G).2.length) (P : List (QB L × Dig)),
    noCollB (P ++ ((PreOC o).runLog G).2.take t) = true →
    ((PreOC o).runLog G).2[t].1 ∉ (P ++ ((PreOC o).runLog G).2.take t).map Prod.fst →
    traceBindAbs (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t) ((PreOC o).runLog G).2[t].1
      = none ∧
    traceFirstFromSq kJ (forestJ1 (L := L) kJ hLJ) (P ++ ((PreOC o).runLog G).2.take t)
      ((PreOC o).runLog G).2[t].1 = none

/-- **`J7CenOpS.hPreW`'s statement** at a replay `PreOC` and prover `A` (the reduction lane's item: the replay does not
change the W2 table read at the attachment's first later root). -/
def PreWC {K' : Type} [Field K'] [Algebra GF K'] (U : K') (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → WireVerify.PublicInstance PB)
    (base : Entry (WireVerify.Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncLJ.RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn (Vs s)) p)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP)))
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) : Prop :=
  ∀ s G
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G) (iI (Vs s) G)
      (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
    (fr : LaterP) (tail : LaterTail),
    decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail) →
    Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
        ((advF A).runLog G).2 fr.nextRoot

end Owned

/-! ## Non-vacuity -/

section NonVac

/-- The fit at the concrete budget `fxCs 2`: `14,695 + 317 = 15,012 ≤ 2^25`. -/
theorem fx_fit : 14695 + (kcTailB (fxCs 2) + 0) ≤ 2 ^ 25 := by rw [fxB_two]; norm_num

/-- A block step's slot cost is part of the tail's budget. -/
theorem slots_le_tail {S : Sig} (cs : Costs S) : cs.slots 0 ≤ kcTailB cs := by
  unfold kcTailB
  have h0 : ZK60.Lib.SegmentRun.JPrivacy.QLVAcc.blockB cs 0
      ≤ ((List.range blocks).map (ZK60.Lib.SegmentRun.JPrivacy.QLVAcc.blockB cs)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩)
  have h1 : cs.slots 0 ≤ ZK60.Lib.SegmentRun.JPrivacy.QLVAcc.blockB cs 0 := by
    unfold ZK60.Lib.SegmentRun.JPrivacy.QLVAcc.blockB
    omega
  omega

/-- **Failure control**: at slot cost `2^25` the fit fails. -/
theorem fx_fit_fail : ¬ (14695 + (kcTailB (fxCs (2 ^ 25)) + 0) ≤ 2 ^ 25) := by
  have h := slots_le_tail (fxCs (2 ^ 25))
  change 2 ^ 25 ≤ kcTailB (fxCs (2 ^ 25)) at h
  omega

/-- The replay count's fit at the concrete budget `fxCs 2`; failure control at slot cost `2^25`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 2
  honestAccepts n := 14695 + (kcTailB (fxCs n) + 0) ≤ 2 ^ 25 ∧ ¬ (14695 + (kcTailB (fxCs (2 ^ 25)) + 0) ≤ 2 ^ 25)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 : ℕ), rfl, fx_fit, fx_fit_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBC0
