/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), item (f): **IN-C's side event `SWInCS.XinSdS` is rare at S**,
`Pr[XinSdS] ≤ OpnInBS.epsInS … qa`, at S's numbers `rH = (icsDS hL20 cfg sJ0).pH.rows` (`= 76`) and
`S = (pDS cfg).S` (`= 4`).

`SWTruS.xinSdS_bound` reduces `Pr[XinSdS]` to the bound of IN-C's opening event at the objects read at each oracle;
that bound is the reduction lane's gated part (C), `OpnInBS.jcsOpenBndInS`, at the same objects (S's families at the
prover's statement, the schedule `SWInCS.RtSS`, the salted extractor `cxS`, the endpoint `SWInCS.epSS`, the window
prover `(SWInCS.ApSS …).bind (ret ∘ f)`, header length `|hdr| + 4`, `rA = 41`). This file composes the two:

* **`xinSdS_boundS`**: `Pr[XinSdS … rH S …] ≤ epsInS … qa` (four `u126 (qa + qRIS) 2` terms, three `bndB` terms;
  `FixNXS3`'s IN-C accounting, the constant does not move).

Named inputs, none a conclusion: the public facts `hL20`, `hhf`, `hs`, `hL`, `hL64`, `hK`, `hbij`, `hU`, `hv`, `hp`;
the IN-C decoder's canonicity `hcan` in part (C)'s form (core and hiding canonicity, `FinalCSJ3`'s; `SWTruS` uses
its first half); the window system's `hopsA` (as in `SWInCS.hcInSd_S`); the adversary's budget `hA`, `hq`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at S's deployed configuration the two numbers this file fixes are `76`
and `4`, and each extraction term is below `1` at `q = 2^64`; failure control: a one-absorb trace that the empty log
does not absorb breaks `OpnICg.AbsIn` (part (C)'s transfer premise is not automatic).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnInBS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTruS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWInBd

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Circuit (GF gP)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sBS sIS sBTS sJTS aSg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AdaptDeployedJ (aProj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinalSJ (AdvS sOfA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWInCS (RtSS ApSS XinSdS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (pre0T)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnInBS (TrIS epsInS jcsOpenBndInS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Exec.StageV (StageSeg)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.Lib.SegmentRun.JHonest
open scoped ENNReal

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (R : ClassifyRunPublicP shieldS0)
  (cfg : JDeployedConfigS Hdr PB Θ R)
  (hhf : ∀ s : ClsStmt Hdr, 64 + ((cfg.hw s.hdr).shape.length + (cfg.hw s.hdr).params.length
    + (cfg.hw s.hdr).chunk.length + 84) ≤ Lq)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]

/-- **(f): IN-C'S SIDE EVENT IS RARE AT S** (`SWTruS.xinSdS_bound` at part (C)'s gated bound
`OpnInBS.jcsOpenBndInS`): `Pr[XinSdS … rH S …] ≤ epsInS … qa` at S's numbers `rH = (icsDS hL20 cfg sJ0).pH.rows`,
`S = (pDS cfg).S`, for an adversary of `qa` queries with `qa + qRIS + 1 ≤ 2^102`. -/
theorem xinSdS_boundS (hL64 : Lq < 2 ^ 64) (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hK : Fintype.card K = gP ^ 2)
    (hv : (jsoPfI 10 0 (pDS cfg)).Valid) (hp : JHdrPinS cfg.hw) (sJ0 : ClsStmt Hdr)
    (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
      OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (s0 : ClsStmt Hdr) (A : AdvS Hdr Lq)
    (hcan : ∀ (s : ClsStmt Hdr) (G : QB Lq → Dig) r b x y, (decOS Lq cfg s r b x).run G = some y →
      Block.CoreCanon y.1.1.core ∧ ∀ z ∈ y.1.1.closes, Block.HidingCanon z)
    (n0 : ℕ) {β' : Type} (f : OutS → β') (ops : β' → List Op)
    (hopsA : ∀ (G : QB Lq → Dig) (T : TrIS Lq hL20 R cfg s0 A G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ Lq) ∧
        ops (((ApSS Lq R cfg sJ0 decOut d0 o0 s0 A).bind (fun a => OC.ret (f a))).run G)
          = pre0T (RtSS Lq hL20 R cfg hhf (sOfA Lq s0 A G)) T ++ rest)
    (qa : ℕ) (hA : A.Bounded qa) (hq : qa + BndTwS.qRIS cfg + 1 ≤ 2 ^ 102) :
    prH (XinSdS Lq hL20 R cfg hhf hs hL U sJ0 decOut d0 o0 s0 A n0 (icsDS hL20 cfg sJ0).pH.rows (pDS cfg).S f ops)
      ≤ epsInS Lq hL20 R cfg hs hL hL64 U hbij hK hv sJ0 qa :=
  SWTruS.xinSdS_bound Lq hL20 R cfg hhf hs hL U hU sJ0 decOut d0 o0 s0 A
    (fun s G r b x y h => (hcan s G r b x y h).1) n0 _ _ f ops hopsA _
    (jcsOpenBndInS Lq hL20 R cfg hhf hs hL hL64 U hU hbij hK hv hp sJ0 decOut d0 o0 s0 A hcan f ops hopsA qa hA hq)

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg (AbsIn absIn_fail)

/-- Premises (failure control): a trace with one absorb that no query of the empty log absorbs breaks `AbsIn` (part
(C)'s transfer premise is not automatic). Honest: at S's deployed configuration (`SWTr.fxCfgS`) the numbers this file
fixes are `rH = 76` and `S = 4` at every statement, and each salted extraction term of `epsInS` is below `1` at
`q = 2^64`. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ClsStmt Unit
  premises _ := ¬ AbsIn (L := 64) (fun _ => some []) [(TItem.absorb [] [], zeroDig)] []
  honestAccepts s := (icsDS (L := 2 ^ 20) le_rfl fxCfgS s).pH.rows = 76 ∧ (pDS fxCfgS).S = 4
    ∧ u126 (2 ^ 64) 2 < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨(), zeroDig, 0⟩, absIn_fail, OpnInBS.rowsH_S (2 ^ 20) le_rfl _ fxCfgS _, OpnInBS.pS_S _ fxCfgS,
    ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.Kinds.jso_u126_lt_one 2 (by norm_num)⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWInBd
