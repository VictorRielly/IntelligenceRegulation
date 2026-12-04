/-
D102 step 7, lane J7 CLOSURE (profile J, `w16b6j-dev-v1`), the OC-adversary model (coordinator ruling 2026-12-04
19:57:30Z, item 1): **the run adversary is a query-bounded oracle computation, and each block's prover is that
adversary followed by a replay of the run's operations; the blocks' query bounds are THEOREMS.**

In `jrun_knowledge_c2` the segments `segs G` and the block provers `(bi k).A` are free: `segs` is an arbitrary function
of the whole oracle and each `(bi k).A` must replay the run (`hRp`) while being `q`-bounded (`hA`), which the record
(section C) shows is not jointly dischargeable at that generality. Here, additively (`jrun_knowledge_m5`, `_c1`, `_c2`
untouched):
* `Adv : OC (QB L) Dig (List (List UInt8))` with `Adv.Bounded qa`; the segments are its output (`jcSegs Adv`);
* the verifier's own components are oracle-independent: the statement digest `stmtD0` and the block digests `bdig0`;
* block `k`'s prover is `jcProver Adv (rep k)`: the adversary, then a replay `rep k` of the run's operations before
  block `k`, with `rep k s` bounded by `qr k` queries (`hbiA`, `hrepB`);
* `hRp` becomes `hrep`: the replay's output, run on the adversary's segments, is the run's operations before block `k`
  and the decoded frame, on every trace (the same equation `Replays` states, now about the replay alone);
* `hA` is DISCHARGED: block `k`'s prover makes at most `qa + qr k` queries (`jcProver_bounded`), the adversary's plus
  the replay's, stated explicitly in every block term (`JcBlk … (qa + qr k)`);
* `hcsIO` is DISCHARGED: block `k`'s claim semantics is `withIO` of an A/H part and the IO reading `(f k).Xc` (`hcs`,
  a construction equation, `rfl` for the constructed `bi`), so the IO extraction stability `hXs` gives it
  (`withIO_hcsIO`); only `hXs` remains.
The prover's log is the adversary's log followed by the replay's (`jcProver_log`): the form the remaining extraction-stability
premise `hXs` takes (D89; `cutAt_append`).

Still open here (record): the construction of `rep` with `hrep` (the run verifier's operations before block `k` as
oracle queries: header, `bind_root`, IN-C, and each earlier block's stage absorbs, root/slot/mask operations and the
block tower's terminal, which depends on the oracle through the inner tower transcript), `hdec` for it, `hXs`, and everything `jrun_knowledge_c2` leaves open.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a one-query adversary and an empty replay: the composed prover is
bounded by `1 + 0` (`ncProver_bounded`), runs as the replay on the adversary's output, and its log is the adversary's
query followed by nothing (`ncProver_log`); failure fixture `ncProver_not_bounded0`: the same prover is NOT bounded by
`0` queries, so the budget `qa + qr k` is not vacuous.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Blocks
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Adv

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Blocks
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role SiteJ)
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (StgVw stgVw stgCuts VwLoc)
open scoped ENNReal

/-! ## 1. The adversary and the block provers -/

section Prover

variable {L : ℕ} {β : Type}

/-- **The run's segments**: the adversary's output at the oracle. -/
def jcSegs (Adv : OC (QB L) Dig (List (List UInt8))) : (QB L → Dig) → List (List UInt8) := fun G => Adv.run G

/-- **Block `k`'s prover**: the run adversary, then the replay on its segments. -/
def jcProver (Adv : OC (QB L) Dig (List (List UInt8))) (rep : List (List UInt8) → OC (QB L) Dig β) :
    OC (QB L) Dig β :=
  Adv.bind rep

/-- The prover runs as the replay on the adversary's segments. -/
theorem jcProver_run (Adv : OC (QB L) Dig (List (List UInt8))) (rep : List (List UInt8) → OC (QB L) Dig β)
    (G : QB L → Dig) : (jcProver Adv rep).run G = (rep (Adv.run G)).run G :=
  OC.run_bind G Adv rep

/-- **The prover's query budget**: the adversary's plus the replay's. -/
theorem jcProver_bounded {Adv : OC (QB L) Dig (List (List UInt8))} {rep : List (List UInt8) → OC (QB L) Dig β}
    {qa qr : ℕ} (hAdv : Adv.Bounded qa) (hrep : ∀ s, (rep s).Bounded qr) : (jcProver Adv rep).Bounded (qa + qr) :=
  OC.Bounded.bind hAdv hrep

/-- **The prover's log is the adversary's log followed by the replay's.** -/
theorem jcProver_log (Adv : OC (QB L) Dig (List (List UInt8))) (rep : List (List UInt8) → OC (QB L) Dig β)
    (G : QB L → Dig) :
    ((jcProver Adv rep).runLog G).2 = (Adv.runLog G).2 ++ ((rep (Adv.run G)).runLog G).2 :=
  OC.runLog_bind G Adv rep

end Prover

/-! ## 2. Run soundness in the OC-adversary model -/

section RunOC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE IN THE OC-ADVERSARY MODEL** (D102 step 7, J7 closure; ruling
19:57:30Z item 1): `jrun_knowledge_c2` with the segments the output of a `qa`-query adversary `Adv`, the statement and
block digests oracle-independent (`stmtD0`, `bdig0`), block `k`'s prover the adversary followed by the replay `rep k`
(`hbiA`), the replay premise `hRp` restated on the replay alone (`hrep`), the query bounds `hA` DISCHARGED at
`qa + qr k` (`jcProver_bounded`), and `hcsIO` DISCHARGED from `hXs` with the claim semantics' IO part `withIO` of the
IO reading (`hcs`). Every other hypothesis is `jrun_knowledge_c2`'s at these instances. -/
theorem jrun_knowledge_oc (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64)
    -- the statement's header
    {Hdr : Type} (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    -- J's installed block parameters
    (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    -- the frame decoder's limits and expansion
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    -- the stages: W16R2's IN-C contract at J's IN-C verifier, OUT-C's verifier
    (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV)
    -- the run's components, installed
    (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk (List SiteJ) JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) stmtD0)
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) bdig0)
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (hEv : ∀ G, (R G).evalClaims = jEvalClaims)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (List SiteJ) JointProof)
    (l : ℕ)
    -- the run adversary: an oracle computation making at most `qa` queries; the segments are its output
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (absOf : QB L → Option (List UInt8))
    (Lg : (QB L → Dig) → List (QB L × Dig)) (epX : StgVw L → Block.ZClaim → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- block `k`'s prover: the adversary, then a replay `rep k` of the run's operations before block `k` (at most
    -- `qr k` queries), whose output is the run's (D89)
    (rep : ℕ → List (List UInt8) → OC (QB L) Dig JOut) (qr : ℕ → ℕ) (hrepB : ∀ k s, (rep k s).Bounded (qr k))
    (hbiA : ∀ k, (bi k).A = jcProver Adv (rep k))
    (hrep : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l
        (jcSegs Adv) G) k (hk : k < ZK60.J.blocks),
      (rep k (Adv.run G)).run G
        = (((jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb
            hRs).preOps (fun _ => 23) T k ++ jStageOps k (bdig0 k), (T.blk k hk).fr.2), (T.blk k hk).fr.1))
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJf εJl εIn εOut : ℝ≥0∞) (εfirst εlater : ℕ → ℝ≥0∞)
    -- J's joint tower: the first rung (D89) and the later rungs
    (W2GoodJ : (QB L → Dig) → Prop)
    (hFirstJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ W2GoodJ G ∧ ¬ WideOK E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G) ≤ εJf)
    (hLaterJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G ∧ ¬ W2GoodJ G) ≤ εJl)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G
      ∧ JStageIOV U ev xJ absOf Lg epX Vi p epRoot Vo JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l (jcSegs Adv)
        (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb hRs) G
      ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    -- the chaining's common reading of J's planes
    (π : K → GF) (ix : Ct × Cw → ℕ)
    -- block `k`'s deterministic facts (`JcBlk`) and the IO reading's extraction stability (D89)
    {ιL πL κL : Type} [Fintype ιL] [Fintype πL] [Fintype κL]
    (hdec : ∀ k < ZK60.J.blocks, JcDec key domain k (bi k))
    (f : ∀ k, k < ZK60.J.blocks → JcBlk U key domain hs hL (by omega) fams π ix ιL πL κL k (bi k) (qa + qr k))
    (hXs : ∀ k (hk : k < ZK60.J.blocks), ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G →
      (f k hk).Xc (bcu key domain hs hL (bi k) G) (brt (bi k) G) = jcXr xJ absOf Lg E R (jcSegs Adv) G)
    -- block `k`'s claim semantics: its A/H part `csAH k`, its IO part J's matrix as the IO reading `Xc` reads it
    (csAH : ℕ → Cuts3 L → RootsO → Cm → Block.ZClaim → K)
    (hcs : ∀ k (hk : k < ZK60.J.blocks), (bi k).csX = withIO U ev k (csAH k) (f k hk).Xc) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l (jcSegs Adv) U ev (jcXr xJ absOf Lg E R (jcSegs Adv)) G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi (jcXr xJ absOf Lg E R (jcSegs Adv)) G))
      ≤ (εJf + εJl) + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k
          + (if h : k < ZK60.J.blocks then (f k h).eM else 0) + (if h : k < ZK60.J.blocks then (f k h).eSc else 0)
          + (if h : k < ZK60.J.blocks then (f k h).eRel else 0) + (if h : k < ZK60.J.blocks then (f k h).eLk else 0))
        + ∑ k ∈ Finset.range ZK60.J.blocks, (if h : k < ZK60.J.blocks then (f k h).eIO else 0) := by
  refine jrun_knowledge_c2 U hU hK2 key domain hs hL hL20 hL64 hw s hhf tag ioIn ioOut checkOpening Rp srcEval tags
    kOpen nttLog first lim mLim expand maxTower Vi p Gs I cx0 epRoot Vo (fun _ => stmtD0) (fun _ => bdig0) E R hE hRb
    hRs hRd hEv JT l (jcSegs Adv) ev xJ absOf Lg epX fams hF hW h24 bi hjp hhl ?_ ?_ InSat OutSat εJf εJl εIn εOut
    εfirst εlater W2GoodJ hFirstJ hLaterJ hIn hOut hFirst hLater π ix (fun k => qa + qr k) ?_ hdec f hXs
  · intro G T k hk
    unfold Replays
    rw [hbiA k, jcProver_run]
    exact hrep G T k hk
  · intro G hRA k hk c
    rw [hcs k hk]
    exact withIO_hcsIO U ev k (csAH k) (f k hk).Xc _ _ _ (hXs k hk G hRA) c
  · intro k _
    rw [hbiA k]
    exact jcProver_bounded hAdv (hrepB k)

end RunOC

/-! ## 3. Non-vacuity -/

section NonVac

/-- A query of the fixture (`L = 0`): no key, the empty message. -/
def ncQ : QB 0 := (none, ⟨[], by simp⟩)

/-- The fixture's adversary: one query, then the empty segment list. -/
def ncAdv : OC (QB 0) Dig (List (List UInt8)) := .ask ncQ fun _ => .ret []

/-- The fixture's replay: no query. -/
def ncRep : List (List UInt8) → OC (QB 0) Dig Unit := fun _ => .ret ()

theorem ncAdv_bounded : ncAdv.Bounded 1 := fun _ => trivial

/-- The composed prover is bounded by the adversary's one query plus the replay's none. -/
theorem ncProver_bounded : (jcProver ncAdv ncRep).Bounded (1 + 0) :=
  jcProver_bounded ncAdv_bounded (fun _ => trivial)

/-- **Failure fixture**: the composed prover is not bounded by `0` queries. -/
theorem ncProver_not_bounded0 : ¬ (jcProver ncAdv ncRep).Bounded 0 := fun h => h

/-- The composed prover's log is the adversary's query, then nothing. -/
theorem ncProver_log (G : QB 0 → Dig) :
    ((jcProver ncAdv ncRep).runLog G).2 = [(ncQ, G ncQ)] := by
  rw [jcProver_log]
  rfl

/-- The component's non-vacuity (gate convention): the one-query adversary and the empty replay meet the model's
premises (the adversary bounded by `1`, the replay by `0`), and the composed prover is bounded by `1 + 0`, runs as
the replay on the adversary's output, and logs exactly the adversary's query. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ncAdv.Bounded 1 ∧ ∀ s, (ncRep s).Bounded 0
  honestAccepts _ := (jcProver ncAdv ncRep).Bounded (1 + 0) ∧ ¬ (jcProver ncAdv ncRep).Bounded 0
    ∧ ∀ G : QB 0 → Dig, ((jcProver ncAdv ncRep).runLog G).2 = [(ncQ, G ncQ)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨ncAdv_bounded, fun _ => trivial⟩, ncProver_bounded, ncProver_not_bounded0, ncProver_log⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
