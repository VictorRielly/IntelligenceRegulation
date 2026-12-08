/-
Profile J v2 (D109), D105's own-query route (3), step (c), the probability step: **a kind's event at the stage prover
read AT THE STATEMENT THE PROVER OUTPUTS, bounded through a twin with `nX` counted off-chain positions, with no union
over statements.**

The S twins (`RepTwI.sInRepTS`, `OutTwS.sOutRepTS`) take a statement `s`. At the final theorem the stage prover is the
prover `P : OC (S × X)` followed by the replay at the statement `P` outputs, inside the replay (`atStmt Rf`, the
`FinASJ.aF` reading). Its off-chain positions at an oracle `H` are those of the FIXED-statement replay at `(P.run H).1`
after the adversary `sndOC P` (same log, same output), so each fixed-statement `hoff` gives the statement-read `hoff`
at the same `nX`, and `FDoomK.FirstKind.prob_le_bind` gives ONE `bndB` term (no sum over statements: the constant is
not multiplied).

* **`prob_le_twinX`**: `Pr[Ev ∧ K.Ev (A.bind R)] ≤ bndB K qa qR nX` from agreement of `R` with a twin `R'` on `Ev` and
  `hoff` of the twin at `nX` (`RepChI.FirstKind.prob_le_twin` with `nX` counted positions);
* `atStmt`, `sndOC`, `sndOC_runLog`, `bind_atStmt_runLog`, **`offAt_congr`** (an off-chain position reads only the
  adversary's log length and the stage prover's log and output), **`hoff_stmt`** (fixed-statement `hoff` for every
  adversary gives the statement-read `hoff`);
* **`prob_le_twinStmt`**: the kind's event at `P.bind (atStmt Rf)` on `Ev` within `bndB K qa qR nX`, from agreement of
  `Rf` with the twin `Rf'` at the prover's own statement on `Ev`, the twin's query bound and its fixed-statement
  `hoff`.

Named premises: `hag` (agreement on the event, at S: `RepTwIT.sInRepTS_agree_trace` / `OutShS.sOutRepTS_agree_traceS`
on accepted runs), `hRb` (the twin's query bound), `hS` (the fixed-statement `hoff`, at S: `RepTwI.sInRepTS_hoff`,
`OutPadS.sOutRepTS_hoffS`). None carries a conclusion. The constant is unchanged (`FixNXS.fixNX_le`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the `FSChain.smallChain` fixture, the statement-read prover
`zeroProver` with a statement attached and the hashing replay `RepChI.fxRV` has NO off-chain position at any oracle
(transported by `offAt_congr` from `RepChI.fx_rv_rc`), so its `hoff` holds at `nX = 0`; failure control: the replay
asking an off-chain link is not the chain (`FDoomB.fx_rc_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepChI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.QCntS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwIT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinASJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS

open ZK60 ZK60.Sound ZK60.Exec ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OffAt ReplayChain fxRBad fx_rc_fail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK (bndB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI (ev_congr bind_runLog_congr fxRV fx_rv_rc)
open scoped ENNReal

/-! ## 1. The twin bound with counted off-chain positions -/

section Twin

variable {Lq : ℕ} {β : Type}

/-- **THE KIND'S EVENT AT A REPLAY, ON AN EVENT WHERE ITS TWIN AGREES, WITH `nX` OFF-CHAIN POSITIONS OF THE TWIN**:
within `bndB K qa qR nX`. -/
theorem prob_le_twinX (K : FirstKind Lq β) {α : Type} (A : OC (QB Lq) Dig α) (R R' : α → OC (QB Lq) Dig β)
    (Ev : (QB Lq → Dig) → Prop) (hag : ∀ G, Ev G → (R (A.run G)).runLog G = (R' (A.run G)).runLog G)
    (qa : ℕ) (hA : A.Bounded qa) (qR : ℕ) (hRb : ∀ a, (R' a).Bounded qR) (nX : ℕ)
    (hoff : ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt K.C K.S K.heads A R' H t → t ∈ F) :
    prH (fun G => Ev G ∧ K.Ev (A.bind R) G) ≤ bndB K qa qR nX :=
  le_trans (prH_mono fun G hG => (ev_congr K _ _ G (bind_runLog_congr A R R' G (hag G hG.1))).mp hG.2)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomK.FirstKind.prob_le_bind K A R' qa hA qR hRb nX hoff)

end Twin

/-! ## 2. The replay read at the prover's statement -/

section Stmt

variable {It Q D : Type} (C : ChainEnc It Q D) {S X β : Type}

/-- **The replay at the statement the prover outputs** (`FinASJ.aF`'s reading, inside the replay). -/
def atStmt (Rf : S → X → OC Q D β) : S × X → OC Q D β := fun b => Rf b.1 b.2

/-- The prover with its statement dropped (same queries). -/
def sndOC (P : OC Q D (S × X)) : OC Q D X := P.bind fun b => .ret b.2

theorem sndOC_runLog (H : Q → D) (P : OC Q D (S × X)) : (sndOC P).runLog H = ((P.run H).2, (P.runLog H).2) := by
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, sndOC, OC.run_bind]
    rfl
  · rw [sndOC, OC.runLog_bind]
    simp [OC.runLog]

/-- **The statement-read stage prover's log is the fixed-statement one's at the prover's own statement.** -/
theorem bind_atStmt_runLog (H : Q → D) (P : OC Q D (S × X)) (Rf : S → X → OC Q D β) :
    (P.bind (atStmt Rf)).runLog H = ((sndOC P).bind (Rf (P.run H).1)).runLog H := by
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, OC.runLog_fst, OC.run_bind, OC.run_bind, sndOC, OC.run_bind]
    rfl
  · rw [OC.runLog_bind, OC.runLog_bind, sndOC_runLog]
    have h : (sndOC P).run H = (P.run H).2 := by rw [← OC.runLog_fst, sndOC_runLog]
    rw [h]
    rfl

/-- **An off-chain position reads only the adversary's log length and the stage prover's log and output.** -/
theorem offAt_congr (St : Steps It) {α α' : Type} (heads : β → List It) (A : OC Q D α) (R : α → OC Q D β)
    (A' : OC Q D α') (R' : α' → OC Q D β) (H : Q → D)
    (h1 : (A.runLog H).2.length = (A'.runLog H).2.length) (h2 : (A.bind R).runLog H = (A'.bind R').runLog H) (t : ℕ) :
    OffAt C St heads A R H t ↔ OffAt C St heads A' R' H t := by
  have h3 : (A.bind R).run H = (A'.bind R').run H := by rw [← OC.runLog_fst, h2, OC.runLog_fst]
  unfold OffAt
  rw [h1, h2, h3]

/-- **THE FIXED-STATEMENT `hoff` FOR EVERY ADVERSARY GIVES THE STATEMENT-READ `hoff`, AT THE SAME `nX`.** -/
theorem hoff_stmt (St : Steps It) (heads : β → List It) (P : OC Q D (S × X)) (Rf : S → X → OC Q D β) (nX : ℕ)
    (hS : ∀ (s : S) (A' : OC Q D X) (H : Q → D), ∃ F : Finset ℕ, F.card ≤ nX ∧
      ∀ t, OffAt C St heads A' (Rf s) H t → t ∈ F) (H : Q → D) :
    ∃ F : Finset ℕ, F.card ≤ nX ∧ ∀ t, OffAt C St heads P (atStmt Rf) H t → t ∈ F := by
  obtain ⟨F, hF, hm⟩ := hS (P.run H).1 (sndOC P) H
  refine ⟨F, hF, fun t ht => hm t ((offAt_congr C St heads P (atStmt Rf) (sndOC P) (Rf (P.run H).1) H ?_ ?_ t).mp ht)⟩
  · rw [sndOC_runLog]
  · exact bind_atStmt_runLog H P Rf

end Stmt

/-! ## 3. The bound at the prover's own statement -/

section Bnd

variable {Lq : ℕ} {S X β : Type}

/-- **A KIND'S EVENT AT THE STAGE PROVER READ AT THE PROVER'S OWN STATEMENT, ONE `bndB` TERM**: on an event where the
replay agrees with its twin at the prover's statement, within `bndB K qa qR nX`, from the twin's query bound and its
fixed-statement `hoff` at `nX` for every adversary. -/
theorem prob_le_twinStmt (K : FirstKind Lq β) (P : OC (QB Lq) Dig (S × X)) (Rf Rf' : S → X → OC (QB Lq) Dig β)
    (Ev : (QB Lq → Dig) → Prop)
    (hag : ∀ G, Ev G → (Rf (P.run G).1 (P.run G).2).runLog G = (Rf' (P.run G).1 (P.run G).2).runLog G)
    (qa : ℕ) (hP : P.Bounded qa) (qR : ℕ) (hRb : ∀ s x, (Rf' s x).Bounded qR) (nX : ℕ)
    (hS : ∀ (s : S) (A' : OC (QB Lq) Dig X) (H : QB Lq → Dig), ∃ F : Finset ℕ, F.card ≤ nX ∧
      ∀ t, OffAt K.C K.S K.heads A' (Rf' s) H t → t ∈ F) :
    prH (fun G => Ev G ∧ K.Ev (P.bind (atStmt Rf)) G) ≤ bndB K qa qR nX :=
  prob_le_twinX K P (atStmt Rf) (atStmt Rf') Ev hag qa hP qR (fun b => hRb b.1 b.2) nX
    (hoff_stmt K.C K.S K.heads P Rf' nX hS)

end Bnd

/-! ## 4. The IN-C twin's query bound -/

section InBnd

open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepT sInRepTS okDec okS padS stgInS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.QCntS (inPreD_bounded)

variable {L : ℕ} {Bytes InSeg : Type}

/-- **IN-C's twin asks at most** the fresh transcript, the header, the position tag's and the decoder's budgets and
IN-C's `2 + inLen` operations. -/
theorem sInRepT_bounded (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (stg : List Op) (ok : InSeg → Prop)
    (padOps : List Op) (segs : List Bytes) (bP bI : ℕ) (hP : ∀ t, (posC t).Bounded bP)
    (hI : ∀ r b p, (decInC r b p).Bounded bI) :
    (sInRepT domain key hdr inOps inLen stmtD0 st0 posC decInC stg ok padOps segs).Bounded
      (1 + (hdr.length + (bP + ((bI + 0) + ((2 + inLen) + 0))))) :=
  inPreD_bounded domain key hdr inOps inLen stmtD0 st0 posC _ segs _ _ bP (bI + 0) 0 hP
    (fun r b p => OC.Bounded.bind (hI r b p) fun _ => trivial) (fun _ _ _ => trivial)

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS decOS_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)

/-- S's IN-C twin's query budget (statement-free). -/
def qRIS {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R) : ℕ :=
  1 + (8 + (2 + ((14080 + 0) + ((2 + (jIncPart (pDS cfg)).len) + 0))))

/-- **S's IN-C twin asks at most `qRIS cfg` queries**, at every statement and segment list. -/
theorem sInRepTS_bounded {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
    (s : ClsStmt Hdr) (segs : List (List UInt8)) : (sInRepTS Lq cfg s segs).Bounded (qRIS cfg) := by
  have h := sInRepT_bounded cfg.domain cfg.key (clsHdrOf cfg.hw s) (ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ.inOpsJ
    (viDS cfg) (pDS cfg) ZK60.ProtocolClassify.rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC
    (decOS Lq cfg s) (stgInS cfg s) (okS Lq cfg) (padS cfg) segs 2 14080 (fun t => posOC_bounded t)
    (fun r b p => decOS_bounded Lq cfg s r b p)
  rwa [jHdr_length] at h

end InBnd

/-! ## 5. IN-C's probability step at S, at the prover's own statement -/

section InS

open ZK60.J ZK60.J.Run
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS JHdrPinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinASJ (sES sRS sIS aF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (sInRepS sInRepTS sInRepTS_hoff)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwIT (sInRepTS_agree_trace)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoRdI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq)
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **IN-C'S PROBABILITY STEP AT S, AT THE PROVER'S OWN STATEMENT**: for every kind at IN-C's profile at S on the
code's chain and every prover `P` of at most `qa` queries, S's run accepting at the families read at `P`'s statement
and the kind's event at `P` followed by S's IN-C stage prover at `P`'s statement have probability at most
`bndB K qa (qRIS cfg) 2` (one term). -/
theorem bndInS (hp : JHdrPinS cfg.hw) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq)
    (K : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI 10 0 (pDS cfg)) (jsoRdI Lq 10 0 (pDS cfg) id)))
    (hC : K.RC.C = chainEncB cfg.key cfg.domain hs Lq hL)
    {B : (QB Lq → Dig) → BlockSteps (SigJ PB (viDS cfg) (pDS cfg))}
    {BT : (QB Lq → Dig) → ZK60.B6b.BlockTowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).SrcClaims
      (SigJ PB (viDS cfg) (pDS cfg)).TowerProof}
    {JT : (QB Lq → Dig) → ZK60.B6b.TowerIface (SigJ PB (viDS cfg) (pDS cfg)).TS (SigJ PB (viDS cfg) (pDS cfg)).CS
      (SigJ PB (viDS cfg) (pDS cfg)).Dig (SigJ PB (viDS cfg) (pDS cfg)).WideClaims
      (SigJ PB (viDS cfg) (pDS cfg)).JointProof} {l : ℕ}
    (P : OC (QB Lq) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hP : P.Bounded qa) :
    prH (fun G => RunAcc (aF (sES (Vi := viDS cfg) (prt := pDS cfg) cfg) P) (aF (sRS cfg (icsDS hL20 cfg)) P) B
        (aF (sIS (Vi := viDS cfg) (prt := pDS cfg) cfg) P) BT JT l (fun G => (P.run G).2) G
      ∧ K.toFirstKind.Ev (P.bind (atStmt (sInRepS Lq cfg))) G) ≤ bndB K.toFirstKind qa (qRIS cfg) 2 := by
  refine prob_le_twinStmt K.toFirstKind P (sInRepS Lq cfg) (sInRepTS Lq cfg) _ (fun G hG => ?_) qa hP (qRIS cfg)
    (sInRepTS_bounded Lq cfg) 2 (fun s A' H => sInRepTS_hoff Lq cfg s hL20 hp hs hL K hC A' H)
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hG
  exact (sInRepTS_agree_trace Lq hL20 cfg (P.run G).1 cfg.baseEntry G T).symm

end InS

/-! ## Non-vacuity -/

section Fix

open ZK60.Lib.FSChain

/-- The fixture prover: `zeroProver` with a statement attached. -/
def fxP : OC (Option (Fin 8 × Bool)) (Fin 8) (Unit × List Bool) := zeroProver.bind fun o => .ret ((), o)

/-- **The statement-read hashing replay has no off-chain position at any oracle** (from `RepChI.fx_rv_rc`). -/
theorem fx_stmt_rc (H : Option (Fin 8 × Bool) → Fin 8) (t : ℕ) :
    ¬ OffAt smallChain (oneSteps Bool) smallHeads fxP (atStmt fun (_ : Unit) => fxRV) H t := fun h =>
  fx_rv_rc H t ((offAt_congr smallChain (oneSteps Bool) smallHeads fxP (atStmt fun (_ : Unit) => fxRV) zeroProver fxRV
    H rfl rfl t).mp h)

/-- The component's non-vacuity: at the `smallChain` fixture the statement-read replay meets the `hoff` premise at
`nX = 0` (no off-chain position at any oracle); failure control: a replay asking an off-chain link is not the chain. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Option (Fin 8 × Bool) → Fin 8
  premises H := H = zeroOracle
  honestAccepts H := (∀ t, ¬ OffAt smallChain (oneSteps Bool) smallHeads fxP (atStmt fun (_ : Unit) => fxRV) H t)
    ∧ ¬ ReplayChain smallChain (oneSteps Bool) smallHeads zeroProver fxRBad

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨zeroOracle, rfl, fx_stmt_rc zeroOracle, fx_rc_fail⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.BndTwS
