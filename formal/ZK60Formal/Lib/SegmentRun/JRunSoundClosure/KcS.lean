/-
Profile J v2 (D109), the reduction lane: **the census replay's continuation `kc` at S** (`SBX.PreOCS kc`), the input
the census data `co` (`CenOpAS.J7CenOpS`) reads its replay facts from.

The continuation re-runs, by queries, the part of J's run verifier after the decoded IN-C segment: the root bind, IN-C,
the 26 block stages, the OUT-C decode and OUT-C, then the census push, finish and evaluation (pure). It returns the
transcript after OUT-C, the wide claims and the joint attachment's first later rung. It cannot be a query-free
projection of `SBHBr.vOCS`'s value: the census records carry challenge-derived points (`TermClaim.point`) that `vOCS`'s
value does not hold, and `vOCS` stops at the OUT-C decode (no OUT-C transcript).

* generic (any `Sig`, any query/answer types): **`kcTailOC R B X segs tr0 d`** (the verifier's tail by queries from the
  decoded IN-C segment `d`, the components `X : QLVAcc.StepsOC`, the oracle-free parts `R`, `B`) and
  **`kcTailOC_run`**: when the components run as the steps (`QLVAcc.RunsAt`), on every `RunTrace` `T` its run is
  `some (T.tr2, T.wc, T.proof)`;
* at S: `kcProj` (the query-free projection to `(transcript, wide claims, first later rung)`, `frZ` on refusal),
  **`kcS Lq cfg Xs Rp Bp`** (the continuation, of `SBX.PreOCS`'s `kc` type; `Xs s` the hashing steps by queries at
  statement `s`, `Rp s` / `Bp s` the oracle-free steps), and **`kcS_hPreM`**: `CenOpAS.J7CenOpS.hPreM`'s statement at
  `PreOC := SBX.PreOCS Lq cfg (kcS ..)`, S's families (`cfg.pubAt`, `icsDS hL20 cfg`), from the instance facts
  `hX` (`RunsAt` of `Xs s` at S's records at every oracle), `hR`, `hB` (the oracle-free parts are `Rp s`, `Bp s`) and
  the public facts `hs`, `hL`; `RpS`, `BpS` (S's oracle-free steps) with `hR_S`, `hB_S` (`rfl` at every oracle),
  and **`kcS_hPreMS`** (`hPreM` at `Rp := RpS`, `Bp := BpS`; one instance input left, `hX`).

No premise carries a conclusion: `hX`, `hR`, `hB` are component facts (each query computation computes its step); the
census and bound statements are not among them. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `kcProj` keeps a decodable attachment's transcript and claims
(`kcProj_some`) and the failure control: on a refused tail it returns the given transcript and no claims.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutAgTS
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLVAcc
import ZK60Formal.Lib.SegmentRun.JHonest.RunReplay
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.KcS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b
open ZK60.B6b.TowerExec (LaterP LaterTail FoldP decodeJoint SiteJ)
open ZK60.Lib.SegmentRun.JPrivacy.QLBase (obind obind_run)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt PureR PureB pureR pureB ofoldM ofoldM_run blockStepOC
  blockStepOC_run)
open private blockStep_ofFields from ZK60Formal.Lib.SegmentRun.JHonest.RunReplay

/-! ## 1. The verifier's tail by queries, generic -/

section Gen

variable {S : Sig} {I O : Type}

/-- A chain of accepted steps over `List.range n` folds to the last state. -/
theorem foldRange_chain {A : Type} (step : A → ℕ → Option A) (state : ℕ → A) :
    ∀ n, (∀ k, k < n → step (state k) k = some (state (k + 1))) →
      (List.range n).foldlM step (state 0) = some (state n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := foldRange_chain step state n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    rw [List.range_succ, List.foldlM_append, ih]
    simpa using h n (Nat.lt_succ_self n)

variable (R : PureR S) (B : PureB S) (X : StepsOC S I O)

/-- **The run verifier's tail by queries from the decoded IN-C segment** `d = (inSeg, root, end0)` at the transcript
`tr0` after the entry: the root bind, IN-C, its census push, the block loop, the OUT-C decode, OUT-C, its push, the
census finish and evaluation; the value is `(transcript after OUT-C, wide claims, joint attachment)`. -/
def kcTailOC (segs : List S.Bytes) (tr0 : S.TS) (d : S.InSeg × S.Dig × S.Dig) :
    OC I O (Option (S.TS × S.WideClaims × S.JointProof)) :=
  (X.bindRoot (R.state tr0) d.2.1 tr0).bind fun tb =>
  obind (X.inC d.1 tb) fun y =>
  obind (.ret (pushAll [] .inC y.2.1)) fun c =>
  obind (ofoldM (blockStepOC R B X segs (R.state tr0)) (y.1, c) (List.range blocks)) fun z =>
  obind (.ret segs[outIndex]?) fun rawO =>
  (X.pos z.1).bind fun p =>
  obind (X.decodeOut rawO (R.state tr0) p) fun w =>
  obind (X.outC w.1 z.1) fun u =>
  obind (.ret (pushAll z.2 .outC u.2.1)) fun c' =>
  obind (.ret (censusFinish c')) fun cf =>
  obind (.ret (R.evalClaims cf)) fun wc =>
  .ret (some (u.1, wc, w.2.1))

theorem pureR_state (Rr : RunSteps S) : (pureR Rr).state = Rr.state := rfl

theorem pureR_evalClaims (Rr : RunSteps S) : (pureR Rr).evalClaims = Rr.evalClaims := rfl

variable {E : Entry S} {Rr : RunSteps S} {Bb : BlockSteps S} {St : StageSteps S}
  {BT : BlockTowerIface S.TS S.CS S.Dig S.SrcClaims S.TowerProof}
  {JT : TowerIface S.TS S.CS S.Dig S.WideClaims S.JointProof} {l : ℕ} {segs : List S.Bytes}

/-- **The tail by queries runs as the trace**: when the components run as the steps at `G`, on every trace `T` of
the run the tail from `T`'s decoded IN-C segment returns `T`'s transcript after OUT-C, wide claims and attachment. -/
theorem kcTailOC_run (G : I → O) (hX : RunsAt G Rr Bb St BT JT X) (T : RunTrace E Rr Bb St BT JT l segs) :
    (kcTailOC (pureR Rr) (pureB Bb) X segs T.tr0 (T.inSeg, T.root, T.end0)).run G = some (T.tr2, T.wc, T.proof) := by
  have hb : (List.range blocks).foldlM (blockStep Rr Bb BT segs (Rr.state T.tr0)) (T.tr1, T.c0) =
      some (T.st blocks) := by
    rw [← T.hst0]
    apply foldRange_chain
    intro k hk
    simpa only [Prod.mk.eta] using blockStep_ofFields (T.blk k hk)
  have hin := T.hinC
  rw [T.hpending] at hin
  have hout := T.houtC
  rw [T.hic] at hout
  unfold kcTailOC
  simp only [obind_run, OC.run_bind, OC.run, hX.bindRoot, hX.inC, ofoldM_run, blockStepOC_run X G hX, hX.pos,
    hX.decodeOut, hX.outC, pureR_state, pureR_evalClaims]
  simp only [hin, Option.bind_some, T.hpushIn, hb, T.hrawO, T.hdecOut, hout, T.hpushOut, T.hfin, T.heval]

end Gen

/-! ## 2. The continuation at S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ gIn)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (adaptR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS inPreD inPreD_split)

section Const

variable {L : ℕ} {PB' : Type} {Vi : IncV} {p : RtPart}

/-- The rule-`lrV2` run record's oracle-free part does not depend on the oracle. -/
theorem pureR_iRL_const (V : PublicInstance PB') (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (G G' : QB L → Dig) : pureR (iRL lrV2 V Ic G) = pureR (iRL lrV2 V Ic G') := by
  dsimp only [pureR, iRL, adaptR, runStepsR]

/-- The block record's oracle-free part does not depend on the oracle. -/
theorem pureB_iB_const (V : PublicInstance PB') (G G' : QB L → Dig) :
    pureB (iB (Vi := Vi) (p := p) V G) = pureB (iB (Vi := Vi) (p := p) V G') := by
  dsimp only [pureB, iB, jBlockSteps]

end Const

/-- The first later rung returned on a refused tail or an undecodable attachment. -/
def frZ : LaterP := ⟨zeroDig, ⟨Fp2.zero, []⟩, []⟩

/-- **The query-free projection**: the transcript after OUT-C, the wide claims and the attachment's first later rung
(`frZ` when it does not decode); on a refused tail, the given transcript, no claims, `frZ`. -/
def kcProj (t0 : Tr) : Option (Tr × List SiteJ × List UInt8) → Tr × List SiteJ × LaterP
  | some v => (v.1, v.2.1, ((decodeJoint OutWire.shield3bOutJointGeo v.2.2).map Prod.fst).getD frZ)
  | none => (t0, [], frZ)

theorem kcProj_some (t0 tr : Tr) (wc : List SiteJ) (pf : List UInt8) (fr : LaterP) (tail : LaterTail)
    (h : decodeJoint OutWire.shield3bOutJointGeo pf = some (fr, tail)) :
    kcProj t0 (some (tr, wc, pf)) = (tr, wc, fr) := by
  simp only [kcProj, h, Option.map_some, Option.getD_some]

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **THE CENSUS REPLAY'S CONTINUATION AT S** (`SBX.PreOCS`'s `kc`): the verifier's tail by queries at the
statement's hashing steps `Xs s` and oracle-free steps `Rp s`, `Bp s`, over the frames, from the transcript after the
header and the decoded IN-C segment, then `kcProj`. The IN-C operations' transcript `x` is not read. -/
noncomputable def kcS (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) :
    ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
      OC (QB Lq) Dig (Tr × List SiteJ × LaterP) :=
  fun b t0 d _ => (kcTailOC (Rp b.1) (Bp b.1) (Xs b.1) b.2 t0 d).bind fun o => .ret (kcProj t0 o)

/-- **`hPreM` AT S** (`CenOpAS.J7CenOpS.hPreM` at `PreOC := SBX.PreOCS Lq cfg (kcS ..)` and S's families): on every
trace of S's run at statement `s` over `frames` whose joint attachment decodes to `(fr, tail)`, the replay returns
`(T.tr2, T.root, T.wc, fr)`. Inputs: the components' facts `hX`, `hR`, `hB` at `s` and `G`; public `hs`, `hL`. -/
theorem kcS_hPreM (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (s : ClsStmt Hdr) (G : QB Lq → Dig) (frames : JFrames)
    (hX : RunsAt G (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
      (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) (Xs s))
    (hR : pureR (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) = Rp s)
    (hB : pureB (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) = Bp s)
    (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
      (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
      (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks frames)
    (fr : LaterP) (tail : LaterTail) (hJ : decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail)) :
    (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) (s, frames)).run G = some (T.tr2, T.root, T.wc, fr) := by
  have ht0 : runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s) = T.tr0 :=
    (jHdr_start cfg.domain cfg.key cfg.hw s (liftH G) T.tr0 T.htr0).symm
  have hdec : (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).decodeIn T.raw0
      ((iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).state T.tr0)
      ((iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G).pos T.tr0) = some (T.inSeg, T.root, T.end0) := T.hdecIn
  rw [iRL_decodeIn (lrV2OC (L := Lq)), iRL_state, iRL_pos] at hdec
  have hd : (decOS Lq cfg s T.raw0 (Tr.state (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (clsHdrOf cfg.hw s))) ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key)
      (clsHdrOf cfg.hw s))).run G)).run G = some (T.inSeg, T.root, T.end0) := by
    rw [ht0]; exact hdec
  obtain ⟨C, x, -, hsplit⟩ := inPreD_split cfg.key cfg.domain hs hL (by omega) (clsHdrOf cfg.hw s)
    (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len (cfg.pubAt s).stmtDigest Tr.state posOC
    (decOS Lq cfg s) frames G T.raw0 T.hraw0 (T.inSeg, T.root, T.end0) hd
  dsimp only [PreOCS]
  rw [(hsplit _ none _).2]
  simp only [kcS, OC.run_bind, ht0]
  rw [← hR, ← hB, kcTailOC_run (Xs s) G hX T]
  simp only [OC.run, kcProj_some T.tr0 T.tr2 T.wc T.proof fr tail hJ]

/-- **S's oracle-free run steps** at statement `s` (`pureR` of S's run record; it reads no oracle). -/
noncomputable def RpS (s : ClsStmt Hdr) : PureR (SigJ PB (viDS cfg) (pDS cfg)) :=
  pureR (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) (fun _ : QB Lq => zeroDig))

/-- **S's oracle-free block steps** at statement `s` (`pureB` of S's block record; it reads no oracle). -/
noncomputable def BpS (s : ClsStmt Hdr) : PureB (SigJ PB (viDS cfg) (pDS cfg)) :=
  pureB (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) (fun _ : QB Lq => zeroDig))

/-- `hR` at S, at every oracle. -/
theorem hR_S (s : ClsStmt Hdr) (G : QB Lq → Dig) :
    pureR (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) = RpS Lq hL20 cfg s :=
  pureR_iRL_const (cfg.pubAt s) (icsDS hL20 cfg s) G _

/-- `hB` at S, at every oracle. -/
theorem hB_S (s : ClsStmt Hdr) (G : QB Lq → Dig) :
    pureB (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G) = BpS Lq cfg s :=
  pureB_iB_const (cfg.pubAt s) G _

/-- **`hPreM` AT S with the oracle-free steps fixed** (`Rp := RpS`, `Bp := BpS`): the one remaining instance input is
`hX`, the hashing steps by queries `Xs s` running as S's records at the oracle. -/
theorem kcS_hPreMS (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (s : ClsStmt Hdr) (G : QB Lq → Dig) (frames : JFrames)
    (hX : RunsAt G (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
      (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) (Xs s))
    (T : RunTrace (iEH (Vi := viDS cfg) (p := pDS cfg) (entryAt cfg.baseEntry cfg.domain cfg.key cfg.hw s) G)
      (iRL lrV2 (cfg.pubAt s) (icsDS hL20 cfg s) G) (iB (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iI (Vi := viDS cfg) (p := pDS cfg) (cfg.pubAt s) G)
      (iBTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G)
      (iJTL (Vi := viDS cfg) (p := pDS cfg) lrV2 (cfg.pubAt s) G) blocks frames)
    (fr : LaterP) (tail : LaterTail) (hJ : decodeJoint OutWire.shield3bOutJointGeo T.proof = some (fr, tail)) :
    (PreOCS Lq cfg (kcS Lq cfg Xs (RpS Lq hL20 cfg) (BpS Lq cfg)) (s, frames)).run G
      = some (T.tr2, T.root, T.wc, fr) :=
  kcS_hPreM Lq hL20 cfg Xs (RpS Lq hL20 cfg) (BpS Lq cfg) hs hL s G frames hX (hR_S Lq hL20 cfg s G)
    (hB_S Lq cfg s G) T fr tail hJ

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's step: accepts only at the expected state. -/
def fxStep (st k : ℕ) : Option ℕ := if st = k then some (k + 1) else none

/-- The chain lemma's fixture: from state `0` the chain of `n` steps folds to `n`; failure control: from state `1` the
fold refuses; and the projection of a refused tail is the given transcript with no claims. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 3
  honestAccepts n := (List.range n).foldlM fxStep 0 = some n ∧ (List.range n).foldlM fxStep 1 = none ∧
    ∀ t : Tr, kcProj t none = (t, [], frZ)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(3 : ℕ), rfl, foldRange_chain fxStep id 3 (fun k _ => by simp [fxStep]), by decide, fun _ => rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.KcS
