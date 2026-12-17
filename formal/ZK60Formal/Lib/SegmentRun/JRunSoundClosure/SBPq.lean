/-
Profile J v2 (D109), lane J7b, the coordinator's PreOCS-twin ruling: **`PreOCS2`, the twin of `SBX.PreOCS` whose
continuation also returns the joint frame's later tail**, so the recording census replay `SBRb2.RbC2` can run the
joint later verification at S's replay.

* generic: **`inPreD_map`** (a pure map after `SBX.inPreD` moves into its default and its continuation), `drop3`, **`prjK kc2`** (the
  continuation without the tail);
* **`PreOCS2 Lq cfg kc2`** (`SBX.PreOCS`'s prefix, the continuation `kc2`, the result with the tail) and
  **`preOf_PreOCS2`**: `SBRb2.preOf (PreOCS2 Lq cfg kc2) = SBX.PreOCS Lq cfg (prjK kc2)` (an equation of computations);
* at S: `tlZ`, `tailOf`, `kcProj2` (`KcS.kcProj` plus the decoded tail), **`kcS2 Lq cfg Xs Rp Bp`**, `prjK_kcS2`
  (`prjK (kcS2 ..) = KcS.kcS ..`), and the three twin lemmas of the ruling at S's replay
  `PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp)`: **`preOf_PreOCS2S`** (the projection IS S's replay, so every replay fact
  proved there (`hPre`, `hqPre`, `hPreM`, `hPre_no_trace`, `hPreK`, `hPreT`, the W2 read) is a fact of `preOf P2S`
  by rewriting, not re-proved), **`PreOCS2S_log`** (the twin's log is S's replay's at every oracle and statement),
  **`PreOCS2S_run`** (its run's projection is S's replay's run), **`PreOCS2S_bounded`** (it is bounded at the
  replay's `qPre`);
* **`kcS2_hPreM`**: on every trace whose joint attachment decodes to `(fr, tail)` the twin returns
  `(T.tr2, T.root, T.wc, fr, tail)` (`KcS.kcS_hPreM`'s twin, the same component inputs `hX`, `hR`, `hB` and public
  `hs`, `hL`).

No premise carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tail reader keeps no tail of a refused continuation
(`tailOf none = tlZ`) and a pure map after a one-query computation keeps its budget `1`; failure control: that
computation is not bounded by `0`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KcS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRb2
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLTokTree
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBPq

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b
open ZK60.B6b.TowerExec (LaterP LaterTail decodeJoint SiteJ)
open ZK60.Lib.SegmentRun.JPrivacy.QLTokTree (oc_bind_assoc)
open ZK60.Lib.SegmentRun.JPrivacy.QLVAcc (StepsOC RunsAt PureR PureB pureR pureB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (PreOCS inPreD inPreD_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (PreOut2 dropT preOf preOf_log preOf_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (bounded_of_bind_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KcS (kcProj kcS kcTailOC kcTailOC_run frZ kcProj_some)

/-! ## 1. Generic -/

section Gen

variable {L : ℕ} {Bytes InSeg : Type}

/-- **A pure map after `inPreD`** moves into its default and its continuation. -/
theorem inPreD_map {β γ : Type} (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (segs : List Bytes) (dflt : β)
    (cont : Tr → InSeg × Dig × Dig → Tr × List Op → OC (QB L) Dig β) (f : β → γ) :
    (inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs dflt cont).bind (fun r => .ret (f r))
      = inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs (f dflt)
          (fun t0 d x => (cont t0 d x).bind fun r => .ret (f r)) := by
  unfold inPreD
  rw [oc_bind_assoc]
  congr 1
  funext tn
  rw [oc_bind_assoc]
  congr 1
  funext t0
  rcases segs[0]? with _ | raw0
  · rfl
  · dsimp only
    rw [oc_bind_assoc]
    congr 1
    funext p0
    rw [oc_bind_assoc]
    congr 1
    funext od
    rcases od with _ | d
    · rfl
    · dsimp only
      rw [oc_bind_assoc]

/-- Forget the tail of a continuation's result. -/
def drop3 (z : Tr × List SiteJ × LaterP × LaterTail) : Tr × List SiteJ × LaterP := (z.1, z.2.1, z.2.2.1)

end Gen

section Twin

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS icsDS decOS iRL_pos iRL_state iRL_decodeIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (iEH entryAt)
open ZK60.Lib.SegmentRun.JHonest

variable {Hdr PB Θ : Type} (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R)

/-- The continuation type of the twin (`SBX.PreOCS`'s, with the later tail in the result). -/
abbrev Kc2 := ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
  OC (QB Lq) Dig (Tr × List SiteJ × LaterP × LaterTail)

/-- **THE TWIN OF `SBX.PreOCS`**: the same prefix, the continuation `kc2` (which also returns the joint frame's later
tail), the result `(tr, root, wc, fr, tail)` with the decoded root. -/
noncomputable def PreOCS2 (kc2 : Kc2 Lq cfg) (b : ClsStmt Hdr × JFrames) : OC (QB Lq) Dig (Option PreOut2) :=
  inPreD cfg.domain cfg.key (clsHdrOf cfg.hw b.1) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt b.1).stmtDigest Tr.state posOC (decOS Lq cfg b.1) b.2 none
    (fun t0 d x => (kc2 b t0 d x).bind fun z => .ret (some (z.1, d.2.1, z.2.1, z.2.2.1, z.2.2.2)))

/-- The twin's continuation without the tail. -/
def prjK (kc2 : Kc2 Lq cfg) : ClsStmt Hdr × JFrames → Tr → JInSeg (viDS cfg) (pDS cfg) × Dig × Dig → Tr × List Op →
    OC (QB Lq) Dig (Tr × List SiteJ × LaterP) :=
  fun b t0 d x => (kc2 b t0 d x).bind fun z => .ret (drop3 z)

/-- **The twin's projection is `SBX.PreOCS` at the continuation without the tail** (an equation of computations). -/
theorem preOf_PreOCS2 (kc2 : Kc2 Lq cfg) : preOf (PreOCS2 Lq cfg kc2) = PreOCS Lq cfg (prjK Lq cfg kc2) := by
  funext b
  unfold preOf PreOCS2 PreOCS prjK
  rw [inPreD_map]
  congr 1
  funext t0 d x
  rw [oc_bind_assoc, oc_bind_assoc]
  rfl

/-! ### At S -/

/-- The later tail returned when the attachment does not decode. -/
def tlZ : LaterTail := ⟨frZ, frZ, ⟨zeroDig, Fp2.zero, [], [], []⟩⟩

/-- The decoded attachment's later tail (`tlZ` when it does not decode or the tail refused). -/
def tailOf : Option (Tr × List SiteJ × List UInt8) → LaterTail
  | some v => ((decodeJoint OutWire.shield3bOutJointGeo v.2.2).map Prod.snd).getD tlZ
  | none => tlZ

/-- **The query-free projection with the tail**: `KcS.kcProj`'s value, then the decoded tail. -/
def kcProj2 (t0 : Tr) (o : Option (Tr × List SiteJ × List UInt8)) : Tr × List SiteJ × LaterP × LaterTail :=
  ((kcProj t0 o).1, (kcProj t0 o).2.1, (kcProj t0 o).2.2, tailOf o)

theorem kcProj2_some (t0 tr : Tr) (wc : List SiteJ) (pf : List UInt8) (fr : LaterP) (tail : LaterTail)
    (h : decodeJoint OutWire.shield3bOutJointGeo pf = some (fr, tail)) :
    kcProj2 t0 (some (tr, wc, pf)) = (tr, wc, fr, tail) := by
  simp only [kcProj2, kcProj_some t0 tr wc pf fr tail h, tailOf, h, Option.map_some, Option.getD_some]

/-- **THE TWIN'S CONTINUATION AT S**: `KcS.kcS`'s tail by queries, then `kcProj2`. -/
noncomputable def kcS2 (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
    (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
    (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg))) : Kc2 Lq cfg :=
  fun b t0 d _ => (kcTailOC (Rp b.1) (Bp b.1) (Xs b.1) b.2 t0 d).bind fun o => .ret (kcProj2 t0 o)

variable (Xs : ClsStmt Hdr → StepsOC (SigJ PB (viDS cfg) (pDS cfg)) (QB Lq) Dig)
  (Rp : ClsStmt Hdr → PureR (SigJ PB (viDS cfg) (pDS cfg)))
  (Bp : ClsStmt Hdr → PureB (SigJ PB (viDS cfg) (pDS cfg)))

/-- The twin's continuation without the tail is `KcS.kcS`. -/
theorem prjK_kcS2 : prjK Lq cfg (kcS2 Lq cfg Xs Rp Bp) = kcS Lq cfg Xs Rp Bp := by
  funext b t0 d x
  unfold prjK kcS2 kcS
  rw [oc_bind_assoc]
  rfl

/-- **TWIN LEMMA 1 (projection)**: the twin's projection IS S's replay `PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp)`. -/
theorem preOf_PreOCS2S : preOf (PreOCS2 Lq cfg (kcS2 Lq cfg Xs Rp Bp)) = PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) := by
  rw [preOf_PreOCS2, prjK_kcS2]

/-- **TWIN LEMMA 2 (log)**: the twin's log is S's replay's, at every oracle and argument. -/
theorem PreOCS2S_log (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((PreOCS2 Lq cfg (kcS2 Lq cfg Xs Rp Bp) b).runLog G).2 = ((PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) b).runLog G).2 := by
  rw [← preOf_PreOCS2S, preOf_log]

/-- **TWIN LEMMA 2' (run)**: the twin's run, projected, is S's replay's run. -/
theorem PreOCS2S_run (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((PreOCS2 Lq cfg (kcS2 Lq cfg Xs Rp Bp) b).run G).map dropT = (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) b).run G := by
  rw [← preOf_PreOCS2S, preOf_run]

/-- **TWIN LEMMA 3 (budget)**: the twin is bounded at S's replay's budget. -/
theorem PreOCS2S_bounded (qPre : ℕ) (b : ClsStmt Hdr × JFrames)
    (h : (PreOCS Lq cfg (kcS Lq cfg Xs Rp Bp) b).Bounded qPre) :
    (PreOCS2 Lq cfg (kcS2 Lq cfg Xs Rp Bp) b).Bounded qPre := by
  rw [← preOf_PreOCS2S] at h
  exact bounded_of_bind_ret _ _ _ h

/-- **The twin's run on a trace** (`KcS.kcS_hPreM`'s twin): on every trace of S's run at statement `s` over `frames`
whose joint attachment decodes to `(fr, tail)`, the twin returns `(T.tr2, T.root, T.wc, fr, tail)`. -/
theorem kcS2_hPreM (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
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
    (PreOCS2 Lq cfg (kcS2 Lq cfg Xs Rp Bp) (s, frames)).run G = some (T.tr2, T.root, T.wc, fr, tail) := by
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
  dsimp only [PreOCS2]
  rw [(hsplit _ none _).2]
  simp only [kcS2, OC.run_bind, ht0]
  rw [← hR, ← hB, kcTailOC_run (Xs s) G hX T]
  simp only [OC.run, kcProj2_some T.tr0 T.tr2 T.wc T.proof fr tail hJ]

end Twin

/-! ## Non-vacuity -/

/-- A one-query computation. -/
def oneQ : OC Unit Unit Unit := .ask () fun _ => .ret ()

/-- The component's non-vacuity: a refused continuation has the default tail, and a pure map after a one-query
computation keeps its budget `1`; failure control: that computation is not bounded by `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 1
  honestAccepts n := tailOf none = tlZ ∧ (oneQ.bind fun a => OC.ret a).Bounded n ∧ oneQ.Bounded n
    ∧ ¬ oneQ.Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), rfl, rfl, fun _ => trivial, fun _ => trivial, fun h => h⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBPq
