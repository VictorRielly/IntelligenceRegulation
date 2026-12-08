/-
Profile J v2 (D109), the J7 bundle at S: **the instance fact `hdec` at S's block instances** (every block output the
recording pass hands block `k` that block `k`'s verifier accepts has a canonical core of block `k`'s shape).

`SBMp.cbM_coverG` and `SBRk`'s covers take, at a block instance `bi`, the premise
`hdec : ∀ G₀ G', JBlockAccG LC key domain (jcJpH bi.jp fH G₀) k bi.hdrLen G' (bi.A.run G') →
  CoreCanon (bi.A.run G').2 ∧ CoreShape bi.jp.P.geom (bi.A.run G').2`.
At S block `k`'s prover is the recording pass `SBHBr.vOCS` followed by `fOutT o0 k` (`SBLs.b4SSw_run`). The pass
records, per block, either the default `o0` or the core its frame decoder (`SBAuS.decFrameOCA lrV2OC` at the prover's
own statement) returned; a decoded core is canonical and of block `k`'s shape at `jpS` (the decoder refines
`jDecFrame`, `SBPar.decodeFrameR_ref`, `ReplayDec.jcDecFrame_canon_shape`; `jpS` is statement-free). The default is
excluded by the acceptance itself when `o0`'s header is empty (block `k`'s header length `hdrLenS k` is positive).

* `RecQ` (every recorded output is `o0` or its core satisfies `Q`), `recQ_nil`, `recQ_snoc`, `recQ_rep`, `recQ_getD`;
* **`spLoopF_q`**, **`vSingOCF_q`**, **`vOCJsTG_q`**: the pass's record satisfies `RecQ Q` at every oracle when every
  decoded frame's core satisfies `Q` (generic in the authenticator and the decoders);
* **`decS_cs`**: S's frame decoder returns canonical cores of `jpS`'s shape, at every statement;
* **`hdecS`**, **`hdecS_bi`**: `hdec` at S's block prover (any later chain, any parameters `J` in the acceptance), and in
  `cbM_coverG`'s form at any block instance whose prover, header length and parameters are S's block `k`'s.

Named premise (none carries a conclusion): `h0 : o0.1.1 = []` (a choice of the bundle's default output, as in
`RunHdJ`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `RecQ` at a predicate true of no core holds of a record of defaults
(`recQ_rep`), and (failure control) fails on a one-entry record whose entry is not the default.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunOpsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ReplayDec
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBLs
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (FirstBlock BlockSrc FirstRungP BlockCfg Role)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre outOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (spStepF spLoopF outOCF vSingOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (vSingOCT vOCJsTG vSingOCT_proj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (inPre_pred)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JBlockAccG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA decFrameOCA_run)

/-! ## 1. The record predicate -/

section Rec

/-- **Every recorded `JOut` is `o0`, or its core satisfies `Q` at its block index.** -/
def RecQ (Q : ℕ → Core → Prop) (o0 : JOut) (js : List JOut) : Prop :=
  ∀ i jo, js[i]? = some jo → jo = o0 ∨ Q i jo.2

variable {Q : ℕ → Core → Prop} {o0 : JOut}

theorem recQ_nil : RecQ Q o0 [] := by
  intro i jo h
  simp at h

theorem recQ_snoc {js : List JOut} (jo' : JOut) (h : RecQ Q o0 js) (hn : jo' = o0 ∨ Q js.length jo'.2) :
    RecQ Q o0 (js ++ [jo']) := by
  intro i jo hi
  rcases Nat.lt_or_ge i js.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi
    exact h i jo hi
  · rw [List.getElem?_append_right hl] at hi
    rcases hk : i - js.length with _ | m
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      have e : i = js.length := by omega
      subst e
      exact hn
    · rw [hk] at hi
      simp at hi

theorem recQ_rep (nb : ℕ) : RecQ Q o0 (List.replicate nb o0) := by
  intro i jo hi
  left
  exact List.eq_of_mem_replicate (List.mem_of_getElem? hi)

/-- Block `i`'s output (`o0` past the record) is `o0` or satisfies `Q`. -/
theorem recQ_getD {js : List JOut} (h : RecQ Q o0 js) (i : ℕ) : js.getD i o0 = o0 ∨ Q i (js.getD i o0).2 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : js[i]? with _ | jo
  · left
    rfl
  · exact h i jo hi

end Rec

/-! ## 2. Through the pass -/

section Loop

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **The twin loop records one output per block, each `o0` or a decoded core** satisfying `Q`. -/
theorem spLoopF_q (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (bdig0 : ℕ → Dig) (o0 : JOut)
    (segs : List Bytes) (Q : ℕ → Core → Prop)
    (hdc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → Q j d.1.1) (x : Tr × List Op) :
    ∀ n, ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1.length = n
      ∧ RecQ Q o0 ((spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G).2.1
  | 0 => ⟨rfl, recQ_nil⟩
  | n + 1 => by
    obtain ⟨h2, h3⟩ := spLoopF_q G decFC posC b blkOC bdig0 o0 segs Q hdc x n
    rw [spLoopF, OC.run_bind]
    generalize (spLoopF decFC posC b blkOC bdig0 o0 segs x n).run G = y at h2 h3
    unfold spStepF
    have hdflt : (y.2.1 ++ [o0]).length = n + 1 ∧ RecQ Q o0 (y.2.1 ++ [o0]) :=
      ⟨by rw [List.length_append, h2]; rfl, recQ_snoc o0 h3 (Or.inl rfl)⟩
    rcases segs[n + 1]? with _ | raw
    · exact hdflt
    · simp only [OC.run_bind]
      rcases hd : (decFC n raw b ((posC y.1.1).run G)).run G with _ | d
      · exact hdflt
      · dsimp only
        rw [OC.run_bind]
        generalize (blkOC n d.1 y.1.1).run G = z
        dsimp only [OC.run]
        refine ⟨by rw [List.length_append, h2]; rfl, recQ_snoc _ h3 (Or.inr ?_)⟩
        rw [h2]
        exact hdc n raw b _ d hd

/-- **The twin pass's record satisfies `RecQ Q`** whenever every decoded frame's core does. -/
theorem vSingOCF_q (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (Q : ℕ → Core → Prop)
    (hdc : ∀ j raw b' p d, (decFC j raw b' p).run G = some d → Q j d.1.1) :
    RecQ Q o0 ((vSingOCF domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOC o0 nb decOutC segs).run
      G).1.1 := by
  unfold vSingOCF
  refine inPre_pred (fun r : (List JOut × Option Oo) × List (List Op) × List Op => RecQ Q o0 r.1.1) G domain
    key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ (recQ_rep nb) ?_
  intro t0 x
  rw [OC.run_bind]
  have h3 := (spLoopF_q G decFC posC (st0 t0) blkOC bdig0 o0 segs Q hdc x nb).2
  generalize (spLoopF decFC posC (st0 t0) blkOC bdig0 o0 segs x nb).run G = y at h3
  unfold outOCF outOC
  rw [OC.run_bind]
  rcases segs[nb + 1]? with _ | raw
  · exact h3
  · simp only [OC.run_bind]
    exact h3

end Loop

section J

variable {L : ℕ} {PB FPj : Type}

/-- **J's recording pass (generic in the authenticator and the decoders) records `o0` or a decoded core** satisfying
`Q`, at every oracle. -/
theorem vOCJsTG_q (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (Q : ℕ → Core → Prop)
    (hdc : ∀ j raw b' p' d, (decF j raw b' p').run G = some d → Q j d.1.1) :
    RecQ Q o0 ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1.1.1 := by
  have e : ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).1
      = (vSingOCF domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest V.blockDigest Tr.state posOC decIn
          decF (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) o0 blocks decOut segs).run G := by
    rw [← vSingOCT_proj decF posOC (blkOCJT au J V.blockDigest nB d0 tags cfg F)
      (fun j fr t => prj (blkOCJT au J V.blockDigest nB d0 tags cfg F j fr t)) (fun _ _ _ => rfl) V.blockDigest o0
      segs domain key hdr (inOpsJ Vi p cx0) (jIncPart p).len V.stmtDigest Tr.state decIn blocks decOut, OC.run_bind]
    rfl
  rw [e]
  exact vSingOCF_q G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs Q hdc

end J

/-! ## 3. At S -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0 shieldShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS hdrLenS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS fOutT)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)

/-- **S's frame decoder returns canonical cores of block `j`'s shape** at `jpS` (any statement of the decoder, any of
the parameters: `jpS` is statement-free). -/
theorem decS_cs (s s' : ClsStmt Hdr) (G : QB Lq → Dig) (j : ℕ) (raw : List UInt8) (b p : Dig)
    (d : (Core × Option (List UInt8)) × Dig)
    (h : (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s') j raw b p).run G = some d) :
    CoreCanon d.1.1 ∧ CoreShape (jpS cfg s j).P.geom d.1.1 := by
  rw [decFrameOCA_run] at h
  exact ReplayDec.jcDecFrame_canon_shape (fun k => (jpS cfg s k).P) _ _ _ _ (SBPar.jpS_hgt cfg s)
    (SBPar.jpS_noLegacy cfg s) j raw b p d.1 d.2 (SBPar.decodeFrameR_ref lrV2 (liftH G) (cfg.pubAt s') j raw b p d h)

variable (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **S's recording pass records `o0` or a canonical core of the block's shape**, at every input and oracle. -/
theorem vOCS_rec (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    RecQ (fun j c => CoreCanon c ∧ CoreShape (jpS cfg sJ j).P.geom c) o0
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).1.1.1 :=
  vOCJsTG_q G _ cfg.domain cfg.key _ _ _ _ (cfg.pubAt b.1) _ _ _ _ _ d0 _ _ _ o0 b.2 _
    (fun j raw b' p' d h => decS_cs Lq cfg sJ b.1 G j raw b' p' d h)

/-- `hdrLenS` is positive. -/
theorem hdrLenS_pos (k : ℕ) : 0 < hdrLenS cfg sJ k := by
  unfold hdrLenS
  omega

/-- **`hdec` at S's block prover**: an output of block `k`'s prover (the pass at the prover's output, then `fOutT o0
k`) that block `k`'s verifier accepts, at ANY later chain and parameters, with the header length `hdrLenS k`, has a
canonical core of block `k`'s shape. -/
theorem hdecS (h0 : o0.1.1 = []) (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type} (J : JParams SrcC FP) (k : ℕ)
    (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig)
    (h : JBlockAccG LC cfg.key cfg.domain J k (hdrLenS cfg sJ k) G (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G))) :
    CoreCanon (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).2
      ∧ CoreShape (jpS cfg sJ k).P.geom (fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 b).run G)).2 := by
  rcases recQ_getD (vOCS_rec Lq cfg sJ decOut d0 o0 b G) k with e | e
  · exfalso
    have hl := h.1
    unfold fOutT at hl
    rw [e, h0] at hl
    exact absurd hl (Nat.ne_of_lt (hdrLenS_pos cfg sJ k))
  · exact e

/-- **`hdec` in `cbM_coverG`'s form** at any block instance whose prover is S's block `k`'s (at a prover `P`), whose
header length is `hdrLenS k` and whose parameters are `jpS`'s block `k`. -/
theorem hdecS_bi (h0 : o0.1.1 = []) (P : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) {K : Type} [Field K] [Algebra GF K]
    {SrcC : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
    (k : ℕ) (bi : BlkInst K Lq SrcC FirstRungP S Lay)
    (hA : ∀ G, bi.A.run G = fOutT o0 k ((vOCS Lq cfg sJ decOut d0 o0 (P.run G)).run G))
    (hhl : bi.hdrLen = hdrLenS cfg sJ k) (hgeo : bi.jp.P.geom = (jpS cfg sJ k).P.geom)
    (LC : (HIn → Dig) → LaterCh) {SrcC' FP' : Type} (Jf : (QB Lq → Dig) → JParams SrcC' FP') :
    ∀ G₀ G' : QB Lq → Dig, JBlockAccG LC cfg.key cfg.domain (Jf G₀) k bi.hdrLen G' (bi.A.run G') →
      CoreCanon (bi.A.run G').2 ∧ CoreShape bi.jp.P.geom (bi.A.run G').2 := by
  intro G₀ G' h
  rw [hA] at h ⊢
  rw [hhl] at h
  rw [hgeo]
  exact hdecS Lq cfg sJ decOut d0 o0 h0 LC (Jf G₀) k (P.run G') G' h

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture output: an empty header, no tower bytes, `Replay.ncCore`. -/
def fxO : JOut := (([], none), Replay.ncCore)

/-- The component's non-vacuity: at a predicate true of no core, a record of defaults satisfies `RecQ` (`recQ_rep`);
failure control: a one-entry record whose entry is not the default does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := n = 3
  honestAccepts n := RecQ (fun _ _ => False) fxO (List.replicate n fxO)
    ∧ ¬ RecQ (fun _ _ => False) fxO [(([Op.squeeze], none), Replay.ncCore)]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨(3 : ℕ), rfl, recQ_rep 3, ?_⟩
  intro h
  rcases h 0 _ rfl with e | e
  · simp [fxO] at e
  · exact e

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBDc
