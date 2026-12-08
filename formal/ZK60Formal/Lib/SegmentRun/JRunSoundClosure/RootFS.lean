/-
Profile J v2 (D109), D105's own-query route (3), the reduction lane: **`hroot` at S, outside the widened prediction
event**, so the census's guarded `hPreW` holds for EVERY replay (in particular `SBX.PreOCS`).

* §1 (the OUT-C endpoint bytes): **`bnd_ok`** (the frame reader's bind), `rdBytes_rest`, `guard_rest`, `rdDig_rest`,
  `rdU64_rest`, **`rdJHeader_rest`** (the header reads exactly `runHeader` bytes), **`rdRestore_rest`** (a retained
  opening's remaining bytes do not depend on the expansion), `jOutRetainedRead_rest`, **`jDecOpens_rest`**;
  **`attB`** (the attached joint proof's bytes cut from the endpoint bytes, no oracle), **`attB_of_endpoint`**,
  **`attB_of_out`**: every attachment `decodeJointOut` returns, at ANY expansion (so at any oracle), is `attB` of the
  endpoint bytes;
* §2 (the root of the frames): **`rootB`**, **`rootFS V frames`** (the first later root decoded from frame `outIndex`
  with no oracle), **`rootFS_of_dec`**: on any accepted rule-`lrV2` OUT-C decode whose attachment decodes to
  `(fr, tail)`, `rootFS V frames = some fr.nextRoot`;
* §3 (the guarded `hPreW` at S): **`rtRootS Vs A`** `:= PredWR.rtOf A (fun o => rootFS (Vs o.1) o.2)` (the root read off
  the prover's part of a log: a function of the log prefix only), **`preWCS`**: at the prover's statement
  `s = (A.run G).1`, for every replay `PreOC`, every trace `T` of S's run whose attachment decodes to `(fr, tail)`,
  outside `PredWR qa (rtRootS Vs A)` of the census's combined log, the W2 table at `fr.nextRoot` read on the combined
  log is the one read on the prover's log: `CenFirstASG.hFirstJ_ASG`'s `hPreW`, with NO input beyond `A.Bounded qa`.

No premise carries a conclusion. No probability bound here: the event is `PredWR` (one unit per query,
`PredWR.predWR_units`); the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `attB` of a too-short frame refuses (failure control) and the frame
header reader's cut is exact on a 100-byte frame (honest).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PredWR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.EvJointA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenFirstAS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RootFS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (LaterP LaterTail SiteJ decodeJoint jointWireLen JointGeo)
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo jOutRetainedRead jOutStageGeom jOutWirePrefix
  decodeJOutEndpoint decodeJointOut DecodedOutAttachment)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (gIn)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (s2J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF advF_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PredWR (PredWR rtOf)
open ZK60.ProtocolClassify (RtPart ClsHdrW ClsStmt ex_bind_ok_iff)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire

/-! ## 1. The OUT-C endpoint bytes -/

section Bytes

theorem bnd_ok {α β : Type} (r : Rd α) (f : α → Rd β) (bs : List UInt8) (p : β × List UInt8) :
    Rd.bnd r f bs = .ok p ↔ ∃ a rest, r bs = .ok (a, rest) ∧ f a rest = .ok p := by
  unfold Rd.bnd
  cases hr : r bs with
  | error e =>
    constructor
    · intro h
      cases h
    · rintro ⟨a, rest, h1, -⟩
      cases h1
  | ok v =>
    obtain ⟨a, rest⟩ := v
    constructor
    · intro h
      exact ⟨a, rest, rfl, h⟩
    · rintro ⟨a', rest', h1, h2⟩
      cases h1
      exact h2

theorem rdBytes_rest (k : ℕ) (bs : List UInt8) (a rest : List UInt8) (h : rdBytes k bs = .ok (a, rest)) :
    rest = bs.drop k := by
  unfold rdBytes at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · cases h

theorem guard_rest (c : Prop) [Decidable c] (e : String) (bs : List UInt8) (u : Unit) (rest : List UInt8)
    (h : Rd.guard c e bs = .ok (u, rest)) : rest = bs := by
  unfold Rd.guard at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm

theorem rdDig_rest (bs : List UInt8) (d : Dig) (rest : List UInt8) (h : rdDig bs = .ok (d, rest)) :
    rest = bs.drop 32 := by
  unfold rdDig at h
  obtain ⟨b, r1, h1, h2⟩ := (bnd_ok _ _ _ _).mp h
  have e1 := rdBytes_rest 32 bs b r1 h1
  cases hd : digOf? b with
  | none =>
    rw [hd] at h2
    cases h2
  | some d' =>
    rw [hd] at h2
    simp only [Rd.ret, Except.ok.injEq, Prod.mk.injEq] at h2
    rw [← h2.2, e1]

theorem rdU64_rest (bs : List UInt8) (v : UInt64) (rest : List UInt8) (h : rdU64 bs = .ok (v, rest)) :
    rest = bs.drop 8 := by
  unfold rdU64 at h
  obtain ⟨b, r1, h1, h2⟩ := (bnd_ok _ _ _ _).mp h
  simp only [Rd.ret, Except.ok.injEq, Prod.mk.injEq] at h2
  rw [← h2.2, rdBytes_rest 8 bs b r1 h1]

/-- **The frame header reads exactly `runHeader` bytes.** -/
theorem rdJHeader_rest (total index : ℕ) (bindg start : Dig) (bs : List UInt8) (hr : Unit × List UInt8)
    (h : ZK60.J.Blk.rdJHeader total index bindg start bs = .ok hr) : hr.2 = bs.drop ZK60.J.Blk.runHeader := by
  unfold ZK60.J.Blk.rdJHeader at h
  obtain ⟨u0, r0, h0, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨mg, r1, h1, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨b, r2, h2, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨t, r3, h3, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨i, r4, h4, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨st, r5, h5, h⟩ := (bnd_ok _ _ _ _).mp h
  obtain ⟨u6, r6⟩ := hr
  have e6 := guard_rest _ _ r5 u6 r6 h
  have e5 := rdDig_rest r4 st r5 h5
  have e4 := rdU64_rest r3 i r4 h4
  have e3 := rdU64_rest r2 t r3 h3
  have e2 := rdDig_rest r1 b r2 h2
  have e1 := rdBytes_rest 8 r0 mg r1 h1
  have e0 := guard_rest _ _ bs u0 r0 h0
  show r6 = _
  rw [e6, e5, e4, e3, e2, e1, e0, List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop]
  rfl

/-- **A retained opening's remaining bytes do not depend on the expansion.** -/
theorem rdRestore_rest (clear : ℕ) (limit : Except String ℕ) (ex : List UInt8 → Except String (List UInt8))
    (bs : List UInt8) (p : List UInt8 × List UInt8) (h : ZK60.J.Blk.rdRestore clear limit ex bs = .ok p) :
    ∃ x, ZK60.J.Blk.rdRestore clear limit (fun _ => .ok []) bs = .ok (x, p.2) := by
  unfold ZK60.J.Blk.rdRestore at h ⊢
  cases limit with
  | error e => cases h
  | ok lim =>
    obtain ⟨c, r1, h1, h⟩ := (bnd_ok _ _ _ _).mp h
    obtain ⟨n, r2, h2, h⟩ := (bnd_ok _ _ _ _).mp h
    obtain ⟨u, r3, h3, h⟩ := (bnd_ok _ _ _ _).mp h
    obtain ⟨w, rest, h4, h⟩ := (bnd_ok _ _ _ _).mp h
    have hp : p.2 = rest := by
      revert h
      cases ex w with
      | ok recs =>
        intro h
        simp only [Except.ok.injEq] at h
        rw [← h]
      | error e =>
        intro h
        cases h
    refine ⟨c ++ [], ?_⟩
    rw [hp]
    refine (bnd_ok _ _ _ _).mpr ⟨c, r1, h1, ?_⟩
    refine (bnd_ok _ _ _ _).mpr ⟨n, r2, h2, ?_⟩
    refine (bnd_ok _ _ _ _).mpr ⟨u, r3, h3, ?_⟩
    exact (bnd_ok _ _ _ _).mpr ⟨w, rest, h4, rfl⟩

/-- The expansion that restores nothing. -/
def skipE : ℕ → List UInt8 → List UInt8 → Except String (List UInt8) := fun _ _ _ => .ok []

theorem jOutRetainedRead_rest (g : StageGeom) (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (i : ℕ) (k raw : List UInt8) (p : List UInt8 × List UInt8) (h : jOutRetainedRead g expand i k raw = .ok p) :
    ∃ x, jOutRetainedRead g skipE i k raw = .ok (x, p.2) := by
  match i, h with
  | 0, h => exact rdRestore_rest _ _ _ _ _ h
  | 1, h => exact rdRestore_rest _ _ _ _ _ h
  | 2, h => exact rdRestore_rest _ _ _ _ _ h
  | n + 3, h => cases h

/-- **The openings' remaining bytes**: two opening readers with the same remaining bytes give the same remaining bytes
over a key list. -/
theorem jDecOpens_rest (op1 op2 : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hop : ∀ i k raw p, op1 i k raw = .ok p → ∃ x, op2 i k raw = .ok (x, p.2)) :
    ∀ (ks : List (List UInt8)) (i : ℕ) (raw : List UInt8) (q : List UInt8 × List UInt8),
      jDecOpens op1 i ks raw = .ok q → ∃ x, jDecOpens op2 i ks raw = .ok (x, q.2)
  | [], i, raw, q, h => by
    simp only [jDecOpens, Except.ok.injEq] at h
    exact ⟨[], by rw [← h]; rfl⟩
  | k :: ks, i, raw, q, h => by
    rw [jDecOpens, ex_bind_ok_iff] at h
    obtain ⟨p, hp, h⟩ := h
    rw [ex_bind_ok_iff] at h
    obtain ⟨q', hq', h⟩ := h
    simp only [Except.ok.injEq] at h
    obtain ⟨x, hx⟩ := hop i k raw p hp
    obtain ⟨y, hy⟩ := jDecOpens_rest op1 op2 hop ks (i + 1) p.2 q' hq'
    refine ⟨x ++ y, ?_⟩
    rw [jDecOpens, ex_bind_ok_iff]
    refine ⟨(x, p.2), hx, ?_⟩
    rw [ex_bind_ok_iff]
    refine ⟨(y, q'.2), hy, ?_⟩
    rw [← h]

/-- **The attached joint proof's bytes cut from the endpoint bytes** (no oracle; the retained openings are skipped by
their length fields). -/
def attB (pfx js : ℕ) (opD : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (bytes : List UInt8) : Except String (List UInt8) :=
  jTake (pfx - ZK60.J.Blk.runHeader) (bytes.drop ZK60.J.Blk.runHeader) >>= fun body =>
  jTake 32 body.1 >>= fun pa =>
  jTake 32 pa.2 >>= fun ph =>
  jTake 32 ph.2 >>= fun pm =>
  jDecOpens opD 0 [pm.1, pa.1, ph.1] body.2 >>= fun po =>
  jTake js po.2 >>= fun att => .ok att.1

/-- **An accepted endpoint's proof is decoded from `attB` of its bytes**, for any reader `opD` with the same remaining
bytes as the endpoint's opening reader. -/
theorem attB_of_endpoint {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit js st : ℕ)
    (opDec opD : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hop : ∀ i k raw p, opDec i k raw = .ok p → ∃ x, opD i k raw = .ok (x, p.2))
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8)
    (seg : StageSeg) (proof : Proof) (e : Dig)
    (h : decodeJOutEndpoint g geomOk pfx limit js st opDec proofDec binding start bytes = .ok (seg, proof, e)) :
    ∃ att, attB pfx js opD bytes = .ok att ∧ proofDec att = .ok proof := by
  unfold decodeJOutEndpoint at h
  split_ifs at h with hgeom hlim
  rw [ex_bind_ok_iff] at h
  obtain ⟨hr, hhr, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨body, hbody, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pa, hpa, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨ph, hph, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pm, hpm, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨po, hpo, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨att, hatt, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pr, hpr, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pt, -, h⟩ := h
  split_ifs at h with hend
  rw [ex_bind_ok_iff] at h
  obtain ⟨r, -, h⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  have e0 := rdJHeader_rest _ _ _ _ bytes hr hhr
  rw [e0] at hbody
  obtain ⟨x, hx⟩ := jDecOpens_rest opDec opD hop _ 0 body.2 po hpo
  refine ⟨att.1, ?_, hpr⟩
  unfold attB
  rw [hbody]
  show (jTake 32 body.1 >>= _) = _
  rw [hpa]
  show (jTake 32 pa.2 >>= _) = _
  rw [hph]
  show (jTake 32 ph.2 >>= _) = _
  rw [hpm]
  show (jDecOpens opD 0 [pm.1, pa.1, ph.1] body.2 >>= _) = _
  rw [hx]
  show (jTake js po.2 >>= _) = _
  rw [hatt]
  rfl

/-- **Every attachment `decodeJointOut` returns, at any expansion, is `attB` of the endpoint bytes, and decodes.** -/
theorem attB_of_out (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8)) (binding start : Dig) (bytes : List UInt8)
    (seg : StageSeg) (att : DecodedOutAttachment) (e : Dig)
    (h : decodeJointOut g J expand binding start bytes = .ok (seg, att, e)) :
    attB (jOutWirePrefix g) (jointWireLen J) (jOutRetainedRead g skipE) bytes = .ok att.bytes
      ∧ decodeJoint J att.bytes = some (att.first, att.tail) := by
  unfold decodeJointOut at h
  obtain ⟨raw, hraw, hdec⟩ := attB_of_endpoint g _ _ _ _ _ (jOutRetainedRead g expand) (jOutRetainedRead g skipE)
    (jOutRetainedRead_rest g expand) _ binding start bytes seg att e h
  unfold decodeJAttachment at hdec
  cases hj : decodeJoint J raw with
  | none =>
    rw [hj] at hdec
    cases hdec
  | some q =>
    obtain ⟨first, tail⟩ := q
    rw [hj] at hdec
    simp only [Except.ok.injEq] at hdec
    subst hdec
    exact ⟨hraw, hj⟩

end Bytes

/-! ## 2. The root of the frames -/

section Root

variable {PB : Type}

/-- The first later root decoded from OUT-C's endpoint bytes, with no oracle. -/
def rootB (g : StageGeom) (bytes : List UInt8) : Option Dig :=
  match attB (jOutWirePrefix g) (jointWireLen shield3bOutJointGeo) (jOutRetainedRead g skipE) bytes with
  | .ok a => (decodeJoint shield3bOutJointGeo a).map (fun x => x.1.nextRoot)
  | .error _ => none

/-- **THE ROOT OF THE FRAMES**: the first later root decoded from frame `outIndex` at the instance's OUT-C geometry,
with no oracle. -/
def rootFS (V : PublicInstance PB) (frames : List (List UInt8)) : Option Dig :=
  (frames[outIndex]?).bind (rootB (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk))

/-- **On any accepted rule-`lrV2` OUT-C decode, at any oracle, whose attachment decodes to `(fr, tail)`, the frames'
root is `fr.nextRoot`.** -/
theorem rootFS_of_dec (H : HIn → Dig) (V : PublicInstance PB) (frames : List (List UInt8)) (rawO : List UInt8)
    (hraw : frames[outIndex]? = some rawO) (b s : Dig) (o : StageSeg × DecodedOutAttachment × Dig)
    (h : (runStepsR lrV2 H V).decodeOut rawO b s = some o) (fr : LaterP) (tail : LaterTail)
    (hJ : decodeJoint shield3bOutJointGeo o.2.1.bytes = some (fr, tail)) :
    rootFS V frames = some fr.nextRoot := by
  change (decodeJointOut (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk) shield3bOutJointGeo
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lrV2 H V.maskTag
        (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)) b s rawO).toOption = some o at h
  cases hd : decodeJointOut (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk) shield3bOutJointGeo
      (ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver.expandOutR lrV2 H V.maskTag
        (jOutStageGeom V.output.pub V.output.geo.bLogN V.output.blk)) b s rawO with
  | error err =>
    rw [hd] at h
    cases h
  | ok r =>
    rw [hd] at h
    simp only [Except.toOption, Option.some.injEq] at h
    subst h
    obtain ⟨seg, att, e⟩ := r
    obtain ⟨hatt, -⟩ := attB_of_out _ _ _ b s rawO seg att e hd
    unfold rootFS
    rw [hraw, Option.bind_some]
    unfold rootB
    rw [hatt]
    show Option.map _ (decodeJoint shield3bOutJointGeo att.bytes) = _
    rw [hJ]
    rfl

end Root

/-! ## 3. The guarded `hPreW` at S -/

section Guard

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}
variable {K : Type} [Field K] [Algebra GF K]

/-- **THE ROOT READER AT S**: the root of the frames of the prover's output read off a log prefix. -/
def rtRootS (Vs : ClsStmt Hdr → PublicInstance PB) (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) :
    List (QB L × Dig) → Option Dig :=
  rtOf A (fun o => rootFS (Vs o.1) o.2)

theorem advF_runLog (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (G : QB L → Dig) :
    ((advF A).runLog G).2 = (A.runLog G).2 := by
  unfold advF
  rw [OC.runLog_bind]
  show (A.runLog G).2 ++ [] = _
  rw [List.append_nil]

/-- **THE GUARDED `hPreW` AT S** (`CenFirstASG.hFirstJ_ASG`'s input, for every replay): at the prover's statement, on
every trace of S's run whose attachment decodes to `(fr, tail)`, outside `PredWR qa (rtRootS Vs A)` of the census's
combined log, the W2 table at `fr.nextRoot` is unchanged by the replay. -/
theorem preWCS (U : K) (hL2 : 32 + 8 * s2J.lanes ≤ L) (h64 : 64 ≤ L)
    (key : Option Dig) (domain : List UInt8) (Vs : ClsStmt Hdr → PublicInstance PB)
    (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (Ics : ∀ s, RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => gIn (Vs s)) p)
    (A : OC (QB L) Dig (ClsStmt Hdr × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa)
    (PreOC : ClsStmt Hdr × List (List UInt8) → OC (QB L) Dig (Option (Tr × Dig × List SiteJ × LaterP))) :
    ∀ s G, (A.run G).1 = s →
      ∀ (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 (Vs s) (Ics s) G) (iB (Vs s) G)
        (iI (Vs s) G) (iBTL lrV2 (Vs s) G) (iJTL lrV2 (Vs s) G) blocks ((advF A).run G))
      (fr : LaterP) (tail : LaterTail),
      decodeJoint shield3bOutJointGeo T.proof = some (fr, tail) →
      ¬ PredWR qa (rtRootS Vs A) (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 →
      Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          (((advF A).bind (fun fs => PreOC (s, fs))).runLog G).2 fr.nextRoot =
        Vw2AS (Vs s).tags L h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2
          ((advF A).runLog G).2 fr.nextRoot := by
  intro s G hs T fr tail hJ hnp
  have h0 : ((runStepsR lrV2 (liftH G) (Vs s)).decodeOut T.rawO ((iRL lrV2 (Vs s) (Ics s) G).state T.tr0)
      ((iRL lrV2 (Vs s) (Ics s) G).pos (T.st blocks).1)).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = some (T.outSeg, T.proof, T.endO) := T.hdecOut
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h0
  have hpf : o.2.1.bytes = T.proof := congrArg (fun x => x.2.1) hoe
  have hroot : rootFS (Vs s) ((advF A).run G) = some fr.nextRoot :=
    rootFS_of_dec (liftH G) (Vs s) _ T.rawO T.hrawO _ _ o ho fr tail (by rw [hpf]; exact hJ)
  have hlogA := advF_runLog A G
  refine PredWR.preWC_goodR (Vs s).tags h64 U s2J.role s2J.codeLog s2J.rowVars s2J.rows s2J.lanes hL2 (advF A)
    (fun fs => PreOC (s, fs)) qa G ?_ (rtRootS Vs A) fr.nextRoot ?_ hnp
  · rw [hlogA]
    exact OC.runLog_length_le G A qa hA
  · intro Y
    unfold rtRootS
    rw [hlogA, PredWR.rtOf_append, hs, ← hroot, advF_run]

end Guard

/-! ## Non-vacuity -/

section NonVac

/-- The opening reader that restores nothing and consumes nothing (fixture only). -/
def fxOp : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8) := fun _ _ raw => .ok ([], raw)

/-- Honest: on a frame of `88 + 96 + n` zero bytes, `attB` cuts the last `n` bytes as the attachment; failure control:
on the empty frame it refuses (the body is truncated). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises n := (attB (ZK60.J.Blk.runHeader + 96) n fxOp []).toOption = none
  honestAccepts n := (attB (ZK60.J.Blk.runHeader + 96) n fxOp (List.replicate (88 + 96 + n) 0)).toOption
    = some (List.replicate n 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(1 : ℕ), (by decide +kernel : (attB (ZK60.J.Blk.runHeader + 96) 1 fxOp []).toOption = none),
    (by decide +kernel : (attB (ZK60.J.Blk.runHeader + 96) 1 fxOp (List.replicate (88 + 96 + 1) 0)).toOption
      = some (List.replicate 1 0))⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RootFS
