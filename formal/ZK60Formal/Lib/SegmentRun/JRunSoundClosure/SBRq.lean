/-
Profile J v2 (D109), lane J7b: **the census later window's root readers and column queries** (`LaterRootQueriesS`
for the joint tower, read off the prover's frames with no oracle and no statement).

* §1 (the attachment's bytes): `rdU32_sfx`, `rdRestore_sfx`, `jOutRetainedRead_sfx`, **`jDecOpens_sfx`** (every
  frame reader returns a suffix of its input); **`jAtt js st b`** (the `js` bytes before the last `st` of `b`),
  **`endpoint_jAtt`** (an accepted OUT-C endpoint's proof decodes from `jAtt`, at ANY geometry and expansion),
  **`jointOut_jAtt`**, **`proof_jAtt`** (every attachment the rule-`lrV2` OUT-C decoder returns IS `jAtt` of the
  endpoint bytes, the joint wire's fixed length before the 32-byte trailer);
* §2 (the readers): **`jdF frames`** (the joint wire of frame `outIndex`, decoded), **`tlF`**, **`rWF`**, **`r3fF`**,
  **`rBfF`**, **`rMfF`**, **`VxF`** (`SBVl.VL` at `tlF`); **`jdF_of_trace`**: on every `RunTrace` of the rule-`lrV2`
  families whose proof decodes to `(fr, tail)`, `jdF` of the frames is `(fr, tail)`;
* §3 (the decoded tail's shape): `rdMany_all`, `rdBody_path`, `rdLater_shape`, `rdBase_shape`, `rdTail_shape`,
  **`decodeJoint_shape`** (exactly `checks` columns per rung, every path at the rung's depth);
* §4: **`rootsC`**: `CenLatJSJ.LaterRootQueriesS` at the joint shapes, `V := VxF`, the readers above, `w2Root :=
  fr.nextRoot`, for every prover `Adv` and every such trace; **`hCmV_F`**: `(advF A).bind VxF` asks at most
  `qa + nVL s2J s3J sBJ` when `A` asks at most `qa`; **`nVL_J_le`** (`≤ 2^20`), **`hTV_F`** (`qa + nVL ≤ qa + 2^63`).

No premise carries a conclusion. No probability bound.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jAtt` cuts a slice framed by one leading and two trailing bytes
exactly; failure control: the frames reader of an empty frame list reads nothing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RootFS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.DecOC
import ZK60Formal.Lib.SegmentRun.JHonest.BlockTowerSize
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBRq

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.B6b.TowerExec (LaterP LaterTail SiteJ decodeJoint jointWireLen JointGeo Shp Cols rdMany rdTail rdLater
  rdBase rdBody rdOpened rdBaseCol rdIndex Role)
open ZK60.Lib.SegmentRun
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo jOutRetainedRead jOutStageGeom
  decodeJOutEndpoint decodeJointOut DecodedOutAttachment)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WireVerifyH (entryAt iEH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (iB iI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.EvJointA (advF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iRL iBTL iJTL)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ (RtIncL)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (runStepsR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RootFS (bnd_ok rdBytes_rest guard_rest rdJHeader_rest)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenLatJSJ (LaterRootQueriesS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenXSJ (encS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVl (VL nVL tail0 VL_q2 VL_q3 VL_qd VL_qm bind_VL_bounded)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open ZK60.ProtocolClassify (RtPart ClsHdrW ClsStmt ex_bind_ok_iff)
open private decodeJAttachment from ZK60Formal.Lib.SegmentRun.JHonest.OutWire

/-! ## 1. The attachment's bytes -/

section Bytes

theorem rdU32_sfx (bs : List UInt8) (n : ℕ) (rest : List UInt8) (h : ZK60.J.Blk.rdU32 bs = .ok (n, rest)) :
    rest <:+ bs := by
  unfold ZK60.J.Blk.rdU32 at h
  obtain ⟨b, r1, h1, h2⟩ := (bnd_ok _ _ _ _).mp h
  simp only [Rd.ret, Except.ok.injEq, Prod.mk.injEq] at h2
  rw [← h2.2, rdBytes_rest 4 bs b r1 h1]
  exact List.drop_suffix 4 bs

/-- **A retained opening's remaining bytes are a suffix of its input.** -/
theorem rdRestore_sfx (clear : ℕ) (limit : Except String ℕ) (ex : List UInt8 → Except String (List UInt8))
    (bs : List UInt8) (p : List UInt8 × List UInt8) (h : ZK60.J.Blk.rdRestore clear limit ex bs = .ok p) :
    p.2 <:+ bs := by
  unfold ZK60.J.Blk.rdRestore at h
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
    rw [hp, rdBytes_rest _ _ _ _ h4, guard_rest _ _ _ _ _ h3]
    refine ((List.drop_suffix _ _).trans (rdU32_sfx _ _ _ h2)).trans ?_
    rw [rdBytes_rest _ _ _ _ h1]
    exact List.drop_suffix _ _

theorem jOutRetainedRead_sfx (g : StageGeom) (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8))
    (i : ℕ) (k raw : List UInt8) (p : List UInt8 × List UInt8) (h : jOutRetainedRead g expand i k raw = .ok p) :
    p.2 <:+ raw := by
  match i, h with
  | 0, h => exact rdRestore_sfx _ _ _ _ _ h
  | 1, h => exact rdRestore_sfx _ _ _ _ _ h
  | 2, h => exact rdRestore_sfx _ _ _ _ _ h
  | n + 3, h => cases h

/-- **The openings' remaining bytes are a suffix of their input**, for any reader with that property. -/
theorem jDecOpens_sfx (op : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hop : ∀ i k raw p, op i k raw = .ok p → p.2 <:+ raw) :
    ∀ (ks : List (List UInt8)) (i : ℕ) (raw : List UInt8) (q : List UInt8 × List UInt8),
      jDecOpens op i ks raw = .ok q → q.2 <:+ raw
  | [], i, raw, q, h => by
    simp only [jDecOpens, Except.ok.injEq] at h
    rw [← h]
  | k :: ks, i, raw, q, h => by
    rw [jDecOpens, ex_bind_ok_iff] at h
    obtain ⟨p, hp, h⟩ := h
    rw [ex_bind_ok_iff] at h
    obtain ⟨q', hq', h⟩ := h
    simp only [Except.ok.injEq] at h
    rw [← h]
    exact (jDecOpens_sfx op hop ks (i + 1) p.2 q' hq').trans (hop i k raw p hp)

/-- **The `js` bytes before the last `st` bytes of `b`.** -/
def jAtt (js st : ℕ) (b : List UInt8) : List UInt8 := (b.drop (b.length - (js + st))).take js

theorem jAtt_of_sfx (js st : ℕ) (b x y : List UInt8) (hs : x ++ y <:+ b) (hx : x.length = js)
    (hy : y.length = st) : jAtt js st b = x := by
  obtain ⟨pre, rfl⟩ := hs
  unfold jAtt
  have e : (pre ++ (x ++ y)).length - (js + st) = pre.length := by
    simp only [List.length_append, hx, hy]
    omega
  rw [e, List.drop_left, ← hx, List.take_left]

theorem jTake_ok (n : ℕ) (raw : List UInt8) (p : List UInt8 × List UInt8) (h : jTake n raw = .ok p) :
    n ≤ raw.length ∧ p = (raw.take n, raw.drop n) := by
  unfold jTake at h
  split_ifs at h with hc
  simp only [Except.ok.injEq] at h
  exact ⟨hc, h.symm⟩

/-- **AN ACCEPTED OUT-C ENDPOINT'S PROOF DECODES FROM `jAtt`**: the attachment is the `js` bytes before the `st`-byte
trailer, at any geometry and any opening reader whose remaining bytes are suffixes. -/
theorem endpoint_jAtt {Proof : Type} (g : StageGeom) (geomOk : Bool) (pfx limit js st : ℕ)
    (opDec : ℕ → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8))
    (hop : ∀ i k raw p, opDec i k raw = .ok p → p.2 <:+ raw)
    (proofDec : List UInt8 → Except String Proof) (binding start : Dig) (bytes : List UInt8)
    (seg : StageSeg) (proof : Proof) (e : Dig)
    (h : decodeJOutEndpoint g geomOk pfx limit js st opDec proofDec binding start bytes = .ok (seg, proof, e)) :
    proofDec (jAtt js st bytes) = .ok proof := by
  unfold decodeJOutEndpoint at h
  split_ifs at h with hgeom hlim
  rw [ex_bind_ok_iff] at h
  obtain ⟨hr, hhr, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨body, hbody, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pa, -, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨ph, -, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pm, -, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨po, hpo, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨att, hatt, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pr, hpr, h⟩ := h
  rw [ex_bind_ok_iff] at h
  obtain ⟨pt, hpt, h⟩ := h
  split_ifs at h with hend
  rw [ex_bind_ok_iff] at h
  obtain ⟨r, -, h⟩ := h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  have e0 := rdJHeader_rest _ _ _ _ bytes hr hhr
  obtain ⟨-, hb⟩ := jTake_ok _ _ _ hbody
  have hb2 : body.2 <:+ bytes := by
    rw [hb, e0]
    exact (List.drop_suffix _ _).trans (List.drop_suffix _ _)
  have hpo2 := (jDecOpens_sfx opDec hop _ 0 body.2 po hpo).trans hb2
  obtain ⟨hl1, ha⟩ := jTake_ok _ _ _ hatt
  obtain ⟨hl2, hp⟩ := jTake_ok _ _ _ hpt
  have hnil : att.2.drop st = [] := by
    have h2 : pt.2 = [] := not_not.mp hend
    rw [hp] at h2
    exact h2
  have hlen2 : att.2.length = st := by
    have := List.drop_eq_nil_iff.mp hnil
    omega
  have hsplit : att.1 ++ att.2 = po.2 := by
    rw [ha]
    exact List.take_append_drop js po.2
  have hlen1 : att.1.length = js := by
    rw [ha, List.length_take]
    omega
  rw [jAtt_of_sfx js st bytes att.1 att.2 (by rw [hsplit]; exact hpo2) hlen1 hlen2]
  exact hpr

/-- **Every attachment `decodeJointOut` returns IS `jAtt` of the endpoint bytes**, at any geometry and expansion. -/
theorem jointOut_jAtt (g : StageGeom) (J : JointGeo)
    (expand : ℕ → List UInt8 → List UInt8 → Except String (List UInt8)) (binding start : Dig) (bytes : List UInt8)
    (seg : StageSeg) (att : DecodedOutAttachment) (e : Dig)
    (h : decodeJointOut g J expand binding start bytes = .ok (seg, att, e)) :
    att.bytes = jAtt (jointWireLen J) 32 bytes := by
  unfold decodeJointOut at h
  have hd := endpoint_jAtt g _ _ _ _ _ (jOutRetainedRead g expand) (jOutRetainedRead_sfx g expand) _ binding start
    bytes seg att e h
  unfold decodeJAttachment at hd
  cases hj : decodeJoint J (jAtt (jointWireLen J) 32 bytes) with
  | none =>
    rw [hj] at hd
    cases hd
  | some q =>
    obtain ⟨first, tail⟩ := q
    rw [hj] at hd
    simp only [Except.ok.injEq] at hd
    rw [← hd]

/-- **The rule-`lrV2` OUT-C decoder's attachment bytes are `jAtt` of the endpoint bytes** (any oracle). -/
theorem proof_jAtt {PB : Type} (H : HIn → Dig) (V : PublicInstance PB) (rawO : List UInt8) (b s : Dig)
    (o : StageSeg × DecodedOutAttachment × Dig) (h : (runStepsR lrV2 H V).decodeOut rawO b s = some o) :
    o.2.1.bytes = jAtt (jointWireLen shield3bOutJointGeo) 32 rawO := by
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
    exact jointOut_jAtt _ _ _ b s rawO seg att e hd

end Bytes

/-! ## 2. The readers off the frames -/

section Readers

/-- **The joint wire of frame `outIndex`, decoded** (no oracle, no statement). -/
def jdF (frames : List (List UInt8)) : Option (LaterP × LaterTail) :=
  (frames[outIndex]?).bind (fun b => decodeJoint shield3bOutJointGeo (jAtt (jointWireLen shield3bOutJointGeo) 32 b))

/-- The decoded later tail (default `SBVl.tail0`). -/
def tlF (frames : List (List UInt8)) : LaterTail := ((jdF frames).map Prod.snd).getD tail0

/-- The decoded W2 root (default `zeroDig`). -/
def rWF (frames : List (List UInt8)) : Dig := ((jdF frames).map (fun x => x.1.nextRoot)).getD zeroDig

def r3fF (frames : List (List UInt8)) : Dig := (tlF frames).second.nextRoot

def rBfF (frames : List (List UInt8)) : Dig := (tlF frames).third.nextRoot

def rMfF (frames : List (List UInt8)) : Dig := (tlF frames).base.maskRoot

/-- **The census later verifier**: the salted opening queries of the decoded tail at the joint shapes. -/
def VxF (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L)
    (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)
    (frames : List (List UInt8)) : OC (QB L) Dig Unit :=
  VL tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm (tlF frames)

variable {PB : Type} {Vi : IncV} {p : RtPart} {L : ℕ} {Hdr : Type}

/-- **ON EVERY TRACE WHOSE PROOF DECODES TO `(fr, tail)`, THE FRAMES' READER RETURNS `(fr, tail)`.** -/
theorem jdF_of_trace (key : Option Dig) (domain : List UInt8) (base : Entry (Layout PB)) (hw : Hdr → ClsHdrW)
    (s : ClsStmt Hdr) (V : PublicInstance PB) (Ic : RtIncL lrV2 L (fun _ : Unit => Vi) (fun _ => SigAd.gIn V) p)
    (G : QB L → Dig) (segs : List (List UInt8))
    (T : RunTrace (iEH (entryAt base domain key hw s) G) (iRL lrV2 V Ic G) (iB V G) (iI V G) (iBTL lrV2 V G)
      (iJTL lrV2 V G) blocks segs)
    (fr : LaterP) (tail : LaterTail) (hJ : decodeJoint shield3bOutJointGeo T.proof = some (fr, tail)) :
    jdF segs = some (fr, tail) := by
  have h0 : ((runStepsR lrV2 (liftH G) V).decodeOut T.rawO ((iRL lrV2 V Ic G).state T.tr0)
      ((iRL lrV2 V Ic G).pos (T.st blocks).1)).map (fun r => (r.1, r.2.1.bytes, r.2.2))
      = some (T.outSeg, T.proof, T.endO) := T.hdecOut
  obtain ⟨o, ho, hoe⟩ := Option.map_eq_some_iff.mp h0
  have hpf : o.2.1.bytes = T.proof := congrArg (fun x => x.2.1) hoe
  have hj := proof_jAtt (liftH G) V T.rawO _ _ o ho
  unfold jdF
  rw [T.hrawO, Option.bind_some, ← hj, hpf, hJ]

end Readers

/-! ## 3. The decoded tail's shape -/

section Shape

open ZK60.B6b.TowerExec (Opened BaseCol BaseP)

theorem rdMany_all {α : Type} (rd : ZK60.B6b.TowerExec.Rd α) (P : α → Prop)
    (hP : ∀ b x r, rd b = some (x, r) → P x) :
    ∀ (n : ℕ) (b : List UInt8) (xs : List α) (r : List UInt8), ZK60.B6b.TowerExec.rdMany rd n b = some (xs, r) → ∀ x ∈ xs, P x
  | 0, b, xs, r, h => by
    rw [ZK60.B6b.TowerExec.rdMany] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    intro x hx
    cases hx
  | n + 1, b, xs, r, h => by
    rw [ZK60.B6b.TowerExec.rdMany] at h
    split at h
    · rename_i y r1 hy
      obtain ⟨⟨ys, r2⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      have hx : y :: ys = xs := by simpa using congrArg Prod.fst he
      rw [← hx]
      intro x hx'
      rcases List.mem_cons.mp hx' with rfl | hm
      · exact hP b x r1 hy
      · exact rdMany_all rd P hP n r1 ys r2 h2 x hm
    · cases h

theorem rdBody_path (g : Cols) (b : List UInt8) (c : ZK60.B6b.TowerExec.Col) (r : List UInt8)
    (h : rdBody g b = some (c, r)) : c.path.length = g.depth := by
  unfold rdBody at h
  split at h
  · split at h
    · obtain ⟨⟨pth, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact BlockTowerSize.rdMany_len _ _ _ _ _ h2
    · cases h
  · cases h

theorem rdOpened_path (g : Cols) (b : List UInt8) (o : Opened) (r : List UInt8)
    (h : rdOpened g b = some (o, r)) : o.col.path.length = g.depth := by
  unfold rdOpened at h
  split at h
  · obtain ⟨⟨c, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact rdBody_path g _ c r' h2
  · cases h

theorem rdBaseCol_path (g : Cols) (b : List UInt8) (c : BaseCol) (r : List UInt8)
    (h : rdBaseCol g b = some (c, r)) : c.data.path.length = g.depth ∧ c.mask.path.length = g.depth := by
  unfold rdBaseCol at h
  split at h
  · split at h
    · rename_i d r1 hd
      obtain ⟨⟨m, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨rdBody_path g _ d r1 hd, rdBody_path g _ m r' h2⟩
    · cases h
  · cases h

theorem rdLater_shape (g : Cols) (rounds : ℕ) (b : List UInt8) (lp : LaterP) (r : List UInt8)
    (h : rdLater g rounds b = some (lp, r)) :
    lp.cols.length = g.count ∧ ∀ o ∈ lp.cols, o.col.path.length = g.depth := by
  unfold rdLater at h
  split at h
  · split at h
    · obtain ⟨⟨cs, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨BlockTowerSize.rdMany_len _ _ _ _ _ h2,
        rdMany_all _ (fun o : Opened => o.col.path.length = g.depth) (rdOpened_path g) _ _ _ _ h2⟩
    · cases h
  · cases h

theorem rdBase_shape (g : Cols) (mw pw : ℕ) (b : List UInt8) (bp : BaseP) (r : List UInt8)
    (h : rdBase g mw pw b = some (bp, r)) :
    bp.cols.length = g.count ∧ ∀ c ∈ bp.cols, c.data.path.length = g.depth ∧ c.mask.path.length = g.depth := by
  unfold rdBase at h
  split at h
  · split at h
    · split at h
      · split at h
        · obtain ⟨⟨cs, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact ⟨BlockTowerSize.rdMany_len _ _ _ _ _ h2,
            rdMany_all _ (fun c : BaseCol => c.data.path.length = g.depth ∧ c.mask.path.length = g.depth)
              (rdBaseCol_path g) _ _ _ _ h2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The shape facts of a decoded later tail at geometry `Gl`. -/
def TailShape (Gl : ZK60.B6b.TowerExec.LaterGeo) (t : LaterTail) : Prop :=
  (t.second.cols.length = Gl.w2.checks ∧ ∀ o ∈ t.second.cols, o.col.path.length = Gl.w2.codeLog)
  ∧ (t.third.cols.length = Gl.w3.checks ∧ ∀ o ∈ t.third.cols, o.col.path.length = Gl.w3.codeLog)
  ∧ (t.base.cols.length = Gl.w4.checks
    ∧ ∀ c ∈ t.base.cols, c.data.path.length = Gl.w4.codeLog ∧ c.mask.path.length = Gl.w4.codeLog)

theorem rdTail_shape (Gl : ZK60.B6b.TowerExec.LaterGeo) (b : List UInt8) (t : LaterTail) (r : List UInt8)
    (h : rdTail Gl b = some (t, r)) : TailShape Gl t := by
  unfold rdTail at h
  split at h
  · rename_i s r1 hs
    split at h
    · rename_i t3 r2 ht
      obtain ⟨⟨bs, r'⟩, h2, he⟩ := Option.map_eq_some_iff.mp h
      have hc : (⟨s, t3, bs⟩ : LaterTail) = t := by simpa using congrArg Prod.fst he
      rw [← hc]
      exact ⟨rdLater_shape _ _ _ _ _ hs, rdLater_shape _ _ _ _ _ ht, rdBase_shape _ _ _ _ _ _ h2⟩
    · cases h
  · cases h

/-- **A DECODED JOINT WIRE'S TAIL HAS EXACTLY `checks` COLUMNS PER RUNG, EVERY PATH AT THE RUNG'S DEPTH.** -/
theorem decodeJoint_shape (J : JointGeo) (b : List UInt8) (f : LaterP) (t : LaterTail)
    (h : decodeJoint J b = some (f, t)) : TailShape J.later t := by
  unfold decodeJoint at h
  split_ifs at h with hl
  split at h
  · split_ifs at h with hm
    split at h
    · split at h
      · rename_i t' r2 ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact rdTail_shape _ _ _ _ ht
      · cases h
    · cases h
  · cases h

end Shape

/-! ## 4. `LaterRootQueriesS` at the census -/

section Roots

variable {L : ℕ} (tags : Role → MTag) (h64 : 64 ≤ L) (hL2 : 32 + 8 * s2J.lanes ≤ L) (hL3 : 32 + 8 * s3J.lanes ≤ L)
  (hLB : 32 + 8 * sBJ.lanes ≤ L) (hLm : 32 + 8 * (sBJ.withRole .baseMask).lanes ≤ L)

/-- **`LaterRootQueriesS` FOR THE JOINT TOWER, AT EVERY PROVER**: whenever `jdF` of the prover's frames is `(fr, tail)`
(as on every trace whose proof decodes so, `jdF_of_trace`), the readers return the tail's roots and every later
column's salted opening queries are asked by `(advF ..).bind VxF`. -/
theorem rootsC (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) (fr : LaterP) (tail : LaterTail)
    (hd : jdF (Adv.run G) = some (fr, tail)) :
    LaterRootQueriesS s2J s3J sBJ L tags h64 hL2 hL3 hLB hLm Adv (VxF tags L h64 hL2 hL3 hLB hLm) rWF r3fF rBfF rMfF
      fr.nextRoot tail G := by
  have htl : tlF (Adv.run G) = tail := by
    unfold tlF
    rw [hd]
    rfl
  have hsh : TailShape shield3bOutJointGeo.later (tlF (Adv.run G)) := by
    rw [htl]
    unfold jdF at hd
    obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.mp hd
    exact decodeJoint_shape _ _ _ _ hb
  obtain ⟨⟨hn2, hp2⟩, ⟨hn3, hp3⟩, ⟨hnB, hpB⟩⟩ := hsh
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rWF
    rw [hd]
    rfl
  · unfold r3fF
    rw [htl]
  · unfold rBfF
    rw [htl]
  · unfold rMfF
    rw [htl]
  · rw [← htl]
    exact VL_q2 tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm G Adv tlF (le_of_eq hn2) hp2
  · rw [← htl]
    exact VL_q3 tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm G Adv tlF (le_of_eq hn3) hp3
  · rw [← htl]
    exact VL_qd tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm G Adv tlF (le_of_eq hnB) (fun c hc => (hpB c hc).1)
  · rw [← htl]
    exact VL_qm tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm G Adv tlF (le_of_eq hnB) (fun c hc => (hpB c hc).2)

/-- **The census later verifier's budget**: `(advF A).bind VxF` asks at most `qa + nVL s2J s3J sBJ`. -/
theorem hCmV_F {σ : Type} (A : OC (QB L) Dig (σ × List (List UInt8))) (qa : ℕ) (hA : A.Bounded qa) :
    ((advF A).bind (VxF tags L h64 hL2 hL3 hLB hLm)).Bounded (qa + nVL s2J s3J sBJ) :=
  bind_VL_bounded tags L h64 s2J s3J sBJ hL2 hL3 hLB hLm (advF A) tlF qa (DecOC.bind_ret_bounded hA Prod.snd)

/-- **The joint later shapes' count**: at most `2^20`. -/
theorem nVL_J_le : nVL s2J s3J sBJ ≤ 2 ^ 20 := by
  decide

theorem hTV_F (qa : ℕ) : qa + nVL s2J s3J sBJ ≤ qa + 2 ^ 63 := by
  have := nVL_J_le
  have h : (2 : ℕ) ^ 20 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

end Roots

/-! ## Non-vacuity -/

/-- **`jAtt` cuts the framed slice exactly**; failure control: an empty frame list reads no joint wire. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List UInt8 × List UInt8
  premises p := p.1.length = 3 ∧ p.2.length = 2
  honestAccepts p := jAtt 3 2 ([9] ++ (p.1 ++ p.2)) = p.1 ∧ jdF [] = none

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([1, 2, 3], [4, 5]), ⟨rfl, rfl⟩,
    jAtt_of_sfx 3 2 _ [1, 2, 3] [4, 5] (List.suffix_append [9] _) rfl rfl, rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBRq
