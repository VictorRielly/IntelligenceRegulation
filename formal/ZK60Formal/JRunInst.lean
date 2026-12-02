/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 4: **the instance's contracts at J's installed run**
(the hypotheses of `jrun_knowledge_rt` that do not go through the first rung), discharged where J's run order and the
code fix them, and combined into **`jrun_knowledge_inst`**.

Read 2026-12-02 at head 04f8be973 (paths relative to `ops/zkp-mvp/gpu-metal/hashline/src/private_block/`; nothing
there is changed):
* `token_io/classify.rs:1862-1878` (`ClassifyRunStatement::transcript`, the common entry's `st.transcript()`): the
  profile-tagged transcript, then the eight absorbs `run-shape`, `expected-IO`, `public-statement`, `parameters`,
  `calibration`, `schedule`, `classify-verdict`, `classify-chunk`: W16R2's run header, modelled by
  `RunAbsHdr.lean`'s `clsStart` / `clsHdrOps` (the same Rust function serves both runs);
* `joint_boundary.rs:146-169` (`bind_root`): after the keyed check, `tr.absorb(b"joint-boundary-statement",
  blake3(config, context, scale, …))` and `tr.absorb(b"joint-boundary-root", root)`: TWO absorbs, the first on a
  digest of the configuration and the context (`stmtD`, a parameter: blake3 is not the transcript hash);
* `token_io/classify_joint_run.rs:66-68`: `BlockFrame::decode(raw, &lay, index, binding, &position_tag(tr))` with
  `index = k + 1`, then `tr.absorb_u64(b"pb-run-stage", index)`, `tr.absorb(b"pb-run-block", &block_digests[k])`;
* `wire/joint.rs:99-111` (`BlockFrame::decode`, J6's `jDecode`, `JBlockDec.lean`), `TOTAL = BLOCKS + 2`;
* `token_io/stage_in_c.rs:496-585` (`verify_joint`, `verify_inner`): IN-C's operations are W16R2's from `A` on (the
  slot loop, `M`, `A`, `H`, the input endpoint's opening); its frame is the two `pb-run-*` absorbs and NO `B` root
  (`:536-543`); `run_slots_with` (`:244-266`) iterates over the SCHEDULE's slots (`cx.lay.sched.slots.len()`), so the
  count of operations is fixed by the geometry once the segment's slots are the schedule's (the decoder's guarantee).

**What is proved.**
* `jBindRootC`, **`jBindRootC_ops`**: `bind_root`'s two absorbs are `jBindOps` (`JRt.hbind`); `jStageAbsC`,
  **`jStageAbsC_ops`**: the `pb-run-*` absorbs are `jStageOps` (`JRt.hstage`).
* **`jHdr_start`**, `jHdr_fit`: the common entry's transcript is `runOps` of `clsHdrOf` from the fresh keyed
  transcript, eight operations each within `L` (`JRt.hstart`, `JRt.hhdrFit`).
* `jNoLeg`, `jPk`: **J's installed block parameters**: W16R2's (`shdU1_Pk0`, i.e. `covParamsW16` of block `k`'s layer)
  with the legacy A/H opening dimensions zero (J6's `NoLegacy`: J opens `A` and `H` through the tower). On them:
  **`jPk_hPm`** (`M` is `maskField tag 23`, `JRt`'s `hPm`), **`jPk_hgeom`** (every slot of degree at least one),
  **`jPk_hdefA`**, **`jPk_hdefH`** (every slot's definition has `aCntW16Shield[s]` private tables in `A` and
  `hCntW16Shield[s]` in `H`), `jPk_noLegacy`, `jPk_hgt`.
* `jDecFrame`, **`jDecFrame_shape`**: the run's frame decoder is J6's `jDecode` at index `k + 1` of `TOTAL = 28`;
  every frame it accepts has the geometry's slots and round counts (`hdecS`), by `jDecode_spec`.
* `jIncFrameOps`, `jIncData`, `jIncPart`, `JIncShaped`, **`jInc_ops`** (IN-C'S TRANSCRIPT CONTRACT ON J'S RUN): for
  any IN-C verifier with W16R2's schedule contract `RtInc` (built at L29's verifier by `rcIncAt`), an accepted
  `jIncVerify` of a segment of the decoder's shape moves the run transcript by exactly W16R2's part steps with J's
  two-absorb frame (`jIncPart`: three operations fewer than W16R2's single phase), with the profile's counts, each
  within `L ≥ 2^20`.
* `JInSeg`, `jStageStepsS` (J's stages with the decoded segment's shape carried by its type), **`jRtInst`**: J's run
  schedule `JRt` BUILT from the above; `jrun_stages_io_S` (milestone 3's IO half at this instance).
* `jop_fit`, `jRootOps_fit`, `jTowerOps_fit`, `jBlkOps_fit`, `jDecFrame_core`, `jPk_geomL`, `jPk_maskVec`,
  **`jinst_hfitB`**: every operation of every accepted block stage fits `L ≥ 2^20` (the slots' bytes by the decoded
  frame's shape, `M`'s vectors of `1024` words, the tower's value lists of `111` and `45` values by the private-table
  counts) (`hfitB`).
* **`jrun_knowledge_inst`**: `jrun_knowledge_rt` at the installed instance with `JRt` (`hstart`, `hbind`, `hin`,
  `hstage`), `hPm`, `hgeom`, `hdefA`, `hdefH`, `hdecS` and `hfitB` DISCHARGED.

**What remains explicit** (named in `jrun_knowledge_inst`):
* `hRp` (the replay; it goes through the earlier towers' terminals and so the first rung, D89), `hcsIO` (D89);
* the stage terms `hIn`/`hOut` (knowledge half): W16R2's `shdU1_inst_hdin_cl`/`shdU1_inst_hdout` are doom covers
  of W16R2's ordered run kinds (`rtKoW`) on W16R2's run transcript (`RtRun.tr`, `rtTr` at `shdU1_rtRun`'s profile),
  with the stage IO read through the boundary matrices (`bxUxVW16`, `epxIOEW`); porting them needs J's run as an
  `RtRun`-style profile (`RtProf` with J's parts), the kind family on it, and the stage functionals `sshΦI`/`sshΦO`
  with their IO slot read from J's planes (`stage_ioTrue_of_rec`) — not done here;
* the IN-C decoder's shape (`decode_joint_in`, `compact_wire/joint.rs:106-111`, abstract in J1): carried by the type
  `JInSeg` of the decoder's output;
* the first rung, the later rungs' Fiat–Shamir lift and the 97-bit budget, as before.

**The J7 kill line** (a stage's knowledge statement on J's run needs a check the Rust does not make) is NOT met by
anything proved here: IN-C's operations are the Rust's (`stage_in_c.rs:536-585`), and the slot count comes from the
schedule (`:251`), which the decoder's shape matches.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunStage
import ZK60Formal.JBlockDec
import ZK60Formal.JBlockInst
import ZK60Formal.RunTrStages
import ZK60Formal.RunAbsHdr
import ZK60Formal.RunBlkU1Spec
import ZK60Formal.BlockDefinePoly
import ZK60Formal.BlockDefineW16Shield

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. `bind_root` and the `pb-run-*` absorbs -/

section Steps

variable (H : HIn → Dig)

/-- **`bind_root`** (`joint_boundary.rs:146-169`): the statement digest `stmtD b` of the context `b`, then J's root. -/
def jBindRootC (stmtD : Dig → Dig) (b root : Dig) (t : Tr) : Tr :=
  (t.absorb H labJStmt (stmtD b).toList).absorb H labJRoot root.toList

/-- `bind_root` moves the transcript by `jBindOps` (`JRt.hbind`). -/
theorem jBindRootC_ops (stmtD : Dig → Dig) (b root : Dig) (t : Tr) :
    jBindRootC H stmtD b root t = runOps H t (jBindOps (stmtD b) root) := by
  simp only [jBindRootC, jBindOps, runOps]

/-- **The `pb-run-*` absorbs of block `k`** (`classify_joint_run.rs:67-68`): the stage index `k + 1`, the block's
digest. -/
def jStageAbsC (bdig : ℕ → Dig) (k : ℕ) (t : Tr) : Tr :=
  (t.absorbU64 H ZK60.ProtocolClassify.labRunStage (UInt64.ofNat (k + 1))).absorb H
    ZK60.ProtocolClassify.labRunBlock (bdig k).toList

/-- The `pb-run-*` absorbs move the transcript by `jStageOps` (`JRt.hstage`). -/
theorem jStageAbsC_ops (bdig : ℕ → Dig) (k : ℕ) (t : Tr) :
    jStageAbsC H bdig k t = runOps H t (jStageOps k (bdig k)) := by
  simp only [jStageAbsC, jStageOps, runOps, Tr.absorbU64]

end Steps

/-! ## 2. The run header (`st.transcript()`) -/

section Hdr

variable {Hdr : Type}

/-- **The common entry's transcript is the run header's operations** from the fresh keyed transcript (`JRt.hstart`). -/
theorem jHdr_start (domain : List UInt8) (key : Option Dig) (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW)
    (s : ZK60.ProtocolClassify.ClsStmt Hdr) (H : HIn → Dig) (tr0 : Tr)
    (h : some (ZK60.ProtocolClassify.clsStart domain key hw H s) = some tr0) :
    tr0 = runOps H (Tr.newKeyed H domain key) (ZK60.ProtocolClassify.clsHdrOf hw s) := by
  rw [← Option.some.inj h]
  exact ZK60.ProtocolClassify.ab_hstart domain key hw H s

/-- The header's operations fit `L` (`JRt.hhdrFit`). -/
theorem jHdr_fit (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr) (L : ℕ)
    (hfit : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L) :
    ∀ op ∈ ZK60.ProtocolClassify.clsHdrOf hw s, op.len ≤ L :=
  ZK60.ProtocolClassify.clsHdrOps_fit (hw s.hdr) s.inRoot s.verdict L hfit

theorem jHdr_length (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW) (s : ZK60.ProtocolClassify.ClsStmt Hdr) :
    (ZK60.ProtocolClassify.clsHdrOf hw s).length = 8 := rfl

end Hdr

/-! ## 3. J's installed block parameters -/

section Params

/-- **No legacy A/H opening**: the block parameters with the legacy opening dimensions zero (J's `A` and `H` are opened
by the tower; J6's `NoLegacy`). -/
def jNoLeg (P : BlockParams) : BlockParams :=
  { P with geom := { P.geom with blk := ⟨0, 0, P.geom.blk.encCols, P.geom.blk.path⟩, aGroups := 0, hGroups := 0 } }

theorem jNoLeg_noLegacy (P : BlockParams) : NoLegacy (jNoLeg P).geom := ⟨rfl, rfl, rfl, rfl⟩

theorem jNoLeg_slots (P : BlockParams) : (jNoLeg P).geom.slots = P.geom.slots := rfl
theorem jNoLeg_terms (P : BlockParams) : (jNoLeg P).geom.terms = P.geom.terms := rfl
theorem jNoLeg_mask (P : BlockParams) : (jNoLeg P).maskVerify = P.maskVerify := rfl
theorem jNoLeg_define (P : BlockParams) : (jNoLeg P).define = P.define := rfl
theorem jNoLeg_slotShape (P : BlockParams) (i : ℕ) : slotShape (jNoLeg P) i = slotShape P i := rfl

/-- **J's installed block parameters of block `k`**: W16R2's Shieldstral `export_u1` block parameters
(`shdU1_Pk0`: `covParamsW16` at block `k`'s layer and public data), with no legacy opening. -/
noncomputable def jPk (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (k : ℕ) : BlockParams :=
  jNoLeg (ZK60.ProtocolClassify.shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

theorem jPk_cov (k : ℕ) : ∃ (Ly : ZK60.RunShape.Shield.ShieldLayer)
    (Pb : ZK60.Block.BlockPublic (ZK60.RunShape.Shield.shieldShape Ly)),
    jPk tag ioIn ioOut checkOpening Rp k
      = jNoLeg (ZK60.Exec.Block.Join.W16U1.Cover.covParamsW16 tag ioIn ioOut checkOpening Ly Pb) := by
  obtain ⟨Ly, Pb, e⟩ := ZK60.ProtocolClassify.shdU1_Pk0_exists_blkParams tag ioIn ioOut checkOpening Rp k
  exact ⟨Ly, Pb, by rw [jPk, e]⟩

/-- **`M` is W16R2's `maskField tag 23`** at every block (`hPm`). -/
theorem jPk_hPm (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).maskVerify = maskField tag 23 := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

theorem jPk_slots (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).geom.slots = ZK60.Exec.Block.W16R2.shieldSlots := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

theorem jPk_terms (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).geom.terms = ZK60.Exec.Block.W16R2.shieldTerms := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  rfl

theorem jPk_noLegacy (k : ℕ) : NoLegacy (jPk tag ioIn ioOut checkOpening Rp k).geom :=
  jNoLeg_noLegacy _

/-- The slot schedule and the terminal counts have the same length (23). -/
theorem jPk_hgt (k : ℕ) :
    (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length = (jPk tag ioIn ioOut checkOpening Rp k).geom.terms.length := by
  rw [jPk_slots, jPk_terms]
  decide

theorem shieldSlots_deg : ∀ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, 1 ≤ x.2.2 := by decide

/-- **Every slot has degree at least one** (`hgeom`). -/
theorem jPk_hgeom (k i : ℕ) (hi : i < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length) :
    1 ≤ (slotShape (jPk tag ioIn ioOut checkOpening Rp k) i).2.2 := by
  have hs := jPk_slots tag ioIn ioOut checkOpening Rp k
  rw [hs] at hi
  have hmem : ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) ∈ ZK60.Exec.Block.W16R2.shieldSlots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  show 1 ≤ ((jPk tag ioIn ioOut checkOpening Rp k).geom.slots.getD i (0, 0, 0)).2.2
  rw [hs]
  exact shieldSlots_deg _ hmem

/-- `define`'s commitment schedule at J's installed parameters (`Link.DefCm`). -/
theorem jPk_defCm (k : ℕ) :
    ZK60.Exec.Link.DefCm (jPk tag ioIn ioOut checkOpening Rp k) ZK60.Exec.Link.aCntW16Shield
      ZK60.Exec.Link.hCntW16Shield := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  exact defineS_defCm _ _ _ rfl _ _ (DefW16.progW16_shieldU1_cntA Ly.cnA Ly.cnM ioIn ioOut)
    (DefW16.progW16_shieldU1_cntH Ly.cnA Ly.cnM ioIn ioOut)

/-- **The private tables in `A` per slot** (`hdefA`): `aCntW16Shield[s]`. -/
theorem jPk_hdefA (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jPk tag ioIn ioOut checkOpening Rp k).define s hist dr = .ok df) :
    cmCount .a df.tabs = ZK60.Exec.Link.aCntW16Shield.getD s 0 :=
  (jPk_defCm tag ioIn ioOut checkOpening Rp k s hist dr df h).1

/-- **The private tables in `H` per slot** (`hdefH`): `hCntW16Shield[s]`. -/
theorem jPk_hdefH (k s : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (h : (jPk tag ioIn ioOut checkOpening Rp k).define s hist dr = .ok df) :
    cmCount .h df.tabs = ZK60.Exec.Link.hCntW16Shield.getD s 0 :=
  (jPk_defCm tag ioIn ioOut checkOpening Rp k s hist dr df h).2

end Params

/-! ## 4. The frame decoder -/

section Dec

/-- **The run's frame decoder** (`classify_joint_run.rs:66`, `BlockFrame::decode`): J6's `jDecode` at block `k`'s
geometry, index `k + 1` of `TOTAL = BLOCKS + 2`, the run binding and the position tag; the frame handed on is the
core `BlockFrame::view` gives (`jCoreOf`) and the tower's bytes. The extent limits, `M`'s restore limit, the frontier
expansion and `MAX_TOWER` are parameters. -/
def jDecFrame (g : ℕ → Geom) (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8))
    (maxTower : ℕ) (k : ℕ) (raw : List UInt8) (b p : Dig) : Option ((Core × Option (List UInt8)) × Dig) :=
  match jDecode (g k) (lim k) (ZK60.J.blocks + 2) (k + 1) b p (mLim k) expand maxTower raw with
  | .ok (f, e) => some ((jCoreOf f, some f.tower), e)
  | .error _ => none

/-- **`hdecS` from the decoder**: every frame `jDecFrame` accepts has the geometry's slot count and round counts. -/
theorem jDecFrame_shape (P : ℕ → BlockParams) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hgt : ∀ k, (P k).geom.slots.length = (P k).geom.terms.length) (hnl : ∀ k, NoLegacy (P k).geom)
    (k : ℕ) (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (P k).geom) lim mLim expand maxTower k raw b p = some (fr, fin)) :
    fr.1.slots.length = (P k).geom.slots.length
      ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (P k) i).1 + (slotShape (P k) i).2.1 := by
  unfold jDecFrame at h
  split at h
  · rename_i f e hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hsh, -⟩ := jDecode_spec (hgt k) (hnl k) hd
    refine ⟨hsh.1, fun i sp hsp => ?_⟩
    have hi : i < (P k).geom.slots.length := by
      rw [← hsh.1]
      exact (List.getElem?_eq_some_iff.mp hsp).1
    have hit : i < (P k).geom.terms.length := by rw [← hgt k]; exact hi
    have hs : (P k).geom.slots[i]? = some ((P k).geom.slots[i]) := List.getElem?_eq_getElem hi
    have ht : (P k).geom.terms[i]? = some ((P k).geom.terms[i]) := List.getElem?_eq_getElem hit
    have e := (hsh.2.1 i sp _ _ hsp hs ht).1
    show sp.rounds.length = ((P k).geom.slots.getD i (0, 0, 0)).1 + ((P k).geom.slots.getD i (0, 0, 0)).2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact e
  · cases h

end Dec

/-! ## 5. Stage IN-C's transcript contract on J's run -/

section InC

/-- J's IN-C frame as operations (`stage_in_c.rs:539-540`, no `B` root): `pb-run-stage 0`, `pb-run-block`. -/
def jIncFrameOps (V : IncV) : List Op :=
  [.absorb ZK60.ProtocolClassify.labRunStage (le64 0), .absorb ZK60.ProtocolClassify.labRunBlock V.pub.embDigest.toList]

theorem jIncFrame_ops (H : HIn → Dig) (V : IncV) (t : Tr) : jIncFrame H V t = runOps H t (jIncFrameOps V) := by
  simp only [jIncFrame, jIncFrameOps, runOps, Tr.absorbU64]

theorem jIncFrameOps_fit (V : IncV) (Lq : ℕ) (hL : 2 ^ 20 ≤ Lq) : ∀ op ∈ jIncFrameOps V, op.len ≤ Lq := by
  intro op hop
  simp only [jIncFrameOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl <;>
    simp only [Op.len, ZK60.ProtocolClassify.labRunStage, ZK60.ProtocolClassify.labRunBlock, length_le64,
      List.length_cons, List.length_nil, List.Vector.toList_length] <;> omega

theorem jIncFrameOps_sq (V : IncV) : ZK60.Exec.Link.sqN (jIncFrameOps V) = 0 := rfl

/-- **What J's IN-C absorbs**, read off its segment: J's frame, W16R2's head and slots (written at the context
`cx0`), then `M`'s opening and the openings of `A`, `H` and the input endpoint. -/
def jIncData (V : IncV) (cx0 : IncCtx) (seg : StageSeg) : ZK60.ProtocolClassify.RtData :=
  ⟨jIncFrameOps V ++ (StageFS.stageRootOps (V.bp cx0) seg.core (incHeadDraws V.pub)
      ++ Block.fullOps (V.bp cx0) 0 seg.core.slots),
    seg.core.maskOpen, seg.core.aOpen, seg.core.hOpen, seg.closes.headD IncV.ozk0⟩

/-- **J's IN-C profile**: W16R2's (`rcIncPart`), with J's two-absorb frame in place of W16R2's five operations. -/
def jIncPart (p : ZK60.ProtocolClassify.RtPart) : ZK60.ProtocolClassify.RtPart := { p with pre := p.pre - 3 }

/-- **The decoder's shape of an IN-C segment**: the core of the stage geometry's shape, the closed opening with the
profile's group count (W16R2's `rt_decodeStage_spec` gives both for W16R2's decoder). -/
def JIncShaped (V : IncV) (p : ZK60.ProtocolClassify.RtPart) (seg : StageSeg) : Prop :=
  CoreShape V.geom seg.core ∧ (seg.closes.headD IncV.ozk0).groupVecs.length = p.gX

/-- **IN-C'S TRANSCRIPT CONTRACT ON J'S RUN.** For an IN-C verifier with W16R2's schedule contract `RtInc` (its `M`
field, its three openings accepting only when `PcsOk` holds, its geometry and claim counts; built at L29's verifier
by `rcIncAt`): whenever J's IN-C (`jIncVerify`) accepts a segment of the decoder's shape, the transcript moved by
exactly the steps of `jIncPart p` on the data read off the segment, which have the profile's counts and fit `Lq`. -/
theorem jInc_ops (H : HIn → Dig) (V : IncV) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (p : ZK60.ProtocolClassify.RtPart)
    (Gs : StageGeom) (I : ZK60.ProtocolClassify.RtInc Lq (fun _ : Unit => V) (fun _ => Gs) p) (cx0 : IncCtx)
    (epRoot : Dig) (seg : StageSeg) (t : Tr) (ios : List (Lane × TermClaim)) (oc : List Block.ZClaim) (t' : Tr)
    (hsh : JIncShaped V p seg) (h : jIncVerify H V epRoot seg t = .ok ((ios, oc), t')) :
    t' = runOps H t (ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData V cx0 seg)))
      ∧ ZK60.ProtocolClassify.RtPartOk Lq (jIncPart p) (jIncData V cx0 seg) := by
  obtain ⟨-, -, recs, accJ, accW, t4, t5, t6, t7, hW, -, -, -, -, -, -, -, h5, -, h6, -, h7, -, h8, -⟩ :=
    jIncVerify_ok H V epRoot seg t ios oc t' h
  have hs : V.slots H seg.core (jIncFrame H V t) = .ok (recs, accW, t4) := hW
  have hd1 : ∀ cx i, i < seg.core.slots.length → 1 ≤ (Block.slotShape (V.bp cx) i).2.2 :=
    fun cx i hi => (I.hgeomL () cx i (lt_of_lt_of_eq hi hsh.1.1)).1
  have ht4 := ZK60.ProtocolClassify.rt_incSlots_tr H V seg.core (jIncFrame H V t) recs accW t4 hs hd1 cx0
  obtain ⟨hcA, hcH, hcI, -⟩ := I.hcnt () H seg.core (jIncFrame H V t) recs accW t4 hs hsh.1.1
  have hPm : V.maskVerify = maskField I.tag p.S := I.hPm ()
  rw [hPm] at h5
  obtain ⟨etail, hfit⟩ := ZK60.ProtocolClassify.rt_tail Lq hL20 H I.tag p.S seg.core.maskRoot _ seg.core.maskOpen
    I.pA I.pH I.pX () () () seg.core.aRoot seg.core.hRoot epRoot accW.claims.a
    (accW.claims.h ++ [V.lay.logupSumClaim]) accW.claims.inp seg.core.aOpen seg.core.hOpen
    (seg.closes.headD IncV.ozk0) I.nA I.nH I.nIn hcA hcH hcI t4 t5 t6 t7 t' h5 h6 h7 h8
  rw [I.hwA, I.hmA, I.hwH, I.hmH, I.hwX, I.hmX] at etail hfit
  obtain ⟨hl, hq, hf⟩ := ZK60.ProtocolClassify.rt_stagePre Lq hL20 (V.bp cx0) seg.core (incHeadDraws V.pub)
    (jIncFrameOps V) hsh.1 (I.hgt ()) (fun j hj => (I.hgeomL () cx0 j hj).2) (jIncFrameOps_fit V Lq hL20)
  have hpre : t4 = runOps H t (jIncData V cx0 seg).pre := by
    rw [ht4, jIncFrame_ops, ← runOps_append]
    rfl
  have hp1 : 12 + incHeadDraws V.pub + ZK60.Exec.Link.shapeLen (V.bp cx0) 0 (V.bp cx0).geom.slots = p.pre :=
    I.hpre () cx0
  have hp2 : incHeadDraws V.pub + ZK60.Exec.Link.shapeSq (V.bp cx0) 0 (V.bp cx0).geom.slots = p.preSq := I.hpsq () cx0
  have hlen : (jIncData V cx0 seg).pre.length = (jIncPart p).pre := by
    show (jIncFrameOps V ++ (StageFS.stageRootOps (V.bp cx0) seg.core (incHeadDraws V.pub)
      ++ Block.fullOps (V.bp cx0) 0 seg.core.slots)).length = p.pre - 3
    rw [hl]
    simp only [jIncFrameOps, List.length_cons, List.length_nil]
    omega
  have hsq : ZK60.Exec.Link.sqN (jIncData V cx0 seg).pre = (jIncPart p).preSq := by
    show ZK60.Exec.Link.sqN (jIncFrameOps V ++ (StageFS.stageRootOps (V.bp cx0) seg.core (incHeadDraws V.pub)
      ++ Block.fullOps (V.bp cx0) 0 seg.core.slots)) = p.preSq
    rw [hq, jIncFrameOps_sq]
    omega
  exact ZK60.ProtocolClassify.rt_part_of Lq H t t4 t' (jIncPart p) (jIncData V cx0 seg) hpre hlen hsq hf
    (hsh.1.2.2.2.2.2.2.2.1.trans (I.hgA ())) (hsh.1.2.2.2.2.2.2.2.2.1.trans (I.hgH ())) hsh.2 etail hfit

end InC

/-! ## 6. J's run schedule `JRt`, built -/

section Sched

variable {L : ℕ} {SrcC Bytes Blk WideClaims JointProof : Type}

/-- **A decoded IN-C segment**: a stage segment of the decoder's shape (`JIncShaped`). The decoder `decode_joint_in`
(`compact_wire/joint.rs:106-111`) is abstract in J1; its shape guarantee is carried by this type. -/
def JInSeg (V : IncV) (p : ZK60.ProtocolClassify.RtPart) : Type := { seg : StageSeg // JIncShaped V p seg }

/-- **J's stages on decoded segments**: IN-C (`jIncVerify`) and OUT-C (`jOutcVerify`), as `jStageSteps`. -/
def jStageStepsS (H : HIn → Dig) (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (epRoot : Dig) (Vo : OutcV) :
    StageSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof) where
  inC seg t := match jIncVerify H Vi epRoot seg.1 t with
    | .ok ((ios, oc), t') => some (t', ios, oc, none)
    | .error _ => none
  outC seg t := match jOutcVerify H Vo seg t with
    | .ok ((ios, ic), t') => some (t', ios, ic)
    | .error _ => none

/-- An accepted IN-C step of `jStageStepsS` is an accepted `jIncVerify`. -/
theorem jStageStepsS_inC {H : HIn → Dig} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {epRoot : Dig} {Vo : OutcV}
    {seg : JInSeg Vi p} {t t' : Tr} {recs : List (Lane × TermClaim)} {pend : List Block.ZClaim} {br : Option Dig}
    (h : (jStageStepsS (SrcC := SrcC) (Bytes := Bytes) (Blk := Blk) (WideClaims := WideClaims)
      (JointProof := JointProof) H Vi p epRoot Vo).inC seg t = some (t', recs, pend, br)) :
    jIncVerify H Vi epRoot seg.1 t = .ok ((recs, pend), t') ∧ br = none := by
  simp only [jStageStepsS] at h
  split at h
  · rename_i ios oc t'' hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hv, rfl⟩
  · cases h

/-- **J's run schedule at the installed instance** (`JRt`, W16R2's `RtRun` for J): the run header `clsHdrOf hw s`
(the common entry's transcript, `hE`), `bind_root` (`jBindRootC`, `hRb`), IN-C's operations (`jInc_ops` with W16R2's
IN-C contract `I`), the `pb-run-*` absorbs (`jStageAbsC`, `hRs`). -/
def jRtInst {Hdr : Type} (key : Option Dig) (domain : List UInt8) (hw : Hdr → ZK60.ProtocolClassify.ClsHdrW)
    (s : ZK60.ProtocolClassify.ClsStmt Hdr)
    (hhf : 64 + ((hw s.hdr).shape.length + (hw s.hdr).params.length + (hw s.hdr).chunk.length + 84) ≤ L)
    (hL20 : 2 ^ 20 ≤ L) (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (Gs : StageGeom)
    (I : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => Gs) p) (cx0 : IncCtx) (epRoot : Dig)
    (Vo : OutcV) (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G)) :
    JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) where
  hdr := ZK60.ProtocolClassify.clsHdrOf hw s
  hstart G tr0 h := by
    exact jHdr_start domain key hw s (liftH G) tr0 (congrArg some (hE G tr0 h)).symm
  hhdrFit := jHdr_fit hw s L hhf
  stmtD := stmtD
  hbind G b root t := by
    rw [hRb G]
    exact jBindRootC_ops (liftH G) (stmtD G) b root t
  inOps seg := ZK60.Exec.Link.stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1))
  inLen := (jIncPart p).len
  hin G seg t t' recs pend br h := by
    obtain ⟨hv, -⟩ := jStageStepsS_inC h
    obtain ⟨e, hok⟩ := jInc_ops (liftH G) Vi L hL20 p Gs I cx0 epRoot seg.1 t recs pend t' seg.2 hv
    obtain ⟨h1, -, hA, hH, hX, hfit⟩ := hok
    exact ⟨e, ZK60.ProtocolClassify.rtPartStps_length _ _ h1 hA hH hX, hfit⟩
  bdig := bdig
  hstage G k t := by
    rw [hRs G]
    exact jStageAbsC_ops (liftH G) (bdig G) k t

end Sched

/-! ## 7. The stages' IO half at the installed instance -/

section StIO

variable {SrcC Bytes Blk WideClaims JointProof : Type}
variable {K : Type} [Field K] [Algebra GF K]

/-- **Milestone 3's IO half (`jrun_stages_io`) at the installed instance**: with J's stages on decoded segments
(`jStageStepsS`), on every trace of an accepted run with a true census, W16R2's IN-C slot phase accepts on J's IN-C
frame with every `B_in` claim true of plane `0`, and W16R2's OUT-C slot phase accepts on J's OUT-C frame with every
`B_out` claim true of plane `26`. -/
theorem jrun_stages_io_S (U : K) (hU : U ^ 2 = algebraMap GF K 7) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (H : HIn → Dig) (Vi : IncV) (p : ZK60.ProtocolClassify.RtPart) (epRoot : Dig) (Vo : OutcV)
    {E : Entry (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : RunSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {B : BlockSteps (jSig SrcC Bytes (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}
    {JT : ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof} {l : ℕ} {segs : List Bytes}
    (T : ZK60.J.RunTrace E R B (jStageStepsS H Vi p epRoot Vo) BT JT l segs) (hc : CensusTrue U ev X T.c) :
    (∃ accW : Acc, (∃ recs t4, stSlotsLoop H (Vi.bp (incCtx Vi.pub (Vi.headCh H T.inSeg.1.core
        (jIncFrame H Vi (R.bindRoot (R.state T.tr0) T.root T.tr0))).1)) (incElog Vi.pub Vi.geo.bLogN) Fp2.zero Fp2.zero
        Fp2.zero [] 0 T.inSeg.1.core.slots {} (Vi.slotT H T.inSeg.1.core (jIncFrame H Vi (R.bindRoot (R.state T.tr0)
        T.root T.tr0))) = .ok (recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.out, ioSem U ev X 0 c = c.value.toK U)
    ∧ (∃ accW : Acc, (∃ ch recs t4, StageFS.stageSlots H Vo.bp 2 OutcV.bga T.outSeg.core
        (Vo.frame H (T.st ZK60.J.blocks).1) = .ok (ch, recs, accW, t4))
      ∧ ∀ c ∈ accW.claims.inp, ioSem U ev X (ZK60.J.sites - 1) c = c.value.toK U) := by
  obtain ⟨-, -, ⟨ti, hti, hmi⟩, ⟨tO, hto, hmo⟩, -⟩ := T.census_spec
  constructor
  · have h := T.hinC
    simp only [jStageStepsS] at h
    cases hv : jIncVerify H Vi epRoot T.inSeg.1 (R.bindRoot (R.state T.tr0) T.root T.tr0) with
    | error e => rw [hv] at h; cases h
    | ok r =>
      obtain ⟨⟨ios, oc⟩, t'⟩ := r
      rw [hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      rw [hti, T.hpending] at hv
      exact jInc_io U hU ev X H Vi epRoot T.inSeg.1 _ T.tr1 ti hv (hc _ hmi)
  · have h := T.houtC
    simp only [jStageStepsS] at h
    cases hv : jOutcVerify H Vo T.outSeg (T.st ZK60.J.blocks).1 with
    | error e => rw [hv] at h; cases h
    | ok r =>
      obtain ⟨⟨ios, ic⟩, t'⟩ := r
      rw [hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [hto, T.hic] at hv
      exact jOutc_io U hU ev X H Vo T.outSeg _ T.tr2 tO hv (hc _ hmo)

end StIO

/-! ## 8. The blocks' fit (`hfitB`) -/

section Fit

/-- An absorb of a label of at most 64 bytes and at most `2^19` data bytes fits `L ≥ 2^20`. -/
theorem jop_fit {l x : List UInt8} {L : ℕ} (hL : 2 ^ 20 ≤ L) (hl : l.length ≤ 64) (hx : x.length ≤ 2 ^ 19) :
    (Op.absorb l x).len ≤ L := by
  simp only [Op.len]
  omega

theorem jsq_fit {L : ℕ} (hL : 2 ^ 20 ≤ L) : Op.squeeze.len ≤ L := by
  simp only [Op.len]
  omega

theorem jdig_len (d : Dig) : d.toList.length ≤ 2 ^ 19 := by
  rw [List.Vector.toList_length]
  norm_num

theorem jle64_len (v : UInt64) : (le64 v).length ≤ 2 ^ 19 := by
  rw [length_le64]
  norm_num

/-- **J's root operations fit** (`absorb_source(A)`, `M`, the three challenges, `absorb_source(H)`). -/
theorem jRootOps_fit (sA sH : SrcShape) (core : Core) (L : ℕ) (hL : 2 ^ 20 ≤ L) :
    ∀ op ∈ jRootOps sA sH core, op.len ≤ L := by
  intro op hop
  simp only [jRootOps, jRootOpsA, jRootOpsH, srcOps, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact jsq_fit hL
    | exact jop_fit hL (by decide) (jdig_len _)
    | exact jop_fit hL (by decide) (jle64_len _)

/-- **The block tower's operations fit** when its value lists have at most `2^15` entries. -/
theorem jTowerOps_fit (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) (L : ℕ) (hL : 2 ^ 20 ≤ L)
    (hva : va.length ≤ 2 ^ 15) (hvh : vh.length ≤ 2 ^ 15) : ∀ op ∈ jTowerOps aRoot hRoot va vh term, op.len ≤ L := by
  have hba : (va.flatMap Fp2.toBytes).length ≤ 2 ^ 19 := by
    rw [ZK60.Exec.Link.flatMap_toBytes_len]
    omega
  have hbh : (vh.flatMap Fp2.toBytes).length ≤ 2 ^ 19 := by
    rw [ZK60.Exec.Link.flatMap_toBytes_len]
    omega
  intro op hop
  simp only [jTowerOps, List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | h | rfl | rfl
  · exact jop_fit hL (by decide +kernel) (jdig_len _)
  · exact jop_fit hL (by decide +kernel) (jdig_len _)
  · exact jop_fit hL (by decide +kernel) hba
  · exact jop_fit hL (by decide +kernel) hbh
  · rw [(List.mem_replicate.mp h).2]
    exact jsq_fit hL
  · exact jop_fit hL (by decide +kernel) (jdig_len _)
  · exact jop_fit hL (by decide +kernel) (jle64_len _)

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **A block stage's operations fit `L ≥ 2^20`**: given the frame's shape (the decoder's), the slots' byte bounds,
`M`'s vector length and the claim counts (at most `2^15` values to the tower). -/
theorem jBlkOps_fit (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (mS : ℕ → ℕ) {R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)} {segs : List Bytes}
    {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') (L : ℕ)
    (hL : 2 ^ 20 ≤ L) (hsh : CoreShape (J k).P.geom Bk.fr.1)
    (hgt : (J k).P.geom.slots.length = (J k).P.geom.terms.length)
    (hgeomL : ∀ i, i < (J k).P.geom.slots.length → 56 + 16 * ((slotShape (J k).P i).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms (J k).P i ≤ L)
    (hmv : (J k).P.geom.maskVec ≤ 2 ^ 15) (hca : Bk.acc.claims.a.length ≤ 2 ^ 15)
    (hch : Bk.acc.claims.h.length + 1 ≤ 2 ^ 15) :
    ∀ op ∈ jBlkOps H J tags cfg first mS Bk, op.len ≤ L := by
  obtain ⟨hva, hvh⟩ := blockRun_sc H J tags cfg first R segs binding k tr c tr' c' Bk
  intro op hop
  simp only [jBlkOps, List.mem_append] at hop
  rcases hop with ((h1 | h2) | h3) | h4
  · exact jRootOps_fit _ _ _ L hL op h1
  · exact ZK60.Exec.Link.slots_fit (J k).P ([], Bk.fr.1) L (by omega) (by simp) hsh hgt hgeomL op
      (List.mem_append_right _ h2)
  · exact ZK60.Exec.Link.mStps_fit (mS k) _ (by rw [hsh.2.2.1]; exact hmv) (by rw [hsh.2.2.2.1]; exact hmv) L hL
      op h3
  · refine jTowerOps_fit _ _ _ _ _ L hL ?_ ?_ op h4
    · rw [hva, List.length_map]
      exact hca
    · rw [hvh, List.length_append, List.length_map, List.length_singleton]
      exact hch

/-- The frame decoder's core has the geometry's shape. -/
theorem jDecFrame_core (P : ℕ → BlockParams) (lim mLim : ℕ → Except String ℕ)
    (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (hgt : ∀ k, (P k).geom.slots.length = (P k).geom.terms.length) (hnl : ∀ k, NoLegacy (P k).geom)
    (k : ℕ) (raw : List UInt8) (b p : Dig) (fr : Core × Option (List UInt8)) (fin : Dig)
    (h : jDecFrame (fun k => (P k).geom) lim mLim expand maxTower k raw b p = some (fr, fin)) :
    CoreShape (P k).geom fr.1 := by
  unfold jDecFrame at h
  split at h
  · rename_i f e hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (jDecode_spec (hgt k) (hnl k) hd).2.1
  · cases h

end Fit

section FitInst

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

/-- The private-table counts of J's installed blocks (`aCntW16Shield`, `hCntW16Shield`). -/
def jCntA (_ s : ℕ) : ℕ := ZK60.Exec.Link.aCntW16Shield.getD s 0
def jCntH (_ s : ℕ) : ℕ := ZK60.Exec.Link.hCntW16Shield.getD s 0

theorem shieldSlots_deg_le : ∀ x ∈ ZK60.Exec.Block.W16R2.shieldSlots, x.2.2 ≤ 64 := by decide
theorem shieldTerms_le : ∀ x ∈ ZK60.Exec.Block.W16R2.shieldTerms, x ≤ 64 := by decide

theorem jPk_maskVec (k : ℕ) : (jPk tag ioIn ioOut checkOpening Rp k).geom.maskVec ≤ 2 ^ 15 := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  rw [e]
  show ZK60.Exec.Block.W16R2.maskVec ≤ 2 ^ 15
  decide

/-- The slots' byte bounds at J's installed parameters (degrees and terminal counts at most 64). -/
theorem jPk_geomL (L : ℕ) (hL : 2 ^ 20 ≤ L) (k i : ℕ) (hi : i < (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.length) :
    56 + 16 * ((slotShape (jPk tag ioIn ioOut checkOpening Rp k) i).2.2 + 1) ≤ L
      ∧ 55 + 16 * slotTerms (jPk tag ioIn ioOut checkOpening Rp k) i ≤ L := by
  have hs := jPk_slots tag ioIn ioOut checkOpening Rp k
  have ht := jPk_terms tag ioIn ioOut checkOpening Rp k
  have hgt := jPk_hgt tag ioIn ioOut checkOpening Rp k
  have hit : i < (jPk tag ioIn ioOut checkOpening Rp k).geom.terms.length := by rw [← hgt]; exact hi
  rw [hs] at hi
  rw [ht] at hit
  have h1 : ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) ∈ ZK60.Exec.Block.W16R2.shieldSlots := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h2 : ZK60.Exec.Block.W16R2.shieldTerms.getD i 0 ∈ ZK60.Exec.Block.W16R2.shieldTerms := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hit, Option.getD_some]
    exact List.getElem_mem hit
  have d1 := shieldSlots_deg_le _ h1
  have d2 := shieldTerms_le _ h2
  have e1 : slotShape (jPk tag ioIn ioOut checkOpening Rp k) i = ZK60.Exec.Block.W16R2.shieldSlots.getD i (0, 0, 0) := by
    show (jPk tag ioIn ioOut checkOpening Rp k).geom.slots.getD i (0, 0, 0) = _
    rw [hs]
  have e2 : slotTerms (jPk tag ioIn ioOut checkOpening Rp k) i = ZK60.Exec.Block.W16R2.shieldTerms.getD i 0 := by
    show (jPk tag ioIn ioOut checkOpening Rp k).geom.terms.getD i 0 = _
    rw [ht]
  rw [e1, e2]
  constructor <;> omega

variable {L : ℕ} {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **J's installed per-block parameters**: J6's `jParamsV2` at J's installed block parameters `jPk` (block `k`'s
source-claim checks `srcEval k`; the tags, `K_OPEN`, the NTT size and the first rung (D89) as parameters). -/
noncomputable def jInstJ (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP) (k : ℕ) : JParams SrcC FP :=
  jParamsV2 (jPk tag ioIn ioOut checkOpening Rp k) (srcEval k) tags kOpen nttLog first

/-- **`hfitB` at J's installed instance**: with the run's frame decoder `jDecFrame` (`hRd`) and J's installed block
parameters, every operation of every accepted block stage fits `L ≥ 2^20`. -/
theorem jinst_hfitB (hL : 2 ^ 20 ≤ L)
    (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
    (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)
    (lim mLim : ℕ → Except String ℕ) (expand : Dig → List UInt8 → Except String (List UInt8)) (maxTower : ℕ)
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) InSeg OutSeg Blk WideClaims JointProof))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (G : QB L → Dig) {segs : List (List UInt8)} {binding : Dig} {k : ℕ} {tr : Tr} {c : Census} {tr' : Tr} {c' : Census}
    (Bk : BlockRun (R G) (jBlockSteps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
      (jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first) segs binding k tr c tr' c')
    (mS : ℕ → ℕ) :
    ∀ op ∈ jBlkOps (liftH G) (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags
      (jCfgV2 kOpen nttLog) first mS Bk, op.len ≤ L := by
  have hdec := Bk.hdec
  rw [hRd G] at hdec
  have hsh := jDecFrame_core (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
    (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k _ _ _ _ _ hdec
  obtain ⟨-, rs, accW, hW, ha, hh⟩ := blockRun_slots (liftH G) _ tags (jCfgV2 kOpen nttLog) first (R G) segs binding k
    tr c tr' c' Bk
  have hca := slotsLoop_claims (liftH G) (jPk tag ioIn ioOut checkOpening Rp k) _ _ _ .a (jCntA k)
    (fun s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h) Bk.fr.1.slots [] 0 {} Bk.tH rs
    accW Bk.tS hW
  have hch := slotsLoop_claims (liftH G) (jPk tag ioIn ioOut checkOpening Rp k) _ _ _ .h (jCntH k)
    (fun s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h) Bk.fr.1.slots [] 0 {} Bk.tH rs
    accW Bk.tS hW
  simp only [Claims4.get] at hca hch
  have hsl : Bk.fr.1.slots.length = 23 := by
    rw [hsh.1, jPk_slots]
    rfl
  have hsA : sumFrom (jCntA k) 0 23 = 111 := ZK60.Exec.Link.cnt_sums_w16_shield.1
  have hsH : sumFrom (jCntH k) 0 23 + 1 = 45 := ZK60.Exec.Link.cnt_sums_w16_shield.2
  rw [hsl, hsA] at hca
  rw [hsl] at hch
  refine jBlkOps_fit (liftH G) _ tags (jCfgV2 kOpen nttLog) first mS Bk L hL hsh
    (jPk_hgt tag ioIn ioOut checkOpening Rp k) (jPk_geomL tag ioIn ioOut checkOpening Rp L hL k)
    (jPk_maskVec tag ioIn ioOut checkOpening Rp k) ?_ ?_
  · rw [ha, hca]
    simp
  · rw [hh, hch]
    simp
    omega

end FitInst

/-! ## 9. Run soundness at the installed instance -/

section RunInst

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **RUN SOUNDNESS AT J'S INSTALLED INSTANCE** (D63 lane J7, milestone 4): `jrun_knowledge_rt` with the run schedule
`JRt` BUILT (`jRtInst`: the common entry's header, `bind_root`, IN-C's operations by W16R2's IN-C contract `I` on
decoded segments, the `pb-run-*` absorbs), `M`'s field (`maskField tag 23`), the slots' degrees, the private-table
counts (`aCntW16Shield`, `hCntW16Shield`) and the frame decoder's shape (J6's `jDecode`) DISCHARGED at J's installed
block parameters (`jPk`), and the blocks' fit (`jinst_hfitB`). What stays explicit: the replay `hRp` (D89), `hcsIO`
(D89), the stage terms `hIn`/`hOut`, J's opening `hJ` and J6's per-block events (the first rung, the later rungs'
lift); the statement's header fit `hhf`, the instance's component equations (`hE`, `hRb`, `hRs`, `hRd`) and W16R2's
IN-C contract `I` are inputs.
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_inst (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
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
    (stmtD : (QB L → Dig) → Dig → Dig) (bdig : (QB L → Dig) → ℕ → Dig)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (hE : ∀ G tr0, (E G).transcript = some tr0 → tr0 = ZK60.ProtocolClassify.clsStart domain key hw (liftH G) s)
    (hRb : ∀ G, (R G).bindRoot = jBindRootC (liftH G) (stmtD G))
    (hRs : ∀ G, (R G).absorbStage = jStageAbsC (liftH G) (bdig G))
    (hRd : ∀ G, (R G).decodeFrame = jDecFrame (fun k => (jPk tag ioIn ioOut checkOpening Rp k).geom) lim mLim expand
      maxTower)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay)
    (hjp : ∀ k, (bi k).jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k)
    (hhl : ∀ k, (bi k).hdrLen = (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs).hdrLen
      (jBlkLen (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) (fun _ => 23) jCntA jCntH) k)
    -- the replay (D89)
    (hRp : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first l segs
        G) k (hk : k < ZK60.J.blocks),
      Replays (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) (fun _ => 23)
        (bi k).A G T k hk)
    -- extraction stability (D89)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G → ∀ k < ZK60.J.blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < ZK60.J.blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < ZK60.J.blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < ZK60.J.blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < ZK60.J.blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < ZK60.J.blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < ZK60.J.blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining (slots 21 and 22): the blocks' common reading of J's planes, the IO slots' event
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < ZK60.J.blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G)
        (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
        JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G)
          (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first))
          (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags (jCfgV2 kOpen nttLog) first)
          JT l segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < ZK60.J.blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range ZK60.J.blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range ZK60.J.blocks, εio k :=
  jrun_knowledge_rt U hU key domain hs hL E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first) tags (jCfgV2 kOpen nttLog) first
    (fun _ => ⟨rfl, rfl, rfl⟩) l segs
    (jRtInst key domain hw s hhf hL20 Vi p Gs I cx0 epRoot Vo stmtD bdig E R hE hRb hRs) (fun _ => tag) (fun _ => 23)
    jCntA jCntH (le_trans (by norm_num) hL20)
    (fun k => jPk_hPm tag ioIn ioOut checkOpening Rp k)
    (fun k i hi => jPk_hgeom tag ioIn ioOut checkOpening Rp k i hi)
    (fun k s hist dr df h => jPk_hdefA tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun k s hist dr df h => jPk_hdefH tag ioIn ioOut checkOpening Rp k s hist dr df h)
    (fun G k raw b p' fr fin h => by
      rw [hRd G] at h
      exact jDecFrame_shape (jPk tag ioIn ioOut checkOpening Rp) lim mLim expand maxTower
        (jPk_hgt tag ioIn ioOut checkOpening Rp) (jPk_noLegacy tag ioIn ioOut checkOpening Rp) k raw b p' fr fin h)
    (fun G T j hj => jinst_hfitB tag ioIn ioOut checkOpening Rp hL20 srcEval tags kOpen nttLog first lim mLim expand
      maxTower R hRd G (T.blk j hj) (fun _ => 23))
    ev X fams hF hW h24 bi hjp hhl hRp hcsIO InSat OutSat εJ εIn εOut εfirst εlater εM εsc εrel εlk hJ hIn hOut
    hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunInst

end ZK60.J.Run
