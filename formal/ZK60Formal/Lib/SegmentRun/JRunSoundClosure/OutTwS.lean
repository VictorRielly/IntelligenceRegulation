/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **OUT-C's stage prover at S by queries, its padded twin, and `hoff` at `nX = 56`**.

OUT-C's stage prover (`sOutRep`) is `Stages.RunPvO.jcsRepO` with the verifier's oracle-reading components asked, as S's
run record reads them: the prefix of `SBX.inPreD` (header, position tag, IN-C decoder, `bind_root`, IN-C's operations),
the block loop `RepOC.jcLoopOC` through `nb` blocks, then the position tag and OUT-C's decoder; its output is the
operations through the blocks and OUT-C's part steps on the decoded datum (`[]` where a segment or a decode is missing).

The twin (`sOutRepT`) asks the same queries while their operations stay PADDABLE to OUT-C's profile header `(hl, hq)`
(`Pad`: at most `hl` operations once the missing squeezes are added, at most `hq` squeezes, every operation within `L`
bytes) and stops otherwise; it always outputs `fin a ++ part` (`outT`): the asked operations `a` padded to exactly `hl`
operations and `hq` squeezes, then OUT-C's part steps on a datum of the part's shape (the decoded one when shaped, else
the constructed `RepTwI.padD`). So its output always runs OUT-C's one-part profile `ProfI.jsoPfI hl hq pO`:

* `Pad`, `padH`, `fin`, `fin_length`, `fin_sq`, `fin_fit`, `fin_exact`, **`pad_pfx`** (paddable is prefix-closed),
  `pad_shape`, `tower_shape` (the tower's operations are paddable whatever the terminal transcript);
* `okIn` (IN-C's decoded segment kept when shaped and paddable), `selD`, `outT`, `sOutRep`, **`sOutRepT`**;
* **`sOutRepT_out`**: the twin's output is `outT a dd` with `hdr <+: a`, `Pad a` and `dd` of the part's shape;
* **`outT_items`**: the items of OUT-C's profile transcript on `outT a dd` are those of `outT a dd` (`ProfI.jso_rtTr_I`);
* **`sOutRepT_trp`**: the twin's log is `PosC (2·nb + 4)` at every `W` its output begins (`PosCh` triples: the fresh
  transcript and the header on chain, the position tag's two peeks, the decoders asking no link, IN-C's operations on
  chain, the loop's `2·nb` from `hloop`, the final position tag's two);
* **`sOutRepT_hoff`** (any kind at OUT-C's profile on the code's chain): `hoff` at `2·nb + 4` via `PosCh.hoff_of_posC`;
* generic padding of the guarded block and loop: `gBlk_out`, **`gBlk_pad`**, **`gLoop_pad`**;
* at S's objects: `blkS` (`SBHBr.blkRepS`'s block computation), **`sOutRepS`** (S's header, statement digest,
  `Tr.state`, `posOC`, `decOS`, `decFrameOCA lrV2OC`, `decOutS`, S's OUT-C verifier `(cfg.pubAt s).output`, `26`
  blocks), `f1S`, `f2S` (the paddability flags), **`sOutRepTS`** (`GLoopS.gLoopS`'s guarded blocks `GBlkS.gBlkS`),
  **`sOutRepTS_hoff`**: for every kind at OUT-C's profile `jsoPfI hl hq pO` on the code's chain, `nX = 56`.

Named premises: `hP0` (S's header is paddable to `(hl, hq)`: a public count fact of the profile), `hps` (the part's
`preSq ≤ pre`: a fact of the profile), `hs`, `hL` (domain facts), `hC` (the kind's chain encoding is the code's), `hL20`.
None carries a conclusion. The constant is unchanged: `nX_OUT = 56` as `FixNXS.fixNX_le` assumes.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one empty absorb is paddable to `(3, 1)` at `L = 64` and `fin` gives `3`
operations with `1` squeeze; failure control: it is not paddable to `(1, 1)` (the squeeze would not fit).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.GLoopS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyFrS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.HdrSq
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.ProtocolClassify ZK60.B6b.TowerExec
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OffAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI (kr_items)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (padD padD_ok sqN_replicate_sq sqN_replicate_ab opTrace_fst twRun_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoRdI jso_rtTr_I jso_part_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh (PosC TrpC trpC_ret trpC_mono trpC_bind AtW atW_mono jcNewOC_trpC
  jOpsOC_trpC' count_trpC hoff_of_posC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (gBlk gBlk_unfold trpC_pin opsN_trpC pfx_drop gBlkS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (gStep gLoop gLoop_mono trpC_ldec gLoopS gLoopS_trp)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdrSq (jcSq_tower)

/-! ## 1. Paddable operation lists -/

section Pad

variable (hl hq L : ℕ)

/-- **Paddable to `(hl, hq)`**: adding the missing squeezes keeps at most `hl` operations, at most `hq` squeezes, every
operation within `L` bytes. -/
def Pad (a : List Op) : Prop := a.length + (hq - sqN a) ≤ hl ∧ sqN a ≤ hq ∧ ∀ op ∈ a, op.len ≤ L

/-- The padding: the missing squeezes, then empty absorbs. -/
def padH (a : List Op) : List Op :=
  List.replicate (hq - sqN a) Op.squeeze ++ List.replicate (hl - a.length - (hq - sqN a)) (Op.absorb [] [])

/-- An operation list padded to `(hl, hq)`. -/
def fin (a : List Op) : List Op := a ++ padH hl hq a

variable {hl hq L}

theorem fin_length {a : List Op} (h : Pad hl hq L a) : (fin hl hq a).length = hl := by
  obtain ⟨h1, -, -⟩ := h
  simp only [fin, padH, List.length_append, List.length_replicate]
  omega

theorem fin_sq {a : List Op} (h : Pad hl hq L a) : sqN (fin hl hq a) = hq := by
  obtain ⟨-, h2, -⟩ := h
  simp only [fin, padH, sqN_append, sqN_replicate_sq, sqN_replicate_ab]
  omega

theorem fin_fit (hL : 64 ≤ L) {a : List Op} (h : Pad hl hq L a) : ∀ op ∈ fin hl hq a, op.len ≤ L := by
  intro op hop
  simp only [fin, padH, List.mem_append, List.mem_replicate] at hop
  rcases hop with hop | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact h.2.2 op hop
  · simp only [Op.len]
    omega
  · simp only [Op.len, List.length_nil]
    omega

theorem fin_exact {a : List Op} (h1 : a.length = hl) (h2 : sqN a = hq) : fin hl hq a = a := by
  simp [fin, padH, h1, h2]

theorem sqN_le_length : ∀ a : List Op, sqN a ≤ a.length
  | [] => le_rfl
  | .absorb _ _ :: a => by
    have := sqN_le_length a
    simp only [sqN, List.length_cons]
    omega
  | .squeeze :: a => by
    have := sqN_le_length a
    simp only [sqN, List.length_cons]
    omega

/-- **Paddable is prefix-closed.** -/
theorem pad_pfx {a b : List Op} (hab : a <+: b) (h : Pad hl hq L b) : Pad hl hq L a := by
  obtain ⟨c, rfl⟩ := hab
  obtain ⟨h1, h2, h3⟩ := h
  have hc := sqN_le_length c
  rw [List.length_append, sqN_append] at h1
  rw [sqN_append] at h2
  exact ⟨by omega, by omega, fun op hop => h3 op (List.mem_append_left _ hop)⟩

/-- Paddable depends only on the count, the squeezes and the operations' byte lengths. -/
theorem pad_shape {a b : List Op} (hlen : a.length = b.length) (hsq : sqN a = sqN b)
    (hfit : ∀ op ∈ b, ∃ op' ∈ a, op'.len = op.len) (h : Pad hl hq L a) : Pad hl hq L b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← hlen, ← hsq]; exact h1, by rw [← hsq]; exact h2, fun op hop => ?_⟩
  obtain ⟨op', hop', he⟩ := hfit op hop
  rw [← he]
  exact h3 op' hop'

/-- The tower's operations at two terminal transcripts: the same byte lengths, one by one. -/
theorem tower_mem (aR hR : Dig) (va vh : List Fp2) (t t' : Tr) :
    ∀ op ∈ jTowerOps aR hR va vh t', ∃ op' ∈ jTowerOps aR hR va vh t, op'.len = op.len := by
  intro op hop
  simp only [jTowerOps, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with (h | h) | h | h
  · exact ⟨op, by simp only [jTowerOps, List.mem_append]; exact Or.inl (Or.inl (by simpa using h)), rfl⟩
  · exact ⟨op, by simp only [jTowerOps, List.mem_append]; exact Or.inl (Or.inr h), rfl⟩
  · refine ⟨.absorb (ascii "b6b-checked-tower-terminal") t.state.toList, by simp [jTowerOps], ?_⟩
    subst h
    simp only [Op.len, List.Vector.toList_length]
  · refine ⟨.absorb (ascii "b6b-checked-tower-draws") (le64 t.counter), by simp [jTowerOps], ?_⟩
    subst h
    simp only [Op.len, length_le64]

/-- **The tower's operations are paddable whatever the terminal transcript.** -/
theorem tower_shape (X : List Op) (aR hR : Dig) (va vh : List Fp2) (t t' : Tr)
    (h : Pad hl hq L (X ++ jTowerOps aR hR va vh t)) : Pad hl hq L (X ++ jTowerOps aR hR va vh t') := by
  refine pad_shape (by simp only [List.length_append, jTowerOps_length])
    (by rw [sqN_append, sqN_append, jcSq_tower, jcSq_tower]) (fun op hop => ?_) h
  rcases List.mem_append.mp hop with h1 | h1
  · exact ⟨op, List.mem_append_left _ h1, rfl⟩
  · obtain ⟨op', h2, he⟩ := tower_mem aR hR va vh t t' op h1
    exact ⟨op', List.mem_append_right _ h2, he⟩

end Pad

/-! ## 2. OUT-C's stage prover by queries and its padded twin -/

section Twin

open Classical in
/-- IN-C's decoded segment kept only when of the shape `okI` and with the operations so far paddable. -/
noncomputable def okIn {InSeg : Type} (hl hq Lp : ℕ) (hdr : List Op) (inOps : InSeg → List Op) (stmtD0 : Dig → Dig)
    (okI : InSeg → Prop) (b : Dig) (od : Option (InSeg × Dig × Dig)) : Option (InSeg × Dig × Dig) :=
  match od with
  | some d => if okI d.1 ∧ Pad hl hq Lp (hdr ++ jBindOps (stmtD0 b) d.2.1 ++ inOps d.1) then some d else none
  | none => none

open Classical in
/-- OUT-C's datum: the decoded one when of the part's shape, else the constructed padding datum. -/
noncomputable def selD {O : Type} (Lp : ℕ) (q : RtPart) (outD : O → RtData) (od : Option O) : RtData :=
  match od with
  | some o => if RtPartOk Lp q (outD o) then outD o else padD q
  | none => padD q

/-- **The twin's output**: the asked operations padded to `(hl, hq)`, then the part steps on the datum. -/
def outT (hl hq : ℕ) (q : RtPart) (a : List Op) (dd : RtData) : List Op := fin hl hq a ++ stpsOps (rtPartStps q dd)

theorem outT_pfx (hl hq : ℕ) (q : RtPart) (a : List Op) (dd : RtData) : a <+: outT hl hq q a dd :=
  ⟨padH hl hq a ++ stpsOps (rtPartStps q dd), by simp [outT, fin, List.append_assoc]⟩

variable {L : ℕ} {Bytes InSeg O : Type}
  (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
  (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart) (nb : ℕ)

/-- **OUT-C's stage prover by queries** (`jcsRepO` with the position tag and the decoders asked): the output is the
operations through the blocks and OUT-C's part steps on the decoded datum. -/
def sOutRep (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (segs : List Bytes) :
    OC (QB L) Dig (List Op) :=
  inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs [] fun t0 _ x =>
    (jcLoopOC decFC posC (st0 t0) blkOC segs x nb).bind fun y =>
      match segs[nb + 1]? with
      | none => .ret []
      | some raw => (posC y.1).bind fun p => (decOC raw (st0 t0) p).bind fun od =>
        match od with
        | none => .ret []
        | some o => .ret (y.2 ++ stpsOps (rtPartStps (jIncPart pO) (outD o)))

variable (hl hq : ℕ) (okI : InSeg → Prop)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))

/-- **The padded twin**: IN-C kept only when shaped and paddable (`okIn`), the guarded loop `GLoopS.gLoop`, then the
position tag and OUT-C's decoder; the output is always `outT` of the asked operations. -/
noncomputable def sOutRepT (segs : List Bytes) : OC (QB L) Dig (List Op) :=
  inPreD domain key hdr inOps inLen stmtD0 st0 posC
    (fun r b p => (decInC r b p).bind fun od => .ret (okIn hl hq L hdr inOps stmtD0 okI b od)) segs
    (outT hl hq (jIncPart pO) hdr (padD (jIncPart pO))) fun t0 _ x =>
    (gLoop decFC posC (st0 t0) gb segs (x, true) nb).bind fun y =>
      match segs[nb + 1]? with
      | none => .ret (outT hl hq (jIncPart pO) y.1.2 (padD (jIncPart pO)))
      | some raw => (posC y.1.1).bind fun p => (decOC raw (st0 t0) p).bind fun od =>
        .ret (outT hl hq (jIncPart pO) y.1.2 (selD L (jIncPart pO) outD od))

theorem bind_ret_log {α β : Type} (H : QB L → Dig) (c : OC (QB L) Dig α) (g : α → β) :
    ((c.bind fun a => (OC.ret (g a) : OC (QB L) Dig β)).runLog H).2 = (c.runLog H).2 := by
  rw [OC.runLog_bind]
  simp [OC.runLog]

theorem bind_ret_run {α β : Type} (H : QB L → Dig) (c : OC (QB L) Dig α) (g : α → β) :
    (c.bind fun a => (OC.ret (g a) : OC (QB L) Dig β)).run H = g (c.run H) := by
  rw [OC.run_bind]
  rfl

/-- **THE TWIN'S OUTPUT**: `outT a dd` with the header a prefix of `a`, `a` paddable and `dd` of the part's shape. -/
theorem sOutRepT_out (hL64 : 64 ≤ L) (hP0 : Pad hl hq L hdr) (hps : (jIncPart pO).preSq ≤ (jIncPart pO).pre)
    (H : QB L → Dig) (segs : List Bytes)
    (hgP : ∀ (b : Dig) (x : (Tr × List Op) × Bool), Pad hl hq L x.1.2 →
      Pad hl hq L ((gLoop decFC posC b gb segs x nb).run H).1.2) :
    ∃ a dd, hdr <+: a ∧ Pad hl hq L a ∧ RtPartOk L (jIncPart pO) dd ∧
      (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).run H
        = outT hl hq (jIncPart pO) a dd := by
  have hpd : RtPartOk L (jIncPart pO) (padD (jIncPart pO)) := padD_ok L hL64 _ hps
  have hsel : ∀ od, RtPartOk L (jIncPart pO) (selD L (jIncPart pO) outD od) := by
    intro od
    rcases od with _ | o
    · exact hpd
    · by_cases ho : RtPartOk L (jIncPart pO) (outD o)
      · simp [selD, ho]
      · simp [selD, ho, hpd]
  have hnew : (jcNewOC (L := L) domain key).run H = Tr.newKeyed (liftH H) domain key := jcNewOC_run domain key H
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH H) domain key) hdr).run H
      = runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr := jOpsOC_run H _ hdr
  set t0 := runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr with ht0
  unfold sOutRepT inPreD
  rcases h0 : segs[0]? with _ | raw0
  · refine ⟨hdr, _, List.prefix_refl _, hP0, hpd, ?_⟩
    simp only [OC.run_bind, hnew, hops0, h0, twRun_ret]
  rcases hd : (decInC raw0 (st0 t0) ((posC t0).run H)).run H with _ | d
  · refine ⟨hdr, _, List.prefix_refl _, hP0, hpd, ?_⟩
    simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, okIn]
  by_cases hok : okI d.1 ∧ Pad hl hq L (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
  · have hw : okIn hl hq L hdr inOps stmtD0 okI (st0 t0) (some d) = some d := by
      simp only [okIn]
      rw [if_pos hok]
    set x := ((jcOpsN (L := L) (2 + inLen) t0 (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)).run H,
      hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1) with hx
    have hy := gLoop_mono decFC posC (st0 t0) gb segs H (x, true) nb
    have hyP := hgP (st0 t0) (x, true) hok.2
    have hhx : hdr <+: (x, true).1.2 := by
      show hdr <+: hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1
      rw [List.append_assoc]
      exact List.prefix_append _ _
    have hhy : hdr <+: ((gLoop decFC posC (st0 t0) gb segs (x, true) nb).run H).1.2 := hhx.trans hy
    rcases h1 : segs[nb + 1]? with _ | raw
    · refine ⟨_, _, hhy, hyP, hpd, ?_⟩
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, hw, h1]
      rfl
    · refine ⟨_, _, hhy, hyP, hsel ((decOC raw (st0 t0)
        ((posC ((gLoop decFC posC (st0 t0) gb segs (x, true) nb).run H).1.1).run H)).run H), ?_⟩
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, hw, h1]
      rfl
  · have hw : okIn hl hq L hdr inOps stmtD0 okI (st0 t0) (some d) = none := by
      simp only [okIn]
      rw [if_neg hok]
    refine ⟨hdr, _, List.prefix_refl _, hP0, hpd, ?_⟩
    simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, hw]

/-- **The items of OUT-C's profile transcript on a twin output** are the output's items. -/
theorem outT_items (hL64 : 64 ≤ L) (a : List Op) (dd : RtData) (ha : Pad hl hq L a)
    (hdd : RtPartOk L (jIncPart pO) dd) (G : QB L → Dig) :
    (rtTr key domain L (jsoPfI hl hq pO) (jsoRdI L hl hq pO id) G (outT hl hq (jIncPart pO) a dd)).map Prod.fst
      = Exec.opItems 0 (outT hl hq (jIncPart pO) a dd) := by
  have hg : RtGood L (jsoPfI hl hq pO) (fin hl hq a, [dd]) :=
    ⟨fin_length ha, fin_sq ha, fin_fit hL64 ha, List.Forall₂.cons hdd List.Forall₂.nil⟩
  rw [jso_rtTr_I L hl hq pO key domain id G _ (fin hl hq a) dd [] (by simp [outT]) hg, opTrace_fst]
  simp [outT]
  rfl

end Twin

/-! ## 3. The twin's account and `hoff` -/

section Trp

variable {It Q D : Type} (C : ChainEnc It Q D) (H : Q → D) (its : List It)

/-- **Sequencing triples with the first value pinned.** -/
theorem trpC_seq {α β : Type} {n1 n2 n : ℕ} {Q1 : List (Q × D) → α → Prop} {Q2 : List (Q × D) → β → Prop}
    {P : List (Q × D)} (x : OC Q D α) (f : α → OC Q D β) (hn : n1 + n2 ≤ n) (h1 : TrpC C H its n1 Q1 P x)
    (h2 : ∀ P', Q1 P' (x.run H) → TrpC C H its n2 Q2 P' (f (x.run H))) : TrpC C H its n Q2 P (x.bind f) :=
  trpC_mono C H its hn (fun _ _ h => h) (trpC_bind C H its x f (trpC_pin C H its h1) fun P' a ha => by
    obtain ⟨hq, rfl⟩ := ha
    exact h2 P' hq)

end Trp

section TwTrp

variable {L : ℕ} {Bytes InSeg O : Type}
  (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
  (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (decOC : Bytes → Dig → Dig → OC (QB L) Dig (Option O)) (outD : O → RtData) (pO : RtPart) (nb : ℕ)
  (hl hq : ℕ) (okI : InSeg → Prop)
  (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))
  (hs : decodeLink (startMsg domain) = none) (hLd : (startMsg domain).length ≤ L)

/-- **THE TWIN'S ACCOUNT: AT MOST `2·nb + 4` COUNTED POSITIONS** at every `W` its output begins (here: equals) whose
items begin the realized items. -/
theorem sOutRepT_trp (H : QB L → Dig) (its : List (ItB L)) (W : List Op)
    (hW : Exec.opItems 0 W <+: its.map Subtype.val) (segs : List Bytes)
    (hpos : ∀ t, (posC t).Bounded 2)
    (hdecI : ∀ r b p, ∀ e ∈ ((decInC r b p).runLog H).2, (chainEncB key domain hs L hLd).ldec e.1 = none)
    (hdecO : ∀ r b p, ∀ e ∈ ((decOC r b p).runLog H).2, (chainEncB key domain hs L hLd).ldec e.1 = none)
    (hinL : ∀ x, okI x → (inOps x).length ≤ inLen)
    (hloop : ∀ (b : Dig) (x : (Tr × List Op) × Bool) (P : List (QB L × Dig)),
      AtW key domain H W P x.1.1 x.1.2.length → ((gLoop decFC posC b gb segs x nb).run H).1.2 <+: W →
      TrpC (chainEncB key domain hs L hLd) H its (2 * nb) (fun P' v => AtW key domain H W P' v.1.1 v.1.2.length) P
        (gLoop decFC posC b gb segs x nb))
    (P : List (QB L × Dig)) (hhdr : hdr <+: W)
    (ho : (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs).run H
      = W) :
    TrpC (chainEncB key domain hs L hLd) H its (2 * nb + 4) (fun _ _ => True) P
      (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb segs) := by
  have hnew : (jcNewOC (L := L) domain key).run H = Tr.newKeyed (liftH H) domain key := jcNewOC_run domain key H
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH H) domain key) hdr).run H
      = runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr := jOpsOC_run H _ hdr
  set t0 := runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr with ht0
  unfold sOutRepT inPreD at ho ⊢
  refine trpC_seq _ H its _ _ (n1 := 0) (n2 := 2 * nb + 4) (by omega)
    (jcNewOC_trpC key domain hs hLd H its W P) fun P1 hA1 => ?_
  rw [hnew] at hA1 ⊢
  refine trpC_seq _ H its _ _ (n1 := 0) (n2 := 2 * nb + 4) (by omega)
    (jOpsOC_trpC' key domain hs hLd H its W hW P1 _ 0 hA1 hdr (by rw [List.drop_zero]; exact hhdr)) fun P2 hA2 => ?_
  rw [hops0] at hA2 ⊢
  rcases h0 : segs[0]? with _ | raw0
  · exact trpC_mono _ H its (Nat.zero_le _) (fun _ _ _ => trivial) (trpC_ret (Qp := fun _ _ => True) _ H its _ trivial)
  refine trpC_seq _ H its _ _ (n1 := 2) (n2 := 2 * nb + 2) (by omega)
    (count_trpC key domain hs hLd H its 2 P2 _ (hpos t0) (Qp := fun P' _ => AtW key domain H W P' t0 (0 + hdr.length))
      (atW_mono key domain H W _ hA2)) fun P3 hA3 => ?_
  refine trpC_seq _ H its _ _ (n1 := 0) (n2 := 2 * nb + 2) (by omega)
    (trpC_ldec key domain hs hLd H its W P3 t0 _ hA3 _ (fun e he => hdecI raw0 _ _ e (by
      rw [bind_ret_log] at he
      exact he))) fun P4 hA4 => ?_
  rw [bind_ret_run]
  rcases hd : (decInC raw0 (st0 t0) ((posC t0).run H)).run H with _ | d
  · exact trpC_mono _ H its (Nat.zero_le _) (fun _ _ _ => trivial) (trpC_ret (Qp := fun _ _ => True) _ H its _ trivial)
  by_cases hok : okI d.1 ∧ Pad hl hq L (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
  · have hw : okIn hl hq L hdr inOps stmtD0 okI (st0 t0) (some d) = some d := by
      simp only [okIn]
      rw [if_pos hok]
    rw [hw]
    set ops := jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1 with hopsd
    set x := ((jcOpsN (L := L) (2 + inLen) t0 ops).run H, hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1)
      with hx
    have hfin : ((gLoop decFC posC (st0 t0) gb segs (x, true) nb).run H).1.2 <+: W := by
      rw [← ho]
      rcases h1 : segs[nb + 1]? with _ | raw
      · simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, hw, h1, bind_ret_run]
        exact outT_pfx _ _ _ _ _
      · simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, ← ht0, hd, hw, h1, bind_ret_run]
        exact outT_pfx _ _ _ _ _
    have hxW : hdr ++ ops <+: W.drop 0 := by
      rw [List.drop_zero, hopsd, ← List.append_assoc]
      exact (gLoop_mono decFC posC (st0 t0) gb segs H (x, true) nb).trans hfin
    have hn : ops.length ≤ 2 + inLen := by
      rw [hopsd, List.length_append]
      have := hinL d.1 hok.1
      simp only [jBindOps, List.length_cons, List.length_nil]
      omega
    refine trpC_seq _ H its _ _ (n1 := 0) (n2 := 2 * nb + 2) (by omega)
      (opsN_trpC key domain hs hLd H its W hW P4 t0 (0 + hdr.length) (2 + inLen) hA4 ops hn (pfx_drop hxW))
      fun P5 hA5 => ?_
    refine trpC_seq _ H its _ _ (n1 := 2 * nb) (n2 := 2) (by omega) (hloop (st0 t0) (x, true) P5 ?_ hfin)
      fun P6 hA6 => ?_
    · show AtW key domain H W P5 _ (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1).length
      rw [show (hdr ++ jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1).length = 0 + hdr.length + ops.length by
        rw [hopsd]; simp only [List.length_append]; omega]
      exact hA5
    rcases h1 : segs[nb + 1]? with _ | raw
    · exact trpC_mono _ H its (Nat.zero_le _) (fun _ _ _ => trivial) (trpC_ret (Qp := fun _ _ => True) _ H its _ trivial)
    refine trpC_seq _ H its _ _ (n1 := 2) (n2 := 0) (by omega)
      (count_trpC key domain hs hLd H its 2 P6 _ (hpos _)
        (Qp := fun P' _ => AtW key domain H W P' ((gLoop decFC posC (st0 t0) gb segs (x, true) nb).run H).1.1
          ((gLoop decFC posC (st0 t0) gb segs (x, true) nb).run H).1.2.length)
        (atW_mono key domain H W _ hA6)) fun P7 hA7 => ?_
    refine trpC_seq _ H its _ _ (n1 := 0) (n2 := 0) (by omega)
      (trpC_ldec key domain hs hLd H its W P7 _ _ hA7 _ (hdecO raw _ _)) fun P8 _ => ?_
    exact trpC_ret _ H its _ trivial
  · have hw : okIn hl hq L hdr inOps stmtD0 okI (st0 t0) (some d) = none := by
      simp only [okIn]
      rw [if_neg hok]
    rw [hw]
    exact trpC_mono _ H its (Nat.zero_le _) (fun _ _ _ => trivial) (trpC_ret (Qp := fun _ _ => True) _ H its _ trivial)

/-- **`hoff` OF THE TWIN AT `2·nb + 4`** for every kind at OUT-C's profile on the code's chain. -/
theorem sOutRepT_hoff (hL64 : 64 ≤ L)
    (K : KindRun (rtTr key domain L (jsoPfI hl hq pO) (jsoRdI L hl hq pO id)))
    (hC : K.RC.C = chainEncB key domain hs L hLd) (A : OC (QB L) Dig (List Bytes))
    (hP0 : Pad hl hq L hdr) (hps : (jIncPart pO).preSq ≤ (jIncPart pO).pre)
    (hpos : ∀ t, (posC t).Bounded 2)
    (hdecI : ∀ H r b p, ∀ e ∈ ((decInC r b p).runLog H).2, (chainEncB key domain hs L hLd).ldec e.1 = none)
    (hdecO : ∀ H r b p, ∀ e ∈ ((decOC r b p).runLog H).2, (chainEncB key domain hs L hLd).ldec e.1 = none)
    (hinL : ∀ x, okI x → (inOps x).length ≤ inLen)
    (hgP : ∀ H (segs : List Bytes) (b : Dig) (x : (Tr × List Op) × Bool), Pad hl hq L x.1.2 →
      Pad hl hq L ((gLoop decFC posC b gb segs x nb).run H).1.2)
    (hloop : ∀ H (its : List (ItB L)) (W : List Op), Exec.opItems 0 W <+: its.map Subtype.val →
      ∀ (segs : List Bytes) (b : Dig) (x : (Tr × List Op) × Bool) (P : List (QB L × Dig)),
      AtW key domain H W P x.1.1 x.1.2.length → ((gLoop decFC posC b gb segs x nb).run H).1.2 <+: W →
      TrpC (chainEncB key domain hs L hLd) H its (2 * nb) (fun P' v => AtW key domain H W P' v.1.1 v.1.2.length) P
        (gLoop decFC posC b gb segs x nb)) :
    ∀ H : QB L → Dig, ∃ F : Finset ℕ, F.card ≤ 2 * nb + 4 ∧ ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S
      K.toFirstKind.heads A (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq
        okI gb) H t → t ∈ F := by
  show ∀ H : QB L → Dig, ∃ F : Finset ℕ, F.card ≤ 2 * nb + 4 ∧ ∀ t, OffAt K.RC.C K.RC.S K.RC.heads A _ H t → t ∈ F
  rw [hC]
  refine hoff_of_posC (chainEncB key domain hs L hLd) K.RC.S K.RC.heads A _ (2 * nb + 4) fun H => ?_
  obtain ⟨a, dd, hha, hpa, hdd, hrun⟩ := sOutRepT_out domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC
    outD pO nb hl hq okI gb hL64 hP0 hps H (A.run H) (hgP H (A.run H))
  have hits : ((K.RC.heads ((A.bind (sOutRepT domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO
      nb hl hq okI gb)).run H)).flatMap K.RC.S.items).map Subtype.val
      = Exec.opItems 0 (outT hl hq (jIncPart pO) a dd) := by
    rw [kr_items K H, OC.run_bind, hrun]
    exact outT_items domain key pO hl hq hL64 a dd hpa hdd H
  refine (sOutRepT_trp domain key hdr inOps inLen stmtD0 st0 posC decInC decFC decOC outD pO nb hl hq okI gb hs hLd H
    _ (outT hl hq (jIncPart pO) a dd) (by rw [hits]) (A.run H) hpos (hdecI H) (hdecO H) hinL
    (hloop H _ _ (by rw [hits]) (A.run H)) _ (hha.trans (outT_pfx _ _ _ _ _)) hrun).1

end TwTrp

/-! ## 4. The guarded block and loop keep the asked operations paddable -/

section PadLoop

variable {L : ℕ} (hl hq : ℕ) (H : QB L → Dig)

/-- **The guarded block's output**: nothing, the stage and frame operations (first flag on), or those and the tower's
(both flags on). -/
theorem gBlk_out {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (p1 : Bool) (p2 : SrcC × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    ((gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).run H).1.1 = []
      ∨ (p1 = true ∧ ((gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).run H).1.1
        = jStageOps j (bdig0 j) ++ jcPreOps J mS j fr)
      ∨ (p1 = true ∧ ∃ (sc : SrcC × List Fp2 × List Fp2) (term : Tr), p2 sc = true ∧
        ((gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).run H).1.1
          = jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)) := by
  by_cases h1 : p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j
  · rw [gBlk_unfold J mS bdig0 nB srcOC termOC p1 p2 j fr t h1, OC.run_bind, OC.run_bind, OC.run_bind]
    split_ifs with h2
    · rw [OC.run_bind, OC.run_bind]
      exact Or.inr (Or.inr ⟨h1.1, _, _, h2.1, rfl⟩)
    · exact Or.inr (Or.inl ⟨h1.1, rfl⟩)
  · left
    unfold gBlk
    rw [if_neg h1]
    rfl

open Classical in
/-- The first flag: the stage and frame operations keep the asked operations paddable. -/
noncomputable def fl1 {SrcC FP : Type} (Lp : ℕ) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig)
    (asked : List Op) (j : ℕ) (fr : Core × Option (List UInt8)) : Bool :=
  @decide (Pad hl hq Lp (asked ++ (jStageOps j (bdig0 j) ++ jcPreOps J mS j fr))) (Classical.propDecidable _)

open Classical in
/-- The second flag: so do the tower's (at a fixed terminal transcript; `tower_shape`). -/
noncomputable def fl2 {SrcC FP : Type} (Lp : ℕ) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig)
    (asked : List Op) (j : ℕ) (fr : Core × Option (List UInt8)) (sc : SrcC × List Fp2 × List Fp2) : Bool :=
  @decide (Pad hl hq Lp (asked ++ (jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr
    ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC.tr0))))
    (Classical.propDecidable _)

/-- **THE GUARDED BLOCK WITH THE FLAGS KEEPS THE ASKED OPERATIONS PADDABLE.** -/
theorem gBlk_pad {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (asked : List Op) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) (ha : Pad hl hq L asked) :
    Pad hl hq L (asked ++ ((gBlk J mS bdig0 nB srcOC termOC (fl1 hl hq L J mS bdig0 asked j fr)
      (fl2 hl hq L J mS bdig0 asked j fr) j fr t).run H).1.1) := by
  rcases gBlk_out H J mS bdig0 nB srcOC termOC (fl1 hl hq L J mS bdig0 asked j fr) (fl2 hl hq L J mS bdig0 asked j fr)
    j fr t with h | ⟨h1, h⟩ | ⟨-, sc, term, h2, h⟩
  · rw [h, List.append_nil]
    exact ha
  · rw [h]
    exact @of_decide_eq_true _ (Classical.propDecidable _) h1
  · rw [h]
    have h2' := @of_decide_eq_true _ (Classical.propDecidable _) h2
    rw [← List.append_assoc, ← List.append_assoc] at h2' ⊢
    exact tower_shape _ _ _ _ _ _ _ h2'

/-- **THE GUARDED LOOP KEEPS THE ASKED OPERATIONS PADDABLE**, when every guarded block does. -/
theorem gLoop_pad {Bytes : Type}
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (gb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool))
    (segs : List Bytes) (hgb : ∀ j fr t asked, Pad hl hq L asked → Pad hl hq L (asked ++ ((gb j fr t asked).run H).1.1)) :
    ∀ (n : ℕ) (x : (Tr × List Op) × Bool), Pad hl hq L x.1.2 →
      Pad hl hq L ((gLoop decFC posC b gb segs x n).run H).1.2
  | 0, x, hx => hx
  | n + 1, x, hx => by
    have ih := gLoop_pad decFC posC b gb segs hgb n x hx
    show Pad hl hq L (((gLoop decFC posC b gb segs x n).bind (gStep decFC posC b gb segs n)).run H).1.2
    rw [OC.run_bind]
    generalize (gLoop decFC posC b gb segs x n).run H = y at ih
    unfold gStep
    split_ifs
    · rcases segs[n + 1]? with _ | raw
      · exact ih
      · dsimp only
        rw [OC.run_bind, OC.run_bind]
        rcases (decFC n raw b ((posC y.1.1).run H)).run H with _ | d
        · exact ih
        · dsimp only
          rw [OC.run_bind]
          exact hgb n d.1 y.1.1 y.1.2 ih
    · exact ih

end PadLoop

/-! ## 5. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (decFrameOCA firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC posOC_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS (decOS_ldec_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyFrS (decOutS_ldec_none)
open ZK60.Lib.SegmentRun.JRunSoundClosure.DecOutS (decOutS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (okS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's block computation (`SBHBr.blkRepS`'s). -/
noncomputable def blkS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) :
    ℕ → Core × Option (List UInt8) → Tr → OC (QB Lq) Dig (List Op × Tr) :=
  fun j fr t => prj (blkOCJT (auLeaf (lrV2OC (L := Lq)).oc) (jpS cfg sJ) (cfg.pubAt s).blockDigest (nBS cfg sJ) d0
    (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) j fr t)

/-- **OUT-C's stage prover at S, by queries**: S's header, statement digest, `Tr.state`, the position tag `posOC`, S's
IN-C decoder `decOS`, frame decoder `decFrameOCA lrV2OC`, block computation `blkS`, OUT-C decoder `decOutS`, S's OUT-C
verifier `(cfg.pubAt s).output`, the `26` blocks, OUT-C's part `jIncPart pO`. -/
noncomputable def sOutRepS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) :
    List (List UInt8) → OC (QB Lq) Dig (List Op) :=
  sOutRep cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 (blkS Lq cfg sJ s d0)

/-- S's first flag. -/
noncomputable def f1S (hl hq : ℕ) (sJ s : ClsStmt Hdr) : List Op → ℕ → Core × Option (List UInt8) → Bool :=
  fl1 hl hq Lq (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest

/-- S's second flag. -/
noncomputable def f2S (hl hq : ℕ) (sJ s : ClsStmt Hdr) :
    List Op → ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Bool :=
  fl2 hl hq Lq (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest

/-- **OUT-C's padded twin at S** (S's guarded blocks `GBlkS.gBlkS` with the flags `f1S`, `f2S`). -/
noncomputable def sOutRepTS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart) (hl hq : ℕ) :
    List (List UInt8) → OC (QB Lq) Dig (List Op) :=
  sOutRepT cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg)
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr) j fr t)

/-- `GLoopS.gLoopS` unfolded (an equation by `rfl`, used to rewrite instead of unifying through projections). -/
theorem gLoopS_eq (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2)
    (f1 : List Op → ℕ → Core × Option (List UInt8) → Bool)
    (f2 : List Op → ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Bool) (b : Dig)
    (segs : List (List UInt8)) (x : (Tr × List Op) × Bool) (n : ℕ) :
    gLoopS Lq cfg sJ s d0 f1 f2 b segs x n = gLoop (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b
      (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1 asked j fr) (f2 asked j fr) j fr t) segs x n := rfl

/-- **NX = 56 AT S'S OUT-C**: for every kind at OUT-C's profile `jsoPfI hl hq pO` on the code's chain, the twin's
off-chain link positions after the adversary number at most `56` (IN-C's `2`, the loop's `26·2`, OUT-C's `2`). -/
theorem sOutRepTS_hoff (hL20 : 2 ^ 20 ≤ Lq) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq) (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (pO : RtPart)
    (hl hq : ℕ) (hP0 : Pad hl hq Lq (clsHdrOf cfg.hw s)) (hps : (jIncPart pO).preSq ≤ (jIncPart pO).pre)
    (K : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI hl hq pO) (jsoRdI Lq hl hq pO id)))
    (hC : K.RC.C = chainEncB cfg.key cfg.domain hs Lq hL) (A : OC (QB Lq) Dig (List (List UInt8))) :
    ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ 56 ∧
      ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A (sOutRepTS Lq cfg sJ s d0 pO hl hq) H t → t ∈ F := by
  have hgP : ∀ (H : QB Lq → Dig) (segs : List (List UInt8)) (b : Dig) (x : (Tr × List Op) × Bool),
      Pad hl hq Lq x.1.2 → Pad hl hq Lq ((gLoop (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b
        (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr)
          j fr t) segs x 26).run H).1.2 := by
    intro H segs b x hx
    refine gLoop_pad hl hq H (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b _ segs (fun j fr t asked ha => ?_) 26
      x hx
    exact gBlk_pad hl hq H (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip.jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
      (ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS.termS Lq cfg sJ s) asked j fr t ha
  have hloop : ∀ (H : QB Lq → Dig) (its : List (ItB Lq)) (W : List Op), Exec.opItems 0 W <+: its.map Subtype.val →
      ∀ (segs : List (List UInt8)) (b : Dig) (x : (Tr × List Op) × Bool) (P : List (QB Lq × Dig)),
      AtW cfg.key cfg.domain H W P x.1.1 x.1.2.length →
      ((gLoop (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b (fun j fr t asked => gBlkS Lq cfg sJ s d0
        (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr) j fr t) segs x 26).run H).1.2 <+: W →
      TrpC (chainEncB cfg.key cfg.domain hs Lq hL) H its (2 * 26)
        (fun P' v => AtW cfg.key cfg.domain H W P' v.1.1 v.1.2.length) P
        (gLoop (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s)) posOC b (fun j fr t asked => gBlkS Lq cfg sJ s d0
          (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr) j fr t) segs x 26) :=
    fun H its W hW segs b x P hA ho => by
      rw [← gLoopS_eq Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s) (f2S Lq cfg hl hq sJ s) b segs x 26] at ho ⊢
      exact gLoopS_trp Lq cfg hs hL H its W hW sJ s d0 (f1S Lq cfg hl hq sJ s) (f2S Lq cfg hl hq sJ s) b segs 26 x P hA ho
  have hinL : ∀ x, okS Lq cfg x → (inOpsJ (viDS cfg) (pDS cfg) rcCx0 x).length ≤ (jIncPart (pDS cfg)).len :=
    fun x hx => le_of_eq (jso_part_len Lq (pDS cfg) _ hx)
  exact sOutRepT_hoff cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (decFrameOCA (lrV2OC (L := Lq)) (cfg.pubAt s))
    (decOutS Lq cfg s) (fun o => rtOutcData (cfg.pubAt s).output o.1) pO 26 hl hq (okS Lq cfg)
    (fun j fr t asked => gBlkS Lq cfg sJ s d0 (f1S Lq cfg hl hq sJ s asked j fr) (f2S Lq cfg hl hq sJ s asked j fr) j fr t)
    hs hL (le_trans (by norm_num) hL20) K hC A hP0 hps (fun t => posOC_bounded t)
    (fun H r b p => decOS_ldec_none Lq cfg s hs hL H r b p) (fun H r b p => decOutS_ldec_none Lq cfg hs hL H s r b p)
    hinL hgP hloop

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- The fixture: one empty absorb. -/
def fxA : List Op := [Op.absorb [] []]

theorem fx_pad : Pad 3 1 64 fxA := ⟨by decide, by decide, fun op hop => by
  simp only [fxA, List.mem_singleton] at hop
  subst hop
  simp [Op.len]⟩

theorem fx_fin : (fin 3 1 fxA).length = 3 ∧ sqN (fin 3 1 fxA) = 1 := ⟨fin_length fx_pad, fin_sq fx_pad⟩

/-- **Failure control**: not paddable to `(1, 1)`. -/
theorem fx_not_pad : ¬ Pad 1 1 64 fxA := fun h => by
  have := h.1
  simp [fxA, sqN] at this

/-- The component's non-vacuity (gate convention): one empty absorb is paddable to `(3, 1)` and padded to `3` operations
with `1` squeeze; it is not paddable to `(1, 1)` (failure control: the counts are load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises a := a = fxA
  honestAccepts a := Pad 3 1 64 a ∧ (fin 3 1 a).length = 3 ∧ sqN (fin 3 1 a) = 1 ∧ ¬ Pad 1 1 64 a

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxA, rfl, fx_pad, fx_fin.1, fx_fin.2, fx_not_pad⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS
