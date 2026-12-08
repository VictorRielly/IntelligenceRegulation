/-
Profile J v2 (D109), D105's own-query route (3), step (b') (the coordinator's ruling on the reduction lane's FINDING 28,
correction 28a): **IN-C's stage prover at S and its shape-checking twin**: the twin agrees with the stage prover on every
run whose segment 0 decodes to data of the profile's shape (in particular on every accepting run), and after the
adversary it asks at most two off-chain link queries (the position tag's peeks).

At S the run record reads the position tag and IN-C's decoder through the oracle (`FarDepSJ.iRL_pos`,
`iRL_decodeIn`), so IN-C's stage prover decodes by queries, as `SBX.inPreD` does: the fresh keyed transcript, the run
header, the position tag `posC`, the decoder `decInC`, `bind_root` and IN-C's operations (capped at `2 + inLen`). Its
output is the operations through IN-C and block `0`'s stage absorbs `stg` (`sInRep`).

* `padD`, **`padD_ok`**: a CONSTRUCTED datum of any part's shape (`preSq` squeezes and empty absorbs, empty mask
  opening, openings with empty group vectors), every operation within `64 ≤ Lq` bytes; `rcInc_preSq_le` (IN-C's profile
  has `preSq ≤ pre`), so `padD_okS` at S's IN-C profile `jIncPart (pDS cfg)`;
* `okDec`, **`sInRepT`** (the twin: the decoder's answer is kept only when its data has the shape `ok`; otherwise the
  twin asks no IN-C operation and outputs the padding `hdr ++ jBindOps 0 0 ++ padOps ++ stg`);
* **`sInRepT_agree`**: on every oracle where segment 0 decodes to `d` with `ok d.1`, the twin and `sInRep` have the same
  log and the same value;
* **`sInRepT_hoff`** (any kind on the code's chain): the twin's off-chain positions after the adversary number at most
  `2`, from the facts `hpos` (the position tag logs at most two entries), `hdecL` (the decoder's queries are no links),
  `hpad`, `hokS` (the kind's transcript items start with what the twin asked);
* at S's objects: `sInRepS`, `sInRepTS` (S's header `clsHdrOf cfg.hw s`, statement digest, `Tr.state`, `posOC`,
  `FarDepSJ.decOS`, `inOpsJ (viDS cfg) (pDS cfg) rcCx0`, `(jIncPart (pDS cfg)).len`, `okS` = `RtPartOk` of the decoded
  data, the padding `padD`); **`sInRepTS_hoff`**: for every kind at IN-C's profile `jsoPfI (|hdr| + 2) (sqN hdr)
  (pDS cfg)` and reader, at most `2` off-chain positions (`nX = 2`); **`sInRepTS_agree`**.

Named premises: `hp : JHdrPinS cfg.hw` (the header pin, a public fact of the final theorem), `hL20`, the domain facts
`hs`, `hL`, `hC` (the kind's chain encoding is the code's). None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 256`, an empty header, one IN-C operation and a decoder that always
answers: when the shape check FAILS the twin asks only the start query (`fx_tw_log`: its log has length `1`, no IN-C
operation asked) while the stage prover asks the start query and `bind_root`'s and IN-C's operations (`fx_rep_log`:
length `4`); when the check holds the two agree (`fx_agree`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepChI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.KeyDecS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBX
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.ProtocolClassify ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FDoomB (OffAt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcNewOC_run jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBX (inPreD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepChI (hoff_kind)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StageOpen.ProfI (jsoPfI jsoRdI jso_rtTr_I)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_bind_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ (viDS pDS decOS JHdrPinS hhf_of_pinS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyDecS (decOS_ldec_none posOC_log_length)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosOC (posOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VInJ (inOpsJ)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open scoped ENNReal

/-! ## 1. A constructed datum of the part's shape -/

section Pad

/-- **The padding datum**: `preSq` squeezes and `pre - preSq` empty absorbs, the empty mask opening, and openings with
the profile's number of empty group vectors. -/
def padD (p : RtPart) : RtData :=
  ⟨List.replicate p.preSq Op.squeeze ++ List.replicate (p.pre - p.preSq) (Op.absorb [] []), ⟨[], [], []⟩,
    ⟨List.replicate p.gA [], [], []⟩, ⟨List.replicate p.gH [], [], []⟩, ⟨List.replicate p.gX [], [], []⟩⟩

theorem sqN_replicate_sq : ∀ n : ℕ, sqN (List.replicate n Op.squeeze) = n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, sqN, sqN_replicate_sq n]

theorem sqN_replicate_ab (l x : List UInt8) : ∀ n : ℕ, sqN (List.replicate n (Op.absorb l x)) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, sqN, sqN_replicate_ab l x n]

/-- A step is small: an absorb of at most `64` hashed bytes, or a squeeze run. -/
def StpSmall : Stp → Prop
  | .ab l x => 48 + l.length + x.length ≤ 64
  | .sq _ => True

theorem stpsOps_small (Lq : ℕ) (hLq : 64 ≤ Lq) (ss : List Stp) (h : ∀ s ∈ ss, StpSmall s) :
    ∀ op ∈ stpsOps ss, op.len ≤ Lq := by
  intro op hop
  simp only [stpsOps, List.mem_flatMap] at hop
  obtain ⟨s, hs, hop⟩ := hop
  have h1 := h s hs
  cases s with
  | ab l x =>
    simp only [Stp.ops, List.mem_singleton] at hop
    subst hop
    simp only [StpSmall] at h1
    simp only [Op.len]
    omega
  | sq n =>
    simp only [Stp.ops, List.mem_replicate] at hop
    rw [hop.2]
    simp only [Op.len]
    omega

theorem opsStps_mem {ops : List Op} {s : Stp} (h : s ∈ opsStps ops) : ∃ op ∈ ops, s = opStp op := by
  simp only [opsStps, List.mem_map] at h
  obtain ⟨op, hop, rfl⟩ := h
  exact ⟨op, hop, rfl⟩

theorem small_m (S : ℕ) : ∀ s ∈ mStps S ⟨[], [], []⟩, StpSmall s := by
  intro s hs
  simp only [mStps, mPre, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [StpSmall, Block.labMaskQ, Block.labMaskProx]

theorem small_pcs (g w m : ℕ) : ∀ s ∈ pcsStps w m ⟨List.replicate g [], [], []⟩, StpSmall s := by
  intro s hs
  simp only [pcsStps, pcsPre, vecStps, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_replicate, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | (⟨a, ⟨-, rfl⟩, rfl⟩ | rfl) | rfl <;> simp [StpSmall, Block.labPcsVec, Block.labPcsProx]

/-- **The padding datum has the part's shape** (for `preSq ≤ pre` and `64 ≤ Lq`). -/
theorem padD_ok (Lq : ℕ) (hLq : 64 ≤ Lq) (p : RtPart) (hps : p.preSq ≤ p.pre) : RtPartOk Lq p (padD p) := by
  refine ⟨?_, ?_, List.length_replicate .., List.length_replicate .., List.length_replicate .., ?_⟩
  · simp only [padD, List.length_append, List.length_replicate]
    omega
  · simp only [padD]
    rw [sqN_append, sqN_replicate_sq, sqN_replicate_ab, Nat.add_zero]
  · refine stpsOps_small Lq hLq _ fun s hs => ?_
    simp only [rtPartStps, List.mem_append] at hs
    rcases hs with hs | hs | hs | hs | hs
    · obtain ⟨op, hop, rfl⟩ := opsStps_mem hs
      simp only [padD, List.mem_append, List.mem_replicate] at hop
      rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [opStp, StpSmall]
    · exact small_m p.S s hs
    · exact small_pcs p.gA p.wA p.mA s hs
    · exact small_pcs p.gH p.wH p.mH s hs
    · exact small_pcs p.gX p.wX p.mX s hs

theorem shapeSq_le_shapeLen (P : Block.BlockParams) : ∀ (j : ℕ) (ss : List (ℕ × ℕ × ℕ)), shapeSq P j ss ≤ shapeLen P j ss
  | _, [] => le_rfl
  | j, s :: ss => by
    have := shapeSq_le_shapeLen P (j + 1) ss
    simp only [shapeSq, shapeLen]
    omega

/-- **IN-C's profile has `preSq ≤ pre`** after J's frame change. -/
theorem rcInc_preSq_le (V : StageV.IncV) (q eq : ℕ) : (jIncPart (rcIncPart V q eq)).preSq ≤ (jIncPart (rcIncPart V q eq)).pre := by
  have := shapeSq_le_shapeLen (V.bp rcCx0) 0 V.geom.slots
  simp only [jIncPart, rcIncPart]
  omega

end Pad

/-! ## 2. IN-C's stage prover at S and its twin -/

section Twin

variable {L : ℕ} {Bytes InSeg : Type}

/-- **IN-C's stage prover by queries**: `inPreD` returning the operations through IN-C and block `0`'s stage absorbs. -/
def sInRep (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
    (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (stg : List Op) (segs : List Bytes) :
    OC (QB L) Dig (List Op) :=
  inPreD domain key hdr inOps inLen stmtD0 st0 posC decInC segs [] (fun _ _ x => .ret (x.2 ++ stg))

open Classical in
/-- The decoder's answer kept only when its data has the shape `ok`. -/
noncomputable def okDec (ok : InSeg → Prop) (od : Option (InSeg × Dig × Dig)) : Option (InSeg × Dig × Dig) :=
  match od with
  | some d => if ok d.1 then some d else none
  | none => none

/-- **The shape-checking twin**: the decoder wrapped by `okDec ok`; on a refused or unshaped segment it asks no IN-C
operation and outputs the padding `hdr ++ jBindOps 0 0 ++ padOps ++ stg`. -/
noncomputable def sInRepT (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (stg : List Op) (ok : InSeg → Prop)
    (padOps : List Op) (segs : List Bytes) : OC (QB L) Dig (List Op) :=
  inPreD domain key hdr inOps inLen stmtD0 st0 posC (fun r b p => (decInC r b p).bind fun od => .ret (okDec ok od)) segs
    (hdr ++ jBindOps zeroDig zeroDig ++ padOps ++ stg) (fun _ _ x => .ret (x.2 ++ stg))

variable (domain : List UInt8) (key : Option Dig) (hdr : List Op) (inOps : InSeg → List Op) (inLen : ℕ)
  (stmtD0 : Dig → Dig) (st0 : Tr → Dig) (posC : Tr → OC (QB L) Dig Dig)
  (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (stg : List Op) (ok : InSeg → Prop)
  (padOps : List Op)

theorem wrap_log (G : QB L → Dig) (r : Bytes) (b p : Dig) :
    (((decInC r b p).bind fun od => (OC.ret (okDec ok od) : OC (QB L) Dig _)).runLog G).2 = ((decInC r b p).runLog G).2 := by
  rw [OC.runLog_bind]
  simp [OC.runLog]

theorem twRun_ret {α : Type} (G : QB L → Dig) (a : α) : (OC.ret a : OC (QB L) Dig α).run G = a := rfl

theorem twRunLog_ret {α : Type} (G : QB L → Dig) (a : α) : ((OC.ret a : OC (QB L) Dig α).runLog G).2 = [] := rfl

theorem wrap_run (G : QB L → Dig) (r : Bytes) (b p : Dig) :
    ((decInC r b p).bind fun od => (OC.ret (okDec ok od) : OC (QB L) Dig _)).run G = okDec ok ((decInC r b p).run G) := by
  rw [OC.run_bind]
  rfl

/-- **THE TWIN AGREES WITH THE STAGE PROVER** on every oracle where segment 0 decodes to data of the shape `ok`: the
same log and the same value. -/
theorem sInRepT_agree (G : QB L → Dig) (segs : List Bytes) (raw0 : Bytes) (h0 : segs[0]? = some raw0)
    (d : InSeg × Dig × Dig)
    (hd : (decInC raw0 (st0 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr))
      ((posC (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr)).run G)).run G = some d)
    (hok : ok d.1) :
    (sInRepT domain key hdr inOps inLen stmtD0 st0 posC decInC stg ok padOps segs).runLog G
      = (sInRep domain key hdr inOps inLen stmtD0 st0 posC decInC stg segs).runLog G := by
  have hnew : (jcNewOC (L := L) domain key).run G = Tr.newKeyed (liftH G) domain key := jcNewOC_run domain key G
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH G) domain key) hdr).run G
      = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) hdr := jOpsOC_run G _ hdr
  have hw : okDec ok (some d) = some d := by simp [okDec, hok]
  refine Prod.ext ?_ ?_
  · rw [OC.runLog_fst, OC.runLog_fst]
    unfold sInRepT sInRep inPreD
    rw [OC.run_bind, hnew, OC.run_bind, hops0, OC.run_bind, hnew, OC.run_bind, hops0]
    simp only [h0, OC.run_bind, twRun_ret, hd, hw]
  · unfold sInRepT sInRep inPreD
    rw [OC.runLog_bind, hnew, OC.runLog_bind, hops0, OC.runLog_bind, hnew, OC.runLog_bind, hops0]
    simp only [h0, OC.runLog_bind, OC.run_bind, twRun_ret, twRunLog_ret, hd, hw, List.nil_append, List.append_nil]

/-- **THE TWIN ASKS AT MOST TWO OFF-CHAIN LINK QUERIES** after the adversary, for any kind on the code's chain whose
transcript items start with what the twin asked (`hpad`, `hokS`), when the position tag logs at most two entries
(`hpos`) and no query of the decoder is a link (`hdecL`). -/
theorem sInRepT_hoff (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    {tr : (QB L → Dig) → List Op → List (TItem × Dig)} (K : KindRun tr) (hC : K.RC.C = chainEncB key domain hs L hL)
    (A : OC (QB L) Dig (List Bytes))
    (hpos : ∀ (t : Tr) (H : QB L → Dig), ((posC t).runLog H).2.length ≤ 2)
    (hdecL : ∀ (r : Bytes) (b p : Dig) (H : QB L → Dig), ∀ e ∈ ((decInC r b p).runLog H).2,
      (chainEncB key domain hs L hL).ldec e.1 = none)
    (hpad : ∀ H, Exec.opItems 0 hdr <+: (tr H (hdr ++ jBindOps zeroDig zeroDig ++ padOps ++ stg)).map Prod.fst)
    (hokS : ∀ H (sd r : Dig) (x : InSeg), ok x →
      Exec.opItems 0 (hdr ++ (jBindOps sd r ++ inOps x).take (2 + inLen))
        <+: (tr H (hdr ++ jBindOps sd r ++ inOps x ++ stg)).map Prod.fst) :
    ∀ H : QB L → Dig, ∃ F : Finset ℕ, F.card ≤ 2 ∧ ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A
      (sInRepT domain key hdr inOps inLen stmtD0 st0 posC decInC stg ok padOps) H t → t ∈ F := by
  refine hoff_kind K key domain hs hL hC A _ 2 fun H => Or.inr ?_
  have hnew : (jcNewOC (L := L) domain key).run H = Tr.newKeyed (liftH H) domain key := jcNewOC_run domain key H
  have hops0 : (jOpsOC (L := L) (Tr.newKeyed (liftH H) domain key) hdr).run H
      = runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr := jOpsOC_run H _ hdr
  have hrep : ((jcNewOC (L := L) domain key).bind fun tn => jOpsOC tn hdr).run H
      = runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr := by
    rw [OC.run_bind, hnew, hops0]
  set t0 := runOps (liftH H) (Tr.newKeyed (liftH H) domain key) hdr with ht0
  have hM : ∀ (raw0 : Bytes) (i : ℕ) (e : QB L × Dig),
      (((posC t0).runLog H).2 ++ ((decInC raw0 (st0 t0) ((posC t0).run H)).runLog H).2)[i]? = some e →
      (chainEncB key domain hs L hL).ldec e.1 ≠ none → i ∈ Finset.range 2 := by
    intro raw0 i e hi hne
    by_contra hni
    have hi2 : 2 ≤ i := by
      simp only [Finset.mem_range, not_lt] at hni
      exact hni
    have hp2 := hpos t0 H
    rw [List.getElem?_append_right (by omega)] at hi
    exact hne (hdecL _ _ _ H e (List.mem_of_getElem? hi))
  have hout : ((A.bind (sInRepT domain key hdr inOps inLen stmtD0 st0 posC decInC stg ok padOps)).run H)
      = (sInRepT domain key hdr inOps inLen stmtD0 st0 posC decInC stg ok padOps (A.run H)).run H := OC.run_bind H _ _
  rw [hout]
  rcases h0 : (A.run H)[0]? with _ | raw0
  · refine ⟨hdr, [], [], Finset.range 2, ?_, ?_, by simp, fun i e hi => by simp at hi⟩
    · unfold sInRepT inPreD
      simp only [OC.runLog_bind, OC.run_bind, hnew, hops0, h0, twRunLog_ret, List.append_nil, ZK60.J.Run.jOpsOC.eq_1]
    · unfold sInRepT inPreD
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, List.append_nil]
      exact hpad H
  rcases hd : (decInC raw0 (st0 t0) ((posC t0).run H)).run H with _ | d
  · refine ⟨hdr, [], _, Finset.range 2, ?_, ?_, by simp, hM raw0⟩
    · unfold sInRepT inPreD
      simp only [OC.runLog_bind, OC.run_bind, hnew, hops0, h0, twRunLog_ret, twRun_ret, hd, okDec, List.append_nil,
        ZK60.J.Run.jOpsOC.eq_1, List.append_assoc]
    · unfold sInRepT inPreD
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, okDec, List.append_nil]
      exact hpad H
  by_cases hok : ok d.1
  · refine ⟨hdr, (jBindOps (stmtD0 (st0 t0)) d.2.1 ++ inOps d.1).take (2 + inLen), _, Finset.range 2, ?_, ?_,
      by simp, hM raw0⟩
    · have hw : okDec ok (some d) = some d := by simp [okDec, hok]
      unfold sInRepT inPreD jcOpsN
      simp only [OC.runLog_bind, OC.run_bind, hnew, hops0, h0, twRunLog_ret, twRun_ret, hd, hw, List.append_nil,
        List.append_assoc]
    · have hw : okDec ok (some d) = some d := by simp [okDec, hok]
      unfold sInRepT inPreD
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, hw]
      exact hokS H _ _ d.1 hok
  · refine ⟨hdr, [], _, Finset.range 2, ?_, ?_, by simp, hM raw0⟩
    · have hw : okDec ok (some d) = none := by simp [okDec, hok]
      unfold sInRepT inPreD
      simp only [OC.runLog_bind, OC.run_bind, hnew, hops0, h0, twRunLog_ret, twRun_ret, hd, hw, List.append_nil,
        ZK60.J.Run.jOpsOC.eq_1, List.append_assoc]
    · have hw : okDec ok (some d) = none := by simp [okDec, hok]
      unfold sInRepT inPreD
      simp only [OC.run_bind, hnew, hops0, h0, twRun_ret, hd, hw, List.append_nil]
      exact hpad H

end Twin

/-! ## 3. The kind's transcript items at IN-C's profile -/

section Items

theorem opTrace_fst (H : HIn → Dig) : ∀ (t : Tr) (ops : List Op), (opTrace H t ops).map Prod.fst = Exec.opItems t.counter ops
  | _, [] => rfl
  | t, .absorb l x :: ops => by
    simp only [opTrace, List.map_cons, Exec.opItems]
    rw [opTrace_fst H _ ops]
    rfl
  | t, .squeeze :: ops => by
    simp only [opTrace, List.map_cons, Exec.opItems]
    rw [opTrace_fst H _ ops]
    rfl

theorem opItems_take_pfx (a b : List Op) (n : ℕ) : Exec.opItems 0 (a ++ b.take n) <+: Exec.opItems 0 (a ++ b) := by
  rw [opItems_append, opItems_append]
  exact (List.prefix_append_right_inj _).mpr (ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip.opItems_take _ b n)

variable (key : Option Dig) (domain : List UInt8) (Lq : ℕ)

/-- **The items of IN-C's profile transcript on operations of its shape**: the header, `bind_root` and a part datum of
the shape. -/
theorem items_inC (hdr : List Op) (hfit : ∀ op ∈ hdr, op.len ≤ Lq) (hL20 : 2 ^ 20 ≤ Lq) (p : RtPart) (sd r : Dig)
    (dd : RtData) (hdd : RtPartOk Lq (jIncPart p) dd) (rest : List Op) (G : QB Lq → Dig) :
    (rtTr key domain Lq (jsoPfI (hdr.length + 2) (sqN hdr) p) (jsoRdI Lq (hdr.length + 2) (sqN hdr) p id) G
      (hdr ++ jBindOps sd r ++ stpsOps (rtPartStps (jIncPart p) dd) ++ rest)).map Prod.fst
      = Exec.opItems 0 (hdr ++ jBindOps sd r ++ stpsOps (rtPartStps (jIncPart p) dd)) := by
  have hg : RtGood Lq (jsoPfI (hdr.length + 2) (sqN hdr) p) (hdr ++ jBindOps sd r, [dd]) := by
    refine ⟨?_, ?_, ?_, List.Forall₂.cons hdd List.Forall₂.nil⟩
    · simp [jsoPfI, jBindOps]
    · show sqN (hdr ++ jBindOps sd r) = sqN hdr
      rw [sqN_append]
      rfl
    · intro op hop
      rcases List.mem_append.mp hop with h | h
      · exact hfit op h
      · exact jcsr_bind_fit sd r hL20 op h
  rw [jso_rtTr_I Lq (hdr.length + 2) (sqN hdr) p key domain id G _ (hdr ++ jBindOps sd r) dd rest rfl hg,
    opTrace_fst]
  rfl

end Items

/-! ## 4. At S's objects -/

section AtS

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)
  (s : ClsStmt Hdr)

/-- S's shape check: the decoded IN-C data has IN-C's part shape. -/
def okS (x : JInSeg (viDS cfg) (pDS cfg)) : Prop := RtPartOk Lq (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 x.1)

/-- S's padding operations: IN-C's part on the constructed datum. -/
def padS : List Op := stpsOps (rtPartStps (jIncPart (pDS cfg)) (padD (jIncPart (pDS cfg))))

/-- **The padding has IN-C's part shape at S** (`padD_ok`, `rcInc_preSq_le`). -/
theorem padS_ok (hL20 : 2 ^ 20 ≤ Lq) : RtPartOk Lq (jIncPart (pDS cfg)) (padD (jIncPart (pDS cfg))) :=
  padD_ok Lq (le_trans (by norm_num) hL20) _ (rcInc_preSq_le (viDS cfg) 256 256)

/-- Block `0`'s stage absorbs at S. -/
noncomputable def stgInS : List Op := jStageOps 0 ((cfg.pubAt s).blockDigest 0)

/-- **IN-C's stage prover at S**: S's header, statement digest, `Tr.state`, the position tag `posOC`, S's decoder
`decOS`, S's IN-C operations and count. -/
noncomputable def sInRepS : List (List UInt8) → OC (QB Lq) Dig (List Op) :=
  sInRep cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (stgInS cfg s)

/-- **Its shape-checking twin at S.** -/
noncomputable def sInRepTS : List (List UInt8) → OC (QB Lq) Dig (List Op) :=
  sInRepT cfg.domain cfg.key (clsHdrOf cfg.hw s) (inOpsJ (viDS cfg) (pDS cfg) rcCx0) (jIncPart (pDS cfg)).len
    (cfg.pubAt s).stmtDigest Tr.state posOC (decOS Lq cfg s) (stgInS cfg s) (okS Lq cfg) (padS cfg)

/-- **An accepted IN-C step at S has the shape** (`RtIncLJ.jInc_opsR` at S's contract `icsDS`). -/
theorem okS_of_acc (hL20 : 2 ^ 20 ≤ Lq) (H : HIn → Dig) (seg : JInSeg (viDS cfg) (pDS cfg)) (t t' : Tr)
    (ios : List (Lane × TermClaim)) (oc : List Block.ZClaim)
    (h : jIncVerify H (viDS cfg) (cfg.pubAt s).tokenRoot seg.1 t = .ok ((ios, oc), t')) : okS Lq cfg seg :=
  (ZK60.Lib.SegmentRun.JRunSoundClosure.RtIncLJ.jInc_opsR ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec.lrV2 H (viDS cfg) Lq hL20 (pDS cfg)
    (ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd.gIn (cfg.pubAt s)) (ZK60.Lib.SegmentRun.JRunSoundClosure.FarDepSJ.icsDS hL20 cfg s) rcCx0
    (cfg.pubAt s).tokenRoot seg.1 t ios oc t' seg.2 h).2

/-- **THE TWIN AGREES WITH S'S IN-C STAGE PROVER** on every oracle where segment 0 decodes to a shaped segment (in
particular, by `okS_of_acc`, on every run whose IN-C step accepts the decoded segment). -/
theorem sInRepTS_agree (G : QB Lq → Dig) (segs : List (List UInt8)) (raw0 : List UInt8) (h0 : segs[0]? = some raw0)
    (d : JInSeg (viDS cfg) (pDS cfg) × Dig × Dig)
    (hd : (decOS Lq cfg s raw0 (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s)).state
      ((posOC (runOps (liftH G) (Tr.newKeyed (liftH G) cfg.domain cfg.key) (clsHdrOf cfg.hw s))).run G)).run G = some d)
    (hok : okS Lq cfg d.1) : (sInRepTS Lq cfg s segs).runLog G = (sInRepS Lq cfg s segs).runLog G :=
  sInRepT_agree cfg.domain cfg.key _ _ _ _ Tr.state posOC (decOS Lq cfg s) _ (okS Lq cfg) (padS cfg) G segs raw0 h0 d hd hok

/-- **NX = 2 AT S's IN-C**: for every kind at IN-C's profile transcript at S (the kinds `opB`, `M`, `opA` of any valid
kinds data), the twin's off-chain link positions after the adversary number at most `2`. -/
theorem sInRepTS_hoff (hL20 : 2 ^ 20 ≤ Lq) (hp : JHdrPinS cfg.hw) (hs : decodeLink (startMsg cfg.domain) = none)
    (hL : (startMsg cfg.domain).length ≤ Lq)
    (K : KindRun (rtTr cfg.key cfg.domain Lq (jsoPfI ((clsHdrOf cfg.hw s).length + 2) (sqN (clsHdrOf cfg.hw s))
      (pDS cfg)) (jsoRdI Lq ((clsHdrOf cfg.hw s).length + 2) (sqN (clsHdrOf cfg.hw s)) (pDS cfg) id)))
    (hC : K.RC.C = chainEncB cfg.key cfg.domain hs Lq hL) (A : OC (QB Lq) Dig (List (List UInt8))) :
    ∀ H : QB Lq → Dig, ∃ F : Finset ℕ, F.card ≤ 2 ∧
      ∀ t, OffAt K.toFirstKind.C K.toFirstKind.S K.toFirstKind.heads A (sInRepTS Lq cfg s) H t → t ∈ F := by
  have hfit := jHdr_fit cfg.hw s Lq (hhf_of_pinS cfg.hw hp hL20 s)
  refine sInRepT_hoff cfg.domain cfg.key _ _ _ _ Tr.state posOC (decOS Lq cfg s) _ (okS Lq cfg) (padS cfg) hs hL K hC A
    (fun t H => posOC_log_length H t) (fun r b p H => decOS_ldec_none Lq cfg s hs hL H r b p) (fun H => ?_)
    (fun H sd r x hx => ?_)
  · rw [List.append_assoc (clsHdrOf cfg.hw s ++ jBindOps zeroDig zeroDig) (padS cfg),
      show padS cfg ++ stgInS cfg s = stpsOps (rtPartStps (jIncPart (pDS cfg)) (padD (jIncPart (pDS cfg)))) ++ stgInS cfg s
        from rfl, ← List.append_assoc,
      items_inC cfg.key cfg.domain Lq _ hfit hL20 (pDS cfg) zeroDig zeroDig _ (padS_ok Lq cfg hL20) _ H,
      List.append_assoc, opItems_append]
    exact List.prefix_append _ _
  · rw [show inOpsJ (viDS cfg) (pDS cfg) rcCx0 x
        = stpsOps (rtPartStps (jIncPart (pDS cfg)) (jIncData (viDS cfg) rcCx0 x.1)) from rfl,
      items_inC cfg.key cfg.domain Lq _ hfit hL20 (pDS cfg) sd r _ hx _ H, List.append_assoc]
    exact opItems_take_pfx _ _ _

end AtS

/-! ## 5. Non-vacuity -/

section Fix

/-- `jOpsOC` of fitting operations asks one query per operation. -/
theorem jOpsOC_log_length {L : ℕ} (G : QB L → Dig) :
    ∀ (t : Tr) (ops : List Op), (∀ op ∈ ops, op.len ≤ L) → ((jOpsOC (L := L) t ops).runLog G).2.length = ops.length
  | _, [], _ => by rw [ZK60.J.Run.jOpsOC.eq_1]; rfl
  | t, .absorb l x :: ops, h => by
    have hl : (absorbMsg t.state l x).length ≤ L := by
      have := (TItem.msg_length t.state (.absorb l x)).trans_le (h _ List.mem_cons_self)
      exact this
    rw [ZK60.J.Run.jOpsOC.eq_2, dif_pos hl, RepChI.runLog_ask_snd, List.length_cons, List.length_cons,
      jOpsOC_log_length G _ ops (fun op hop => h op (List.mem_cons_of_mem _ hop))]
  | t, .squeeze :: ops, h => by
    have hl : (squeezeMsg t.state t.counter).length ≤ L := by
      have := (TItem.msg_length t.state (.squeeze t.counter)).trans_le (h _ List.mem_cons_self)
      exact this
    rw [ZK60.J.Run.jOpsOC.eq_3, dif_pos hl, RepChI.runLog_ask_snd, List.length_cons, List.length_cons,
      jOpsOC_log_length G _ ops (fun op hop => h op (List.mem_cons_of_mem _ hop))]

/-- The fixture's IN-C: one empty absorb. -/
def fxIn : Unit → List Op := fun _ => [Op.absorb [] []]

def fxTwPos : Tr → OC (QB (2 ^ 20)) Dig Dig := fun _ => .ret zeroDig

/-- A decoder that always answers. -/
def fxDec : Unit → Dig → Dig → OC (QB (2 ^ 20)) Dig (Option (Unit × Dig × Dig)) :=
  fun _ _ _ => .ret (some ((), zeroDig, zeroDig))

def fxTwG : QB (2 ^ 20) → Dig := fun _ => zeroDig

theorem fx_new_len : ((jcNewOC (L := 2 ^ 20) [] none).runLog fxTwG).2.length = 1 := by
  unfold jcNewOC
  rw [dif_pos (by decide)]
  rfl

/-- **The shape check fails: the twin asks only the start query** (no IN-C operation). -/
theorem fx_tw_log : ((sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => False) [] [()]).runLog
    fxTwG).2.length = 1 := by
  have hw : okDec (fun _ : Unit => False) (some ((), zeroDig, zeroDig)) = none := by simp [okDec]
  unfold sInRepT inPreD
  simp only [OC.runLog_bind, OC.run_bind, List.length_append, fx_new_len, fxTwPos, fxDec, twRun_ret, twRunLog_ret,
    ZK60.J.Run.jOpsOC.eq_1, List.getElem?_cons_zero, hw, List.length_nil]

/-- **The stage prover asks the start query, `bind_root`'s two absorbs and IN-C's operation.** -/
theorem fx_rep_log : ((sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog
    fxTwG).2.length = 4 := by
  unfold sInRep inPreD jcOpsN
  simp only [OC.runLog_bind, OC.run_bind, List.length_append, fx_new_len, fxTwPos, fxDec, twRun_ret, twRunLog_ret,
    ZK60.J.Run.jOpsOC.eq_1, List.getElem?_cons_zero, List.length_nil]
  rw [jOpsOC_log_length]
  · rfl
  · intro op hop
    have h := List.mem_of_mem_take hop
    rcases List.mem_append.mp h with h | h
    · exact jcsr_bind_fit _ _ le_rfl op h
    · simp only [fxIn, List.mem_singleton] at h
      subst h
      simp [Op.len]

/-- **When the check holds the twin agrees with the stage prover** (`sInRepT_agree`). -/
theorem fx_agree : (sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => True) [] [()]).runLog fxTwG
    = (sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog fxTwG :=
  sInRepT_agree [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => True) [] fxTwG [()] () rfl ((), zeroDig, zeroDig) rfl
    trivial

/-- A concrete part for the padding fixture: `preSq = 2 ≤ pre = 5`. -/
def fxTwPart : RtPart := ⟨5, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1⟩

/-- The component's non-vacuity (gate convention): premises: the constructed padding has a concrete part's shape
(`padD_ok`) and the fixture's shape check fails; honest: the twin then asks only the start query while the stage prover
asks four queries (the failure of the check is load-bearing), and with the check holding the two agree. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := RtPartOk 64 fxTwPart (padD fxTwPart) ∧ ¬ (fun _ : Unit => False) ()
  honestAccepts _ :=
    ((sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => False) [] [()]).runLog fxTwG).2.length = 1
    ∧ ((sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog fxTwG).2.length = 4
    ∧ (sInRepT (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] (fun _ => True) [] [()]).runLog fxTwG
      = (sInRep (L := 2 ^ 20) [] none [] fxIn 1 id Tr.state fxTwPos fxDec [] [()]).runLog fxTwG

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨padD_ok 64 le_rfl fxTwPart (by decide), fun h => h⟩, fx_tw_log, fx_rep_log, fx_agree⟩

end Fix

end ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI
