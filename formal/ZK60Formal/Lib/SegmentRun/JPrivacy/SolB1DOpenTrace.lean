/-
Accepted tagged opening phases expose the actual intermediate model runs.
Cuts keep model positions, lexical counts and query logs separate.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenTrace

open ZK60 ZK60.Exec
open ZK60.Circuit (GF)
open ZK60.HonestOpen (Table MTable ofMO)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged (TOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (mrun ret bindC ofOC mrun_bindC)
open ZK60.Lib.SegmentRun.JPrivacy.B1OpenMAH (OpenMAHI openMAHT pcsStoredT pcsAtT)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule)
open ZK60.Lib.SegmentRun.JPrivacy.QLMask (maskProveOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLMaskV (maskVerifyOC)
open ZK60.Lib.SegmentRun.JPrivacy.B1TOCMask (mColsPs)
open ZK60.Lib.SegmentRun.JPrivacy.QLEpV (checkOpeningOC)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DCheckDraws (checkOpening_mrun_ok)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec)
open ZK60.Lib.SegmentRun.JHonest.OpeningBackends (CommitShape)
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1Tagged.TOC (reaskL)
open ZK60.Lib.SegmentRun.JHonest.OwnedEndpoints (Opened)

/-- A model result with its following lexical and fresh positions. -/
structure Cut (Q α : Type) where
  value : α
  log : List Q
  count : ℕ
  fresh : ℕ

def cut {Q α : Type} (v : ℕ → Dig) (A : TOC Q Dig α) (c n : ℕ) (log : List Q) : Cut Q α :=
  let r := mrun v A n log
  let delta := r.2.length - log.length
  ⟨r.1, r.2, c + delta, n + delta⟩

theorem mrun_bind_cut {Q α β : Type} (v : ℕ → Dig) (A : TOC Q Dig α)
    (f : α → ℕ → TOC Q Dig β) (c n : ℕ) (log : List Q) :
    mrun v (bindC A c f) n log =
      mrun v (f (cut v A c n log).value (cut v A c n log).count)
        (cut v A c n log).fresh (cut v A c n log).log := by
  rw [mrun_bindC]
  rfl

theorem cut_balance {Q α : Type} (v : ℕ → Dig) (A : TOC Q Dig α) (c n : ℕ) (log : List Q) :
    (cut v A c n log).fresh + c = (cut v A c n log).count + n := by
  unfold cut
  dsimp only
  omega

theorem cut_count_le {Q α : Type} (v : ℕ → Dig) (A : TOC Q Dig α) (c n : ℕ) (log : List Q) :
    c ≤ (cut v A c n log).count := by unfold cut; dsimp only; omega

/-- The actual phase computations, abstracted before model evaluation. -/
structure Ops (Q MP : Type) where
  badFns : Bool
  badOut : Bool
  mask : TOC Q Dig MP
  maskValue : MP → Block.MaskOpening
  maskCheck : MP → ℕ → TOC Q Dig (Except String Tr)
  aCheck : Tr → TOC Q Dig (Except String Unit)
  aOpen : Tr → ℕ → ℕ → TOC Q Dig (Except String Block.OpeningZk)
  aVerify : Tr → Block.OpeningZk → ℕ → ℕ → TOC Q Dig (Except String Tr)
  hCheck : Tr → TOC Q Dig (Except String Unit)
  hOpen : Tr → ℕ → ℕ → TOC Q Dig (Except String Block.OpeningZk)
  hVerify : Tr → Block.OpeningZk → ℕ → ℕ → TOC Q Dig (Except String Tr)

/-- The unchanged eight-phase opening composition. -/
def form {Q MP : Type} (p : Ops Q MP) (c : ℕ) : TOC Q Dig (Except String (Opened × OpenMAHI)) :=
  if p.badFns then ret (.error "classifier stage functional count") else
  bindC p.mask c fun mp cM2 =>
  bindC (p.maskCheck mp cM2) cM2 fun fm cM3 =>
  match fm with
  | .error e => ret (.error e)
  | .ok afterM =>
    if p.badOut then ret (.error "classifier stage OUT-C: output endpoint claim") else
    bindC (p.aCheck afterM) cM3 fun ckA cA2 =>
    match ckA with
    | .error e => ret (.error e)
    | .ok _ =>
      bindC (p.aOpen afterM cM3 cA2) cA2 fun fa cA3 =>
      match fa with
      | .error e => ret (.error e)
      | .ok a =>
        bindC (p.aVerify afterM a cM3 cA3) cA3 fun fA cA4 =>
        match fA with
        | .error e => ret (.error e)
        | .ok afterA =>
          bindC (p.hCheck afterA) cA4 fun ckH cH2 =>
          match ckH with
          | .error e => ret (.error e)
          | .ok _ =>
            bindC (p.hOpen afterA cA4 cH2) cH2 fun fh cH3 =>
            match fh with
            | .error e => ret (.error e)
            | .ok h =>
              bindC (p.hVerify afterA h cA4 cH3) cH3 fun fH _ =>
              match fH with
              | .error e => ret (.error e)
              | .ok afterH =>
                ret (.ok (⟨p.maskValue mp, a, h, afterM, afterA, afterH⟩, ⟨c, cM2, cM3, cA3, cA4, cH3⟩))

/-- Plain model data, with no assumed correctness fields. -/
structure Trace (Q MP : Type) where
  mask : Cut Q MP
  maskCheck : Cut Q (Except String Tr)
  aCheck : Cut Q (Except String Unit)
  aOpen : Cut Q (Except String Block.OpeningZk)
  aVerify : Cut Q (Except String Tr)
  hCheck : Cut Q (Except String Unit)
  hOpen : Cut Q (Except String Block.OpeningZk)
  hVerify : Cut Q (Except String Tr)

def TraceRuns {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c n : ℕ) (log : List Q)
    (o : Opened) (t : Trace Q MP) : Prop :=
  t.mask = cut v p.mask c n log ∧
  t.maskCheck = cut v (p.maskCheck t.mask.value t.mask.count) t.mask.count t.mask.fresh t.mask.log ∧
  t.aCheck = cut v (p.aCheck o.afterM) t.maskCheck.count t.maskCheck.fresh t.maskCheck.log ∧
  t.aOpen = cut v (p.aOpen o.afterM t.maskCheck.count t.aCheck.count) t.aCheck.count t.aCheck.fresh t.aCheck.log ∧
  t.aVerify = cut v (p.aVerify o.afterM o.aProof t.maskCheck.count t.aOpen.count) t.aOpen.count t.aOpen.fresh t.aOpen.log ∧
  t.hCheck = cut v (p.hCheck o.afterA) t.aVerify.count t.aVerify.fresh t.aVerify.log ∧
  t.hOpen = cut v (p.hOpen o.afterA t.aVerify.count t.hCheck.count) t.hCheck.count t.hCheck.fresh t.hCheck.log ∧
  t.hVerify = cut v (p.hVerify o.afterA o.hProof t.aVerify.count t.hOpen.count) t.hOpen.count t.hOpen.fresh t.hOpen.log

def TraceValues {Q MP : Type} (p : Ops Q MP) (o : Opened) (t : Trace Q MP) : Prop :=
  o.maskProof = p.maskValue t.mask.value ∧
  t.maskCheck.value = .ok o.afterM ∧ t.aCheck.value = .ok () ∧
  t.aOpen.value = .ok o.aProof ∧ t.aVerify.value = .ok o.afterA ∧
  t.hCheck.value = .ok () ∧ t.hOpen.value = .ok o.hProof ∧ t.hVerify.value = .ok o.afterH

def TraceInfo {Q MP : Type} (c : ℕ) (i : OpenMAHI) (t : Trace Q MP) : Prop :=
  i.cM1 = c ∧ i.cM2 = t.mask.count ∧ i.cA1 = t.maskCheck.count ∧
  i.cA3 = t.aOpen.count ∧ i.cH1 = t.aVerify.count ∧ i.cH3 = t.hOpen.count

def TraceAt {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c n : ℕ) (log : List Q)
    (o : Opened) (i : OpenMAHI) (t : Trace Q MP) : Prop :=
  p.badFns = false ∧ p.badOut = false ∧ TraceRuns v p c n log o t ∧ TraceValues p o t ∧ TraceInfo c i t

/-- A successful composition has successful actual model runs at every cut. -/
theorem form_ok_trace {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c n : ℕ) (log : List Q)
    (o : Opened) (i : OpenMAHI)
    (hok : (mrun v (form p c) n log).1 = .ok (o, i)) :
    ∃ t : Trace Q MP, TraceAt v p c n log o i t := by
  rw [form] at hok
  cases hf : p.badFns with
  | true => rw [hf] at hok; cases hok
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at hok
    rw [mrun_bind_cut] at hok
    generalize hm : cut v p.mask c n log = cm at hok
    rw [mrun_bind_cut] at hok
    generalize hv : cut v (p.maskCheck cm.value cm.count) cm.count cm.fresh cm.log = cv at hok
    cases hvm : cv.value with
    | error e => rw [hvm] at hok; cases hok
    | ok afterM =>
      rw [hvm] at hok
      cases hout : p.badOut with
      | true => rw [hout] at hok; cases hok
      | false =>
        simp only [hout, Bool.false_eq_true, ite_false] at hok
        rw [mrun_bind_cut] at hok
        generalize ha : cut v (p.aCheck afterM) cv.count cv.fresh cv.log = ca at hok
        cases hca : ca.value with
        | error e => rw [hca] at hok; cases hok
        | ok u =>
          cases u
          rw [hca, mrun_bind_cut] at hok
          generalize hao : cut v (p.aOpen afterM cv.count ca.count) ca.count ca.fresh ca.log = cao at hok
          cases hcao : cao.value with
          | error e => rw [hcao] at hok; cases hok
          | ok a =>
            rw [hcao, mrun_bind_cut] at hok
            generalize hav : cut v (p.aVerify afterM a cv.count cao.count) cao.count cao.fresh cao.log = cav at hok
            cases hcav : cav.value with
            | error e => rw [hcav] at hok; cases hok
            | ok afterA =>
              rw [hcav, mrun_bind_cut] at hok
              generalize hh : cut v (p.hCheck afterA) cav.count cav.fresh cav.log = ch at hok
              cases hch : ch.value with
              | error e => rw [hch] at hok; cases hok
              | ok u =>
                cases u
                rw [hch, mrun_bind_cut] at hok
                generalize hho : cut v (p.hOpen afterA cav.count ch.count) ch.count ch.fresh ch.log = cho at hok
                cases hcho : cho.value with
                | error e => rw [hcho] at hok; cases hok
                | ok h =>
                  rw [hcho, mrun_bind_cut] at hok
                  generalize hhv : cut v (p.hVerify afterA h cav.count cho.count) cho.count cho.fresh cho.log = chv at hok
                  cases hchv : chv.value with
                  | error e => rw [hchv] at hok; cases hok
                  | ok afterH =>
                    rw [hchv] at hok
                    obtain ⟨ho, hi⟩ := Prod.mk.inj (Except.ok.inj hok)
                    cases ho
                    cases hi
                    refine ⟨⟨cm, cv, ca, cao, cav, ch, cho, chv⟩, ?_⟩
                    simp only [TraceAt, TraceRuns, TraceValues, TraceInfo, hf, hout,
                      hm, hv, ha, hao, hav, hh, hho, hhv, hvm, hca, hcao, hcav, hch, hcho, hchv, and_self]

/-- The two checks in a successful trace accepted at their actual model cuts. -/
theorem trace_checks {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c n : ℕ) (log : List Q)
    (o : Opened) (i : OpenMAHI) (t : Trace Q MP) (ht : TraceAt v p c n log o i t) :
    (mrun v (p.aCheck o.afterM) t.maskCheck.fresh t.maskCheck.log).1 = .ok () ∧
    (mrun v (p.hCheck o.afterA) t.aVerify.fresh t.aVerify.log).1 = .ok () := by
  have hca := ht.2.2.1.2.2.1
  have hch := ht.2.2.1.2.2.2.2.2.1
  have hva := ht.2.2.2.1.2.2.1
  have hvh := ht.2.2.2.1.2.2.2.2.2.1
  rw [hca] at hva
  rw [hch] at hvh
  exact ⟨hva, hvh⟩

theorem cut_count_of_length {Q α : Type} (v : ℕ → Dig) (A : TOC Q Dig α) (c n : ℕ) (log : List Q)
    (k : ℕ) (hk : (mrun v A n log).2.length = log.length + k) :
    (cut v A c n log).count = c + k := by
  unfold cut
  dsimp only
  rw [hk]
  omega

theorem cut_position {Q α : Type} (v : ℕ → Dig) (A : TOC Q Dig α) (c0 n0 : ℕ) (log : List Q)
    (c n : ℕ) (hc : c ≤ c0) (hn : n0 + c = c0 + n) :
    c ≤ (cut v A c0 n0 log).count ∧
      (cut v A c0 n0 log).fresh + c = (cut v A c0 n0 log).count + n := by
  have h1 := cut_count_le v A c0 n0 log
  have h2 := cut_balance v A c0 n0 log
  constructor <;> omega

/-- Exported lexical positions locate the actual fixed-answer check blocks. -/
theorem trace_positions {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c n : ℕ) (log : List Q)
    (o : Opened) (i : OpenMAHI) (t : Trace Q MP) (ht : TraceAt v p c n log o i t) :
    c ≤ i.cA1 ∧ c ≤ i.cH1 ∧
    t.maskCheck.fresh = n + (i.cA1 - c) ∧ t.aVerify.fresh = n + (i.cH1 - c) := by
  have hr := ht.2.2.1
  have hi := ht.2.2.2.2
  have h0 := cut_position v p.mask c n log c n (by omega) (by omega)
  rw [← hr.1] at h0
  have h1 := cut_position v (p.maskCheck t.mask.value t.mask.count) t.mask.count t.mask.fresh t.mask.log c n h0.1 h0.2
  rw [← hr.2.1] at h1
  have h2 := cut_position v (p.aCheck o.afterM) t.maskCheck.count t.maskCheck.fresh t.maskCheck.log c n h1.1 h1.2
  rw [← hr.2.2.1] at h2
  have h3 := cut_position v (p.aOpen o.afterM t.maskCheck.count t.aCheck.count) t.aCheck.count t.aCheck.fresh t.aCheck.log c n h2.1 h2.2
  rw [← hr.2.2.2.1] at h3
  have h4 := cut_position v (p.aVerify o.afterM o.aProof t.maskCheck.count t.aOpen.count) t.aOpen.count t.aOpen.fresh t.aOpen.log c n h3.1 h3.2
  rw [← hr.2.2.2.2.1] at h4
  have ha : i.cA1 = t.maskCheck.count := hi.2.2.1
  have hh : i.cH1 = t.aVerify.count := hi.2.2.2.2.1
  rw [ha, hh]
  constructor
  · exact h1.1
  constructor
  · exact h4.1
  constructor <;> omega

/-- When lexical and model positions start equal, replay addresses and fresh
opener positions agree with the exported lexical coordinates. -/
theorem trace_synchronized {Q MP : Type} (v : ℕ → Dig) (p : Ops Q MP) (c : ℕ) (log : List Q)
    (o : Opened) (i : OpenMAHI) (t : Trace Q MP) (ht : TraceAt v p c c log o i t) :
    t.maskCheck.fresh = i.cA1 ∧ t.aVerify.fresh = i.cH1 ∧
    t.aCheck.fresh = t.aCheck.count ∧ t.hCheck.fresh = t.hCheck.count := by
  have hp := trace_positions v p c c log o i t ht
  have ha : t.maskCheck.fresh = i.cA1 := by omega
  have hh : t.aVerify.fresh = i.cH1 := by omega
  have hi := ht.2.2.2.2
  have hca := cut_balance v (p.aCheck o.afterM) t.maskCheck.count t.maskCheck.fresh t.maskCheck.log
  rw [← ht.2.2.1.2.2.1] at hca
  have hch := cut_balance v (p.hCheck o.afterA) t.aVerify.count t.aVerify.fresh t.aVerify.log
  rw [← ht.2.2.1.2.2.2.2.2.1] at hch
  have hia : i.cA1 = t.maskCheck.count := hi.2.2.1
  have hih : i.cH1 = t.aVerify.count := hi.2.2.2.2.1
  exact ⟨ha, hh, by omega, by omega⟩

section Actual

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L) {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- Phase fields filled by the unchanged actual opening computations. -/
noncomputable def actualOps (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig))
    (gA gH : CommitShape) (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom)
    (logN lr' q rowsA rowsH : ℕ) (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool)
    (logup : Block.ZClaim) (st : SlotCursor) (cL offM offA offH c : ℕ) :
    Ops (QB L) (MaskOpening × Tr) where
  badFns := decide ((st.acc.fs ++ st.acc.hostFs).length ≠ nF)
  badOut := outStage && !st.acc.claims.out.isEmpty
  mask := ofOC (maskProveOC U hbij (rootFp 9) (rootFp 12) lvM Tm ns
    ((st.acc.fs ++ st.acc.hostFs).map toMF) st.tr)
  maskValue mp := ofMO mp.1
  maskCheck mp cM2 := bindC (reaskL ((List.range (cM2 - c)).map (c + ·) ++
    mColsPs cL offM lvM (toMO (ofMO mp.1)).columns)
    (maskVerifyOC lo tag (rootFp 9) (rootFp 12) mroot Sv
      ((st.acc.fs ++ st.acc.hostFs).map toMF) (toMO (ofMO mp.1)) st.tr)) cM2
    fun e _ => ret (mapErr (mErrMsg (ofMO mp.1)) e)
  aCheck t := ofOC (checkOpeningOC oA logN st.acc.claims.a t)
  aOpen t start stop := pcsStoredT lvA gA TA aroot st.acc.claims.a t start stop stop
  aVerify t a start stop := pcsAtT lo tag logN lr' q aroot rowsA st.acc.claims.a a t
    cL gA.depth offA lvA start stop stop
  hCheck t := ofOC (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) t)
  hOpen t start stop := pcsStoredT lvH gH TH hroot (st.acc.claims.h ++ [logup]) t start stop stop
  hVerify t h start stop := pcsAtT lo tag logN lr' q hroot rowsH (st.acc.claims.h ++ [logup]) h t
    cL gH.depth offH lvH start stop stop

/-- One-sided normalization of the actual opening phase. -/
theorem openMAHT_form (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig))
    (gA gH : CommitShape) (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom)
    (logN lr' q rowsA rowsH : ℕ) (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool)
    (logup : Block.ZClaim) (st : SlotCursor) (cL offM offA offH c : ℕ) :
    openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c =
    form (actualOps lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c) c := by
  unfold openMAHT form actualOps
  simp only [decide_eq_true_eq]
  rfl

/-- Acceptance of the ACTUAL model supplies its complete intermediate trace. -/
theorem openMAHT_model_trace (v : ℕ → Dig) (tag : MTag) (Sv ns : ℕ) (Tm : MTable) (lvM : List (Array Dig))
    (gA gH : CommitShape) (TA TH : Table) (lvA lvH : List (Array Dig)) (oA oH : OpenGeom)
    (logN lr' q rowsA rowsH : ℕ) (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool)
    (logup : Block.ZClaim) (st : SlotCursor) (cL offM offA offH c n : ℕ) (log : List (QB L))
    (o : Opened) (i : OpenMAHI)
    (hok : (mrun v (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c) n log).1 = .ok (o, i)) :
    ∃ t : Trace (QB L) (MaskOpening × Tr),
      TraceAt v (actualOps lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
        aroot hroot mroot nF outStage logup st cL offM offA offH c) c n log o i t := by
  rw [openMAHT_form lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
    aroot hroot mroot nF outStage logup st cL offM offA offH c] at hok
  exact form_ok_trace v _ c n log o i hok

/-- The whole accepted phase derives both opening audits and the two exact
post-check lexical counts, with no separately supplied check premises. -/
theorem openMAHT_model_metadata (h47 : 47 ≤ L) (v : ℕ → Dig) (tag : MTag) (Sv ns : ℕ)
    (Tm : MTable) (lvM : List (Array Dig)) (gA gH : CommitShape) (TA TH : Table)
    (lvA lvH : List (Array Dig)) (oA oH : OpenGeom) (logN lr' q rowsA rowsH : ℕ)
    (aroot hroot mroot : Dig) (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (st : SlotCursor)
    (cL offM offA offH c n : ℕ) (log : List (QB L)) (o : Opened) (i : OpenMAHI)
    (hok : (mrun v (openMAHT lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
      aroot hroot mroot nF outStage logup st cL offM offA offH c) n log).1 = .ok (o, i)) :
    ∃ t : Trace (QB L) (MaskOpening × Tr),
      TraceAt v (actualOps lo U hbij tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
        aroot hroot mroot nF outStage logup st cL offM offA offH c) c n log o i t ∧
      auditClaims st.acc.claims.a (2 ^ logN) oA.rows oA.siteRows oA.sumRows oA.prox = .ok () ∧
      auditClaims (st.acc.claims.h ++ [logup]) (2 ^ logN) oH.rows oH.siteRows oH.sumRows oH.prox = .ok () ∧
      ZK60.HonestShield.openingAuditOk (fpVec v t.maskCheck.fresh st.acc.claims.a.length)
        (fpVec v (t.maskCheck.fresh + st.acc.claims.a.length) oA.rows) oA.rows oA.prox = true ∧
      ZK60.HonestShield.openingAuditOk (fpVec v t.aVerify.fresh (st.acc.claims.h ++ [logup]).length)
        (fpVec v (t.aVerify.fresh + (st.acc.claims.h ++ [logup]).length) oH.rows) oH.rows oH.prox = true ∧
      t.aCheck.count = i.cA1 + st.acc.claims.a.length + oA.rows ∧
      t.hCheck.count = i.cH1 + (st.acc.claims.h ++ [logup]).length + oH.rows := by
  obtain ⟨t, ht⟩ := openMAHT_model_trace lo U hbij v tag Sv ns Tm lvM gA gH TA TH lvA lvH oA oH logN lr' q rowsA rowsH
    aroot hroot mroot nF outStage logup st cL offM offA offH c n log o i hok
  have hc := trace_checks v _ c n log o i t ht
  have ha := checkOpening_mrun_ok h47 v oA logN st.acc.claims.a o.afterM t.maskCheck.fresh t.maskCheck.log hc.1
  have hh := checkOpening_mrun_ok h47 v oH logN (st.acc.claims.h ++ [logup]) o.afterA t.aVerify.fresh t.aVerify.log hc.2
  refine ⟨t, ht, ha.1, hh.1, ha.2.2.1, hh.2.2.1, ?_, ?_⟩
  · have hr := ht.2.2.1.2.2.1
    rw [hr]
    dsimp only [actualOps]
    have hk := cut_count_of_length v (ofOC (checkOpeningOC oA logN st.acc.claims.a o.afterM))
      t.maskCheck.count t.maskCheck.fresh t.maskCheck.log (st.acc.claims.a.length + oA.rows) ha.2.2.2
    rw [hk, ht.2.2.2.2.2.2.1, Nat.add_assoc]
  · have hr := ht.2.2.1.2.2.2.2.2.1
    rw [hr]
    dsimp only [actualOps]
    have hk := cut_count_of_length v (ofOC (checkOpeningOC oH logN (st.acc.claims.h ++ [logup]) o.afterA))
      t.aVerify.count t.aVerify.fresh t.aVerify.log ((st.acc.claims.h ++ [logup]).length + oH.rows) hh.2.2.2
    rw [hk, ht.2.2.2.2.2.2.2.2.1, Nat.add_assoc]

end Actual

/-- A finite fresh block, used to distinguish phase lengths in the fixture. -/
def fixtureBlock {α : Type} : ℕ → α → TOC ℕ Dig α
  | 0, a => ret a
  | k + 1, a => .fresh (k + 1) fun _ => fixtureBlock k a

def fixtureMask : Block.MaskOpening := ⟨[], [], []⟩
def fixtureA : Block.OpeningZk := ⟨[[Fp2.one]], [], []⟩
def fixtureH : Block.OpeningZk := ⟨[[Fp2.zero]], [Fp2.one], []⟩
def fixtureAfterM : Tr := ⟨zeroDig, 7, none⟩
def fixtureAfterA : Tr := ⟨zeroDig, 11, none⟩
def fixtureAfterH : Tr := ⟨zeroDig, 13, none⟩

/-- The full eight-phase skeleton includes replay and distinct check lengths. -/
def fixtureOps (rejectA : Bool) : Ops ℕ Unit where
  badFns := false
  badOut := false
  mask := fixtureBlock 2 ()
  maskValue _ := fixtureMask
  maskCheck _ _ := .again 0 88 fun _ => fixtureBlock 1 (.ok fixtureAfterM)
  aCheck _ := fixtureBlock 3 (if rejectA then .error "fixture A refusal" else .ok ())
  aOpen _ _ _ := fixtureBlock 1 (.ok fixtureA)
  aVerify _ _ _ _ := fixtureBlock 1 (.ok fixtureAfterA)
  hCheck _ := fixtureBlock 2 (.ok ())
  hOpen _ _ _ := fixtureBlock 1 (.ok fixtureH)
  hVerify _ _ _ _ := .again 0 88 fun _ => ret (.ok fixtureAfterH)

def fixtureOpened : Opened := ⟨fixtureMask, fixtureA, fixtureH, fixtureAfterM, fixtureAfterA, fixtureAfterH⟩
def fixtureInfo : OpenMAHI := ⟨100, 102, 103, 107, 108, 111⟩

theorem fixture_accept :
    (mrun (fun _ => zeroDig) (form (fixtureOps false) 100) 7 [88, 89]).1 =
      .ok (fixtureOpened, fixtureInfo) := by rfl

theorem fixture_fresh_length :
    (mrun (fun _ => zeroDig) (form (fixtureOps false) 100) 7 [88, 89]).2.length = 13 := by rfl

/-- The check cursors come from the exported record, even when lexical count,
model position and initial log length are all different. -/
theorem fixture_trace :
    ∃ t : Trace ℕ Unit, TraceAt (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89] fixtureOpened fixtureInfo t ∧
      t.maskCheck.fresh = 10 ∧ t.aVerify.fresh = 15 := by
  obtain ⟨t, ht⟩ := form_ok_trace (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89]
    fixtureOpened fixtureInfo fixture_accept
  have hp := trace_positions (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89] fixtureOpened fixtureInfo t ht
  have ha := hp.2.2.1
  have hh := hp.2.2.2
  norm_num [fixtureInfo] at ha hh
  exact ⟨t, ht, ha, hh⟩

/-- Without synchronization, replacing a fresh position by the exported
lexical count changes the address. -/
theorem fixture_unsynchronized :
    ∃ t : Trace ℕ Unit, TraceAt (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89] fixtureOpened fixtureInfo t ∧
      t.maskCheck.fresh ≠ fixtureInfo.cA1 := by
  obtain ⟨t, ht, ha, _⟩ := fixture_trace
  refine ⟨t, ht, ?_⟩
  change t.maskCheck.fresh ≠ 103
  omega

/-- A refused A check prevents the later opening and H phases from running. -/
theorem fixture_refusal :
    (mrun (fun _ => zeroDig) (form (fixtureOps true) 100) 7 [88, 89]).1 = .error "fixture A refusal" ∧
    (mrun (fun _ => zeroDig) (form (fixtureOps true) 100) 7 [88, 89]).2.length = 8 := by
  exact ⟨rfl, rfl⟩

theorem fixture_bad_functionals :
    (mrun (fun _ => zeroDig) (form {fixtureOps false with badFns := true} 100) 7 [88, 89]).1 =
      .error "classifier stage functional count" ∧
    (mrun (fun _ => zeroDig) (form {fixtureOps false with badFns := true} 100) 7 [88, 89]).2.length = 2 := by
  exact ⟨rfl, rfl⟩

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (fixtureOps false).badFns = false ∧ (fixtureOps false).badOut = false ∧ (100 : ℕ) ≠ 7
  honestAccepts _ :=
    (∃ t : Trace ℕ Unit, TraceAt (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89] fixtureOpened fixtureInfo t ∧
      t.maskCheck.fresh = 10 ∧ t.aVerify.fresh = 15) ∧
    (∃ t : Trace ℕ Unit, TraceAt (fun _ => zeroDig) (fixtureOps false) 100 7 [88, 89] fixtureOpened fixtureInfo t ∧
      t.maskCheck.fresh ≠ fixtureInfo.cA1) ∧
    (mrun (fun _ => zeroDig) (form (fixtureOps false) 100) 7 [88, 89]).2.length = 13 ∧
    ((mrun (fun _ => zeroDig) (form (fixtureOps true) 100) 7 [88, 89]).1 = .error "fixture A refusal" ∧
      (mrun (fun _ => zeroDig) (form (fixtureOps true) 100) 7 [88, 89]).2.length = 8) ∧
    ((mrun (fun _ => zeroDig) (form {fixtureOps false with badFns := true} 100) 7 [88, 89]).1 =
        .error "classifier stage functional count" ∧
      (mrun (fun _ => zeroDig) (form {fixtureOps false with badFns := true} 100) 7 [88, 89]).2.length = 2)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl, by decide⟩, fixture_trace, fixture_unsynchronized, fixture_fresh_length, fixture_refusal, fixture_bad_functionals⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenTrace
