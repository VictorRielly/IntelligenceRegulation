/-
Accepted deployed fixed-schedule opening phases expose their actual M/A/H
program results at the static cuts. The trace contains values only.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPcsProg
import ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageShape

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.HonestOpen (Table MTable)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)

/-- The three original program bodies, with no proof fields. -/
structure Ops (Q : Type) where
  m : PProg Q Dig (Block.MaskOpening × Tr)
  a : Tr → PProg Q Dig (Option Block.OpeningZk × Tr)
  h : Bool → Tr → PProg Q Dig (Option Block.OpeningZk × Tr)

/-- Raw results at the three actual cuts. -/
structure Cuts where
  m : Block.MaskOpening × Tr
  a : Option Block.OpeningZk × Tr
  h : Option Block.OpeningZk × Tr

def cuts {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la : ℕ) : Cuts :=
  let rm := p.m.res H v base
  let ra := (p.a rm.2).res H v (base + lm)
  let rh := (p.h ra.1.isSome ra.2).res H v (base + lm + la)
  ⟨rm, ra, rh⟩

/-- The unchanged three-bind assembly of the opening phase. -/
def form {Q : Type} (p : Ops Q) : PProg Q Dig (Option OwnedEndpoints.Opened × Tr) :=
  p.m.andThen fun rm =>
  (p.a rm.2).andThen fun ra =>
  (p.h ra.1.isSome ra.2).andThen fun rh =>
  .ret (match ra.1, rh.1 with
    | some a, some h => some ⟨rm.1, a, h, rm.2, ra.2, rh.2⟩
    | _, _ => none, rh.2)

/-- Direct fixed-answer normalization; all three programs retain their lengths. -/
theorem form_res {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la lh : ℕ)
    (hm : p.m.PtLen lm) (ha : ∀ t, (p.a t).PtLen la) (hh : ∀ active t, (p.h active t).PtLen lh) :
    (form p).res H v base =
      let c := cuts p H v base lm la
      (match c.a.1, c.h.1 with
        | some a, some h => some ⟨c.m.1, a, h, c.m.2, c.a.2, c.h.2⟩
        | _, _ => none, c.h.2) := by
  unfold form
  rw [PProg.res_andThen H v p.m _ lm base hm]
  rw [PProg.res_andThen H v _ _ la (base + lm) (ha _)]
  rw [PProg.res_andThen H v _ _ lh (base + lm + la) (hh _ _)]
  rfl

/-- Operational conclusions are proved from success, not stored in `Cuts`. -/
def TraceOk (c : Cuts) (o : OwnedEndpoints.Opened) : Prop :=
  c.a.1 = some o.aProof ∧ c.h.1 = some o.hProof ∧ c.m.1 = o.maskProof ∧
    c.m.2 = o.afterM ∧ c.a.2 = o.afterA ∧ c.h.2 = o.afterH

theorem form_ok {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la lh : ℕ)
    (hm : p.m.PtLen lm) (ha : ∀ t, (p.a t).PtLen la) (hh : ∀ active t, (p.h active t).PtLen lh)
    (o : OwnedEndpoints.Opened) (hok : ((form p).res H v base).1 = some o) :
    TraceOk (cuts p H v base lm la) o := by
  rw [form_res p H v base lm la lh hm ha hh] at hok
  let c := cuts p H v base lm la
  change (match c.a.1, c.h.1 with
    | some a, some h => some ⟨c.m.1, a, h, c.m.2, c.a.2, c.h.2⟩
    | _, _ => none) = some o at hok
  change TraceOk c o
  cases hA : c.a.1 with
  | none => rw [hA] at hok; cases hok
  | some a =>
    cases hH : c.h.1 with
    | none => rw [hA, hH] at hok; cases hok
    | some h =>
      rw [hA, hH] at hok
      have ho := Option.some.inj hok
      cases ho
      exact ⟨hA, hH, rfl, rfl, rfl, rfl⟩

theorem form_a_ok {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la lh : ℕ)
    (hm : p.m.PtLen lm) (ha : ∀ t, (p.a t).PtLen la) (hh : ∀ active t, (p.h active t).PtLen lh)
    (o : OwnedEndpoints.Opened) (hok : ((form p).res H v base).1 = some o) :
    ((p.a (cuts p H v base lm la).m.2).res H v (base + lm)).1 = some o.aProof :=
  (form_ok p H v base lm la lh hm ha hh o hok).1

theorem form_h_ok {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la lh : ℕ)
    (hm : p.m.PtLen lm) (ha : ∀ t, (p.a t).PtLen la) (hh : ∀ active t, (p.h active t).PtLen lh)
    (o : OwnedEndpoints.Opened) (hok : ((form p).res H v base).1 = some o) :
    ((p.h true (cuts p H v base lm la).a.2).res H v (base + lm + la)).1 = some o.hProof := by
  have ht := form_ok p H v base lm la lh hm ha hh o hok
  have he : (cuts p H v base lm la).h =
      (p.h (cuts p H v base lm la).a.1.isSome (cuts p H v base lm la).a.2).res H v (base + lm + la) := rfl
  rw [ht.1] at he
  change (cuts p H v base lm la).h =
    (p.h true (cuts p H v base lm la).a.2).res H v (base + lm + la) at he
  rw [← he]
  exact ht.2.1

theorem trace_h_ok {Q : Type} (p : Ops Q) (H : Q → Dig) (v : ℕ → Dig) (base lm la : ℕ)
    (o : OwnedEndpoints.Opened) (ht : TraceOk (cuts p H v base lm la) o) :
    ((p.h true (cuts p H v base lm la).a.2).res H v (base + lm + la)).1 = some o.hProof := by
  have he : (cuts p H v base lm la).h =
      (p.h (cuts p H v base lm la).a.1.isSome (cuts p H v base lm la).a.2).res H v (base + lm + la) := rfl
  rw [ht.1] at he
  change (cuts p H v base lm la).h =
    (p.h true (cuts p H v base lm la).a.2).res H v (base + lm + la) at he
  rw [← he]
  exact ht.2.1

/-- The original pre-opener active flag, including both refusal checks. -/
def aActive (active : Bool) (nF : ℕ) (outStage : Bool) (st : SlotCursor) : Bool :=
  (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) && !(outStage && !st.acc.claims.out.isEmpty)

theorem aActive_ok (active : Bool) (nF : ℕ) (outStage : Bool) (st : SlotCursor)
    (h : aActive active nF outStage st = true) :
    active = true ∧ (st.acc.fs ++ st.acc.hostFs).length = nF ∧
      (outStage && !st.acc.claims.out.isEmpty) = false := by
  simp only [aActive, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  cases he : (outStage && !st.acc.claims.out.isEmpty) with
  | false => rfl
  | true =>
    have hn := h.2
    rw [he] at hn
    cases hn

noncomputable def actualOps {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor) : Ops (QB L) where
  m := zkBMaskFixedProg L hL JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M S treeM (st.acc.fs ++ st.acc.hostFs) st.tr
  a t := openingAuditFixedProg L hL JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA treeA
    (aActive active nF outStage st) (openingHdrOk gA prm.logCols st.acc.claims.a) st.acc.claims.a t
  h act t := openingAuditFixedProg L hL JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH treeH
    act (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup])) (st.acc.claims.h ++ [logup]) t

theorem actual_form {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor) :
    openMAHFixedProg L hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st =
      form (actualOps hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
        gA gH M TA TH treeM treeA treeH nF outStage logup active st) := rfl

theorem actual_success {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st).res H v base).1 = some o) :
    TraceOk (cuts (actualOps hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st) H v base (zkBMaskFixedLen S)
      (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ)) o := by
  rw [actual_form] at hok
  apply form_ok _ H v base (zkBMaskFixedLen S)
    (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) (openingAuditFixedLen nClaimsH rowsH nGroupsH prm.nQ)
    ?_ ?_ ?_ o hok
  · exact B1StageShape.zkBMaskFixedProg_ptLen L hL JTrTag.stage.key U hbij _ M S treeM _ st.tr
  · intro t
    exact B1StageShape.openingAuditFixedProg_ptLen L hL JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA treeA _ _ _ t
  · intro act t
    exact B1StageShape.openingAuditFixedProg_ptLen L hL JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH treeH act _ _ t

/-- The actual accepted audit, raw count, declared groups and coefficient guard. -/
def AuditAt (g : OpenGeom) (logN : ℕ) (cl : List Block.ZClaim) (nClaims rows : ℕ)
    (v : ℕ → Dig) (base : ℕ) : Prop :=
  cl.length = nClaims ∧ auditClaims cl (2 ^ logN) g.rows g.siteRows g.sumRows g.prox = .ok () ∧
    (∃ gs, openingGroupsAt cl logN = .ok gs ∧ gs.length = g.groups) ∧
    openingAuditOk (SolB1DFixedDraws.fpVec v base nClaims)
      (SolB1DFixedDraws.fpVec v (base + nClaims) rows) g.rows g.prox = true

/-- Whole ACTUAL phase success supplies both actual audits at their static
cuts, and every original pre-opener refusal check. -/
theorem actual_metadata {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st).res H v base).1 = some o) :
    (active = true ∧ (st.acc.fs ++ st.acc.hostFs).length = nF ∧
      (outStage && !st.acc.claims.out.isEmpty) = false) ∧
    AuditAt gA prm.logCols st.acc.claims.a nClaimsA rowsA v (base + zkBMaskFixedLen S) ∧
    AuditAt gH prm.logCols (st.acc.claims.h ++ [logup]) nClaimsH rowsH v
      (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) := by
  let p := actualOps hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
    gA gH M TA TH treeM treeA treeH nF outStage logup active st
  let c := cuts p H v base (zkBMaskFixedLen S) (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ)
  have ht := actual_success hL U hbij prm depth S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
    gA gH M TA TH treeM treeA treeH nF outStage logup active st H v base o hok
  change TraceOk c o at ht
  have ha : ((p.a c.m.2).res H v (base + zkBMaskFixedLen S)).1 = some o.aProof := ht.1
  have hh := trace_h_ok p H v base (zkBMaskFixedLen S)
    (openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) o ht
  dsimp only [p, actualOps] at ha hh
  have qa := SolB1DPcsProg.opening_metadata hL JTrTag.stage.key prm depth nClaimsA rowsA nGroupsA gA TA treeA
    (aActive active nF outStage st) st.acc.claims.a c.m.2 H v (base + zkBMaskFixedLen S) o.aProof ha
  have qh := SolB1DPcsProg.opening_metadata hL JTrTag.stage.key prm depth nClaimsH rowsH nGroupsH gH TH treeH
    true (st.acc.claims.h ++ [logup]) c.a.2 H v
    (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA prm.nQ) o.hProof hh
  exact ⟨aActive_ok active nF outStage st qa.1, qa.2, qh.2⟩

/-- Both complete original wire openings, from whole ACTUAL phase success. -/
theorem actual_values {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL U hbij shdP_stgPrm 14 S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st).res H v base).1 = some o) :
    let ba := base + zkBMaskFixedLen S
    let bh := ba + openingAuditFixedLen nClaimsA rowsA nGroupsA shdP_stgPrm.nQ
    o.aProof = SolB1DAHOpen.tableOpen rowsA TA st.acc.claims.a
      (SolB1DFixedDraws.fpVec v ba nClaimsA) (SolB1DFixedDraws.fpVec v (ba + nClaimsA) rowsA)
      (SolB1DFixedDraws.indices v (ba + nClaimsA + rowsA + nGroupsA + 1)) treeA ∧
    o.hProof = SolB1DAHOpen.tableOpen rowsH TH (st.acc.claims.h ++ [logup])
      (SolB1DFixedDraws.fpVec v bh nClaimsH) (SolB1DFixedDraws.fpVec v (bh + nClaimsH) rowsH)
      (SolB1DFixedDraws.indices v (bh + nClaimsH + rowsH + nGroupsH + 1)) treeH := by
  let p := actualOps hL U hbij shdP_stgPrm 14 S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
    gA gH M TA TH treeM treeA treeH nF outStage logup active st
  let c := cuts p H v base (zkBMaskFixedLen S) (openingAuditFixedLen nClaimsA rowsA nGroupsA shdP_stgPrm.nQ)
  have ht := actual_success hL U hbij shdP_stgPrm 14 S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH
    gA gH M TA TH treeM treeA treeH nF outStage logup active st H v base o hok
  change TraceOk c o at ht
  have ha : ((p.a c.m.2).res H v (base + zkBMaskFixedLen S)).1 = some o.aProof := ht.1
  have hh := trace_h_ok p H v base (zkBMaskFixedLen S)
    (openingAuditFixedLen nClaimsA rowsA nGroupsA shdP_stgPrm.nQ) o ht
  dsimp only [p, actualOps] at ha hh
  have qa := SolB1DPcsProg.stage_opening_ok hL JTrTag.stage.key nClaimsA rowsA nGroupsA gA TA treeA
    (aActive active nF outStage st) _ st.acc.claims.a c.m.2 H v (base + zkBMaskFixedLen S) o.aProof ha
  have qh := SolB1DPcsProg.stage_opening_ok hL JTrTag.stage.key nClaimsH rowsH nGroupsH gH TH treeH
    true _ (st.acc.claims.h ++ [logup]) c.a.2 H v
    (base + zkBMaskFixedLen S + openingAuditFixedLen nClaimsA rowsA nGroupsA shdP_stgPrm.nQ) o.hProof hh
  exact ⟨qa.2, qh.2⟩

/-- Every endpoint draw address follows the ACTUAL phase's fixed lengths. -/
def phaseDraws (v : ℕ → Dig) (base S nClaimsA rowsA nGroupsA nClaimsH rowsH nGroupsH : ℕ) : SolB1DAHData.AHDraws :=
  let ba := base + zkBMaskFixedLen S
  let bh := ba + openingAuditFixedLen nClaimsA rowsA nGroupsA shdP_stgPrm.nQ
  { idxA := SolB1DFixedDraws.indices v (ba + nClaimsA + rowsA + nGroupsA + 1)
    idxH := SolB1DFixedDraws.indices v (bh + nClaimsH + rowsH + nGroupsH + 1)
    lamsA := SolB1DFixedDraws.fpVec v ba nClaimsA
    lamsH := SolB1DFixedDraws.fpVec v bh nClaimsH
    proxA := SolB1DFixedDraws.fpVec v (ba + nClaimsA) rowsA
    proxH := SolB1DFixedDraws.fpVec v (bh + nClaimsH) rowsH }

open ZK60.ProtocolClassify
open ZK60.HonestShieldU1
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DAHData (inputSum outputSum)

/-- Native input data from whole ACTUAL phase success, with no separate
reference acceptance, audit, guard or H-length premise. -/
noncomputable def inputDataFromPhase {L : ℕ} (hL : 2 ^ 20 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (wd : Dig) (row : ℕ) (ch : List Fp2) (hV : R.inp.V = 131072) (verdict : ℕ)
    (S gA gH nF : ℕ) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (outStage : Bool) (logup : Block.ZClaim)
    (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (refA refH : List Block.ZClaim)
    (hpA : SolB1DClaimChecks.claimParts st.acc.claims.a = SolB1DClaimChecks.claimParts refA)
    (hpH : SolB1DClaimChecks.claimParts (st.acc.claims.h ++ [logup]) = SolB1DClaimChecks.claimParts (refH ++ [inputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 S 3 41 gA 4 76 gH
      (SolB1DCheckDraws.inputAGeom gA) (SolB1DCheckDraws.inputHGeom gH) M TA TH treeM treeA treeH nF
      outStage logup active st).res H v base).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_incASpec, shdP_incHSpec⟩ 256 256 := by
  have hm := actual_metadata hL shdP_U shdP_hbij shdP_stgPrm 14 S 3 41 gA 4 76 gH
    (SolB1DCheckDraws.inputAGeom gA) (SolB1DCheckDraws.inputHGeom gH) M TA TH treeM treeA treeH nF
    outStage logup active st H v base o hok
  have ha := hm.2.1.2.1
  have hh := hm.2.2.2.1
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpA] at ha
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpH] at hh
  have hl := SolB1DClaimChecks.claimParts_length hpH
  have hlen : (refH ++ [inputSum]).length = 4 := hl.symm.trans hm.2.2.1
  exact SolB1DAHData.inputData tag R wd row ch hV verdict (phaseDraws v base S 3 41 gA 4 76 gH)
    refA refH hlen ha hh hm.2.1.2.2.2 hm.2.2.2.2.2

/-- The output factory derives its ten-claim H length in the same way. -/
noncomputable def outputDataFromPhase {L : ℕ} (hL : 2 ^ 20 ≤ L) (tag : MTag)
    (R : ClassifyRunPublicP shieldS0) (hout : R.out.Valid) (wd : Dig) (row verdict : ℕ) (gamma alpha : Fp2)
    (S gA gH nF : ℕ) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels 14) (outStage : Bool) (logup : Block.ZClaim)
    (active : Bool) (st : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (refA refH : List Block.ZClaim)
    (hpA : SolB1DClaimChecks.claimParts st.acc.claims.a = SolB1DClaimChecks.claimParts refA)
    (hpH : SolB1DClaimChecks.claimParts (st.acc.claims.h ++ [logup]) = SolB1DClaimChecks.claimParts (refH ++ [outputSum]))
    (hok : ((openMAHFixedProg L hL shdP_U shdP_hbij shdP_stgPrm 14 S 29 76 gA 10 38 gH
      (SolB1DCheckDraws.outputAGeom gA) (SolB1DCheckDraws.outputHGeom gH) M TA TH treeM treeA treeH nF
      outStage logup active st).res H v base).1 = some o) :
    PcsAHData GF shdP_K (AdmissibleFor R verdict) ⟨shdP_outcASpec, shdP_outcHSpec⟩ 256 256 := by
  have hm := actual_metadata hL shdP_U shdP_hbij shdP_stgPrm 14 S 29 76 gA 10 38 gH
    (SolB1DCheckDraws.outputAGeom gA) (SolB1DCheckDraws.outputHGeom gH) M TA TH treeM treeA treeH nF
    outStage logup active st H v base o hok
  have ha := hm.2.1.2.1
  have hh := hm.2.2.2.1
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpA] at ha
  rw [SolB1DClaimChecks.auditClaims_parts _ _ hpH] at hh
  have hl := SolB1DClaimChecks.claimParts_length hpH
  have hlen : (refH ++ [outputSum]).length = 10 := hl.symm.trans hm.2.2.1
  exact SolB1DAHData.outputData tag R hout wd row verdict gamma alpha (phaseDraws v base S 29 76 gA 10 38 gH)
    refA refH hlen ha hh hm.2.1.2.2.2 hm.2.2.2.2.2

/-- Small phase fixture: each call consumes one point even after refusal. -/
def fixtureOps (acceptA : Bool) : Ops ℕ where
  m := .pt 0 fun d => .ret (⟨[], [], []⟩, ⟨d, 7, none⟩)
  a _ := .pt 1 fun d => .ret (if acceptA then some ⟨[], [], []⟩ else none, ⟨d, 9, none⟩)
  h active _ := .pt 2 fun d => .ret (if active then some ⟨[], [], []⟩ else none, ⟨d, 11, none⟩)

def fixtureOpened (v : ℕ → Dig) (base : ℕ) : OwnedEndpoints.Opened :=
  ⟨⟨[], [], []⟩, ⟨[], [], []⟩, ⟨[], [], []⟩,
    ⟨v base, 7, none⟩, ⟨v (base + 1), 9, none⟩, ⟨v (base + 1 + 1), 11, none⟩⟩

theorem fixture_m_len (acceptA : Bool) : (fixtureOps acceptA).m.PtLen 1 :=
  ⟨0, rfl, fun _ => rfl⟩

theorem fixture_a_len (acceptA : Bool) (t : Tr) : ((fixtureOps acceptA).a t).PtLen 1 :=
  ⟨0, rfl, fun _ => rfl⟩

theorem fixture_h_len (acceptA active : Bool) (t : Tr) : ((fixtureOps acceptA).h active t).PtLen 1 :=
  ⟨0, rfl, fun _ => rfl⟩

theorem fixture_accepts (H : ℕ → Dig) (v : ℕ → Dig) (base : ℕ) :
    (form (fixtureOps true)).res H v base =
      (some (fixtureOpened v base), ⟨v (base + 1 + 1), 11, none⟩) := rfl

/-- A failure retains the final H call and its third fixed answer. -/
theorem fixture_refuses (H : ℕ → Dig) (v : ℕ → Dig) (base : ℕ) :
    (form (fixtureOps false)).res H v base =
      (none, ⟨v (base + 1 + 1), 11, none⟩) := rfl

theorem fixture_trace (H : ℕ → Dig) (v : ℕ → Dig) (base : ℕ) :
    TraceOk (cuts (fixtureOps true) H v base 1 1) (fixtureOpened v base) :=
  form_ok (fixtureOps true) H v base 1 1 1 (fixture_m_len true) (fixture_a_len true)
    (fixture_h_len true) (fixtureOpened v base) (congrArg Prod.fst (fixture_accepts H v base))

def fixtureCursor : SlotCursor :=
  ⟨[], {}, [], SolB1DFixedDraws.fixtureTr, ⟨0, []⟩, []⟩

theorem fixture_flags :
    aActive true 0 true fixtureCursor = true ∧
    aActive true 1 true fixtureCursor = false ∧
    aActive false 0 true fixtureCursor = false := by decide +kernel

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (fixtureOps true).m.PtLen 1 ∧
    (∀ t, ((fixtureOps true).a t).PtLen 1) ∧
    (∀ active t, ((fixtureOps true).h active t).PtLen 1)
  honestAccepts _ := (∀ H v base,
    (form (fixtureOps true)).res H v base =
      (some (fixtureOpened v base), ⟨v (base + 1 + 1), 11, none⟩)) ∧
    (∀ H v base, (form (fixtureOps false)).res H v base =
      (none, ⟨v (base + 1 + 1), 11, none⟩)) ∧
    (∀ H v base, TraceOk (cuts (fixtureOps true) H v base 1 1) (fixtureOpened v base)) ∧
    aActive true 0 true fixtureCursor = true ∧
    aActive true 1 true fixtureCursor = false ∧
    aActive false 0 true fixtureCursor = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨fixture_m_len true, fixture_a_len true, fixture_h_len true⟩,
    fixture_accepts, fixture_refuses, fixture_trace, fixture_flags⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg
