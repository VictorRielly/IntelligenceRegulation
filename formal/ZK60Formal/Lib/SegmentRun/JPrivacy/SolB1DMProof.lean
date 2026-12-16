/-
Exact original fixed-answer mask opening values and opening-phase
transcripts, with cached mask paths kept in the original sample order.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenTotal
import ZK60Formal.HonestShieldZKSegView
import ZK60Formal.HonestShieldZKTraceExtract
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPhaseValues
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.Circuit (GF)
open Polynomial
open ZK60.HonestOpen
open ZK60.ProtocolClassify (shdP_K shdP_U shdP_hbij StgSame abLabShape)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor)
open ZK60.Lib.SegmentRun.JPrivacy.B1SliceCore (JTrTag)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (openMAHFixedProg)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DOpenProg (actual_success actualOps cuts)

/-- Fixed-answer transcript update for a vector of challenge squeezes. -/
def vecAfter (v : ℕ → Dig) (key : Option Dig) (base n : ℕ) (t : Tr) : Tr :=
  if n = 0 then t else ⟨v (base + n - 1),t.counter + UInt64.ofNat n,key⟩

def absorbAfter (v : ℕ → Dig) (key : Option Dig) (base : ℕ) (t : Tr) : Tr :=
  ⟨v base,t.counter,key⟩

/-- The original mask opener's ending transcript, with no table or
functional-value input. Absorbs retain the challenge counter. -/
def maskAfter (v : ℕ → Dig) (key : Option Dig) (base S : ℕ) (t : Tr) : Tr :=
  let th := vecAfter v key base 1 t
  let tq := absorbAfter v key (base + 1) th
  let tr := vecAfter v key (base + 1 + 1) (2 * S + 2) tq
  let tp := absorbAfter v key (base + 1 + 1 + (2 * S + 2)) tr
  vecAfter v key (base + 1 + 1 + (2 * S + 2) + 1) ((mQ + 3) / 4) tp

/-- The original PCS opener's ending transcript, independent of the
acceptance branch, native table and transmitted values. -/
def pcsAfter (v : ℕ → Dig) (key : Option Dig) (base nClaims rows nGroups nQ : ℕ) (t : Tr) : Tr :=
  let tl := vecAfter v key base nClaims t
  let tr := vecAfter v key (base + nClaims) rows tl
  let tg := if nGroups = 0 then tr else absorbAfter v key (base + nClaims + rows + nGroups - 1) tr
  let tp := absorbAfter v key (base + nClaims + rows + nGroups) tg
  vecAfter v key (base + nClaims + rows + nGroups + 1) ((nQ + 3) / 4) tp

/-- The original complete mask wire value, including raw repeated columns. -/
noncomputable def maskValue {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12)
    (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) : Block.MaskOpening :=
  let qw := if active then polyWords U hbij
    (qPoly U (algebraMap GF K (rootFp 9).toGF) M S (fs.map toMF) ((challengeFp2Of (v base)).toK U)) else []
  let pw := if active then polyWords U hbij (pPoly U M S (fpVec v (base + 1 + 1) (2 * S + 2))) else []
  let idx := idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map
    (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k)))
  ⟨qw,pw,idx.map (fun j => ofOCol (j,mCol S (cosetPt (rootFp 12)) M j,M.salts j,tree.pathD j))⟩

/-- Direct evaluation of the actual fixed program, including refused flags;
no oracle-realizability or ordinary-run conversion is used. -/
theorem mask_programme_res {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (active : Bool) (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Block.MaskFunctional) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    (zkBMaskFixedProg L hL key U hbij active M S tree fs t).res H v base =
      (maskValue U hbij active M S tree fs v base,maskAfter v key base S t) := by
  unfold zkBMaskFixedProg
  rw [PProg.res_andThen H v _ _ 1 base (trChallengeFp2Keyed_ptLen L (by omega) key t),
    B1PackRes.trChallengeFp2Keyed_res L (by omega) key t H v base]
  rw [PProg.res_andThen H v _ _ 1 (base + 1) (trAbsorbFp2Keyed_ptLen L hL key _ _ _ _),
    trAbsorbFp2Keyed_res L hL key _ _ _ _ H v (base + 1)]
  rw [PProg.res_andThen H v _ _ (2 * S + 2) (base + 1 + 1) (trChallengeFp2VecKeyed_ptLen L (by omega) key _ _),
    B1PackRes.trChallengeFp2VecKeyed_res L (by omega) key H v (2 * S + 2) _ (base + 1 + 1)]
  rw [PProg.res_andThen H v _ _ 1 (base + 1 + 1 + (2 * S + 2)) (trAbsorbFp2Keyed_ptLen L hL key _ _ _ _),
    trAbsorbFp2Keyed_res L hL key _ _ _ _ H v (base + 1 + 1 + (2 * S + 2))]
  rw [PProg.res_andThen H v _ _ ((mQ + 3) / 4) (base + 1 + 1 + (2 * S + 2) + 1)
    (trSqueezeVecKeyed_ptLen L (by omega) key _ _),
    B1PackRes.trSqueezeVecKeyed_res L (by omega) key H v ((mQ + 3) / 4) _ (base + 1 + 1 + (2 * S + 2) + 1)]
  dsimp only [PProg.res]
  unfold maskValue maskAfter vecAfter absorbAfter fpVec
  simp only [Nat.add_sub_cancel,show UInt64.ofNat 1 = 1 from rfl,Nat.one_ne_zero,↓reduceIte]

theorem maskValue_q_length {K : Type} [Field K] [Algebra GF K]
    (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Block.MaskFunctional)
    (v : ℕ → Dig) (base : ℕ) : (maskValue U hbij true M S tree fs v base).q.length = 2 * mMsg := by
  dsimp only [maskValue]
  exact polyWords_length U hbij _

theorem mask_programme_q_length {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (M : MTable) (S : ℕ) (tree : MerkleLevels 12) (fs : List Block.MaskFunctional) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((zkBMaskFixedProg L hL key U hbij true M S tree fs t).res H v base).1.q.length = 2 * mMsg :=
  (congrArg (fun r : Block.MaskOpening × Tr => r.1.q.length)
    (mask_programme_res hL key U hbij true M S tree fs t H v base)).trans (maskValue_q_length U hbij M S tree fs v base)

theorem pcs_programme_after {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (prm : PcsPrm) (depth nClaims rows nGroups : ℕ) (g : OpenGeom)
    (T : Table) (tree : MerkleLevels depth) (active hdr : Bool) (cl : List Block.ZClaim) (t : Tr)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) :
    ((openingAuditFixedProg L hL key prm depth nClaims rows nGroups g T tree active hdr cl t).res H v base).2 =
      pcsAfter v key base nClaims rows nGroups prm.nQ t := by
  unfold openingAuditFixedProg
  rw [PProg.res_andThen H v _ _ nClaims base (trChallengeFp2VecKeyed_ptLen L (by omega) key _ _),
    B1PackRes.trChallengeFp2VecKeyed_res L (by omega) key H v nClaims t base]
  rw [PProg.res_andThen H v _ _ rows (base + nClaims) (trChallengeFp2VecKeyed_ptLen L (by omega) key _ _),
    B1PackRes.trChallengeFp2VecKeyed_res L (by omega) key H v rows _ (base + nClaims)]
  rw [PProg.res_andThen H v _ _ nGroups (base + nClaims + rows) (trAbsorbVecsFixed_ptLen L hL key _ _ _),
    B1PackRes.trAbsorbVecsFixed_res L hL key H v nGroups _ _ (base + nClaims + rows)]
  rw [PProg.res_andThen H v _ _ 1 (base + nClaims + rows + nGroups) (trAbsorbFp2Keyed_ptLen L hL key _ _ _ _),
    trAbsorbFp2Keyed_res L hL key _ _ _ _ H v (base + nClaims + rows + nGroups)]
  rw [PProg.res_andThen H v _ _ ((prm.nQ + 3) / 4) (base + nClaims + rows + nGroups + 1)
    (trSqueezeVecKeyed_ptLen L (by omega) key _ _),
    B1PackRes.trSqueezeVecKeyed_res L (by omega) key H v ((prm.nQ + 3) / 4) _ (base + nClaims + rows + nGroups + 1)]
  dsimp only [PProg.res]
  rfl

theorem vecAfter_counter (v : ℕ → Dig) (key : Option Dig) (base n : ℕ) (t : Tr) :
    (vecAfter v key base n t).counter = t.counter + UInt64.ofNat n := by
  by_cases hz : n = 0
  · subst n
    change t.counter = t.counter + 0
    exact (UInt64.add_zero t.counter).symm
  · rw [vecAfter,ite_eq_right hz]

/-- At positive query count, equality of incoming counters suffices for
the complete ending transcript, irrespective of incoming roots and keys. -/
theorem pcsAfter_counter_congr (v : ℕ → Dig) (key : Option Dig) (base nClaims rows nGroups nQ : ℕ)
    (hq : 0 < nQ) (t₁ t₂ : Tr) (hc : t₁.counter = t₂.counter) :
    pcsAfter v key base nClaims rows nGroups nQ t₁ = pcsAfter v key base nClaims rows nGroups nQ t₂ := by
  have hn : (nQ + 3) / 4 ≠ 0 := by omega
  unfold pcsAfter
  by_cases hl : nClaims = 0 <;> by_cases hr : rows = 0 <;> by_cases hg : nGroups = 0 <;>
    simp only [vecAfter,absorbAfter,ite_eq_right hn,hl,hr,hg,↓reduceIte,hc]

theorem maskAfter_counter_congr (v : ℕ → Dig) (key : Option Dig) (base S : ℕ)
    (t₁ t₂ : Tr) (hc : t₁.counter = t₂.counter) :
    maskAfter v key base S t₁ = maskAfter v key base S t₂ := by
  have hn : (mQ + 3) / 4 ≠ 0 := by decide
  have hs : 2 * S + 2 ≠ 0 := by omega
  simp only [maskAfter,vecAfter,absorbAfter,ite_eq_right hn,ite_eq_right hs,Nat.one_ne_zero,↓reduceIte,hc]


structure PhaseTails where
  afterM : Tr
  afterA : Tr
  afterH : Tr

def phaseTails (v : ℕ → Dig) (base S nA rowsA gA nH rowsH gH nQ : ℕ) (t : Tr) : PhaseTails :=
  let tm := maskAfter v JTrTag.stage.key base S t
  let ta := pcsAfter v JTrTag.stage.key (base + zkBMaskFixedLen S) nA rowsA gA nQ tm
  let th := pcsAfter v JTrTag.stage.key (base + zkBMaskFixedLen S + openingAuditFixedLen nA rowsA gA nQ)
    nH rowsH gH nQ ta
  ⟨tm,ta,th⟩

theorem phaseTails_counter_congr (v : ℕ → Dig) (base S nA rowsA gA nH rowsH gH nQ : ℕ)
    (t₁ t₂ : Tr) (hc : t₁.counter = t₂.counter) :
    phaseTails v base S nA rowsA gA nH rowsH gH nQ t₁ = phaseTails v base S nA rowsA gA nH rowsH gH nQ t₂ := by
  unfold phaseTails
  rw [maskAfter_counter_congr v JTrTag.stage.key base S t₁ t₂ hc]

/-- All three complete after-transcripts from original phase acceptance;
native opening values and private functional values do not enter them. -/
theorem actual_phase_tails {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nA rowsA ngA nH rowsH ngH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL U hbij prm depth S nA rowsA ngA nH rowsH ngH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st).res H v base).1 = some o) :
    (⟨o.afterM,o.afterA,o.afterH⟩ : PhaseTails) = phaseTails v base S nA rowsA ngA nH rowsH ngH prm.nQ st.tr := by
  let p := actualOps hL U hbij prm depth S nA rowsA ngA nH rowsH ngH gA gH M TA TH
    treeM treeA treeH nF outStage logup active st
  let c := cuts p H v base (zkBMaskFixedLen S) (openingAuditFixedLen nA rowsA ngA prm.nQ)
  have ht := actual_success hL U hbij prm depth S nA rowsA ngA nH rowsH ngH gA gH M TA TH
    treeM treeA treeH nF outStage logup active st H v base o hok
  change SolB1DOpenProg.TraceOk c o at ht
  have hm : c.m.2 = maskAfter v JTrTag.stage.key base S st.tr :=
    congrArg Prod.snd (mask_programme_res hL JTrTag.stage.key U hbij
      (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M S treeM (st.acc.fs ++ st.acc.hostFs) st.tr H v base)
  have ha : c.a.2 = pcsAfter v JTrTag.stage.key (base + zkBMaskFixedLen S) nA rowsA ngA prm.nQ c.m.2 :=
    pcs_programme_after hL JTrTag.stage.key prm depth nA rowsA ngA gA TA treeA
      (SolB1DOpenProg.aActive active nF outStage st) (openingHdrOk gA prm.logCols st.acc.claims.a)
      st.acc.claims.a c.m.2 H v (base + zkBMaskFixedLen S)
  have hh : c.h.2 = pcsAfter v JTrTag.stage.key
      (base + zkBMaskFixedLen S + openingAuditFixedLen nA rowsA ngA prm.nQ) nH rowsH ngH prm.nQ c.a.2 :=
    pcs_programme_after hL JTrTag.stage.key prm depth nH rowsH ngH gH TH treeH
      c.a.1.isSome (openingHdrOk gH prm.logCols (st.acc.claims.h ++ [logup]))
      (st.acc.claims.h ++ [logup]) c.a.2 H v
      (base + zkBMaskFixedLen S + openingAuditFixedLen nA rowsA ngA prm.nQ)
  unfold phaseTails
  simp only [PhaseTails.mk.injEq]
  refine ⟨ht.2.2.2.1.symm.trans hm,?_,?_⟩
  · rw [← ht.2.2.2.2.1,ha,hm]
  · rw [← ht.2.2.2.2.2,hh,ha,hm]

/-- Actual phase acceptance also supplies the original complete mask value;
the original pre-opener flag is proved active internally. -/
theorem actual_phase_mask {L : ℕ} (hL : 2 ^ 20 ≤ L)
    {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (prm : PcsPrm) (depth S nA rowsA ngA nH rowsH ngH : ℕ)
    (gA gH : OpenGeom) (M : MTable) (TA TH : Table)
    (treeM : MerkleLevels 12) (treeA treeH : MerkleLevels depth)
    (nF : ℕ) (outStage : Bool) (logup : Block.ZClaim) (active : Bool) (st : SlotCursor)
    (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : OwnedEndpoints.Opened)
    (hok : ((openMAHFixedProg L hL U hbij prm depth S nA rowsA ngA nH rowsH ngH
      gA gH M TA TH treeM treeA treeH nF outStage logup active st).res H v base).1 = some o) :
    o.maskProof = maskValue U hbij true M S treeM (st.acc.fs ++ st.acc.hostFs) v base := by
  have ht := actual_success hL U hbij prm depth S nA rowsA ngA nH rowsH ngH gA gH M TA TH
    treeM treeA treeH nF outStage logup active st H v base o hok
  have hg := (SolB1DOpenProg.actual_metadata hL U hbij prm depth S nA rowsA ngA nH rowsH ngH gA gH M TA TH
    treeM treeA treeH nF outStage logup active st H v base o hok).1
  have hm := congrArg Prod.fst (mask_programme_res hL JTrTag.stage.key U hbij
    (active && decide ((st.acc.fs ++ st.acc.hostFs).length = nF)) M S treeM (st.acc.fs ++ st.acc.hostFs) st.tr H v base)
  have hv := ht.2.2.1.symm.trans hm
  rw [hg.1,hg.2.1] at hv
  simpa using hv

/-- Canonical native mask table at the original segment's Level-2 coins. -/
noncomputable def nativeMTable (s : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec s)) : MTable :=
  mkMTable (shdSegNS s) (packSegMA s c) (c.1.2.2.1 true) (c.1.2.2.1 false)
    (c.1.2.2.2 true) (c.1.2.2.2 false) (extSalt c.2)

def maskSampleBase (base S : ℕ) : ℕ := base + 1 + 1 + (2 * S + 2) + 1

theorem maskValue_normal (M : MTable) (S : ℕ) (tree : MerkleLevels 12)
    (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) :
    maskValue shdP_U shdP_hbij true M S tree fs v base =
      ⟨polyWords shdP_U shdP_hbij (qPoly shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) M S
          (fs.map toMF) ((challengeFp2Of (v base)).toK shdP_U)),
        polyWords shdP_U shdP_hbij (pPoly shdP_U M S (fpVec v (base + 1 + 1) (2 * S + 2))),
        (idxsOf 12 v (maskSampleBase base S)).map
          (fun j => ofOCol (j,mCol S (cosetPt (rootFp 12)) M j,M.salts j,tree.pathD j))⟩ := by
  have hidx : idxOf mDom mQ ((List.range ((mQ + 3) / 4)).map
      (fun k => v (base + 1 + 1 + (2 * S + 2) + 1 + k))) = idxsOf 12 v (maskSampleBase base S) :=
    idxsOf_mDom v (maskSampleBase base S)
  unfold maskValue
  simp only [↓reduceIte]
  rw [hidx]


open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (sample sample_values)
open private polyWords_eq_of_coeff mCol_eq_mColFromView_of_rows
  from ZK60Formal.HonestShieldZKSegView

def maskIndices (v : ℕ → Dig) (base S : ℕ) : Fin 256 → Fin (2 ^ 12) :=
  sample (idxsOf 12 v (maskSampleBase base S)) (idxsOf_length 12 v _) (idxsOf_lt 12 v _)

theorem maskIndices_values (v : ℕ → Dig) (base S : ℕ) :
    List.ofFn (fun j => (maskIndices v base S j).val) = idxsOf 12 v (maskSampleBase base S) :=
  sample_values _ _ _

/-- Raw256 native query geometry; repeats remain separate coordinates. -/
noncomputable def maskPub256 (s : Fin 28) (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) :
    Hiding.MOpenPub GF 512 (shdSegNS s) 256 256 :=
  let P := segMOpenPub s fs (challengeFp2Of (v base)) (fpVec v (base + 1 + 1) (2 * shdSegNS s + 2)) [] (by simp)
  ⟨P.y,P.π,P.Wre,P.Wim,P.ρa,P.ρb,fun j => (cosetPt (rootFp 12) (maskIndices v base (shdSegNS s) j).val).toGF⟩

noncomputable def nativeMaskView (s : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec s))
    (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) : Hiding.MView GF 512 (shdSegNS s) 256 :=
  Hiding.mOpenView (7 : GF) (maskPub256 s fs v base) (by norm_num) (segMaskW s c.1.1) c.1.2

/-- Restore the full raw wire order directly from the fixed256 native view. -/
noncomputable def openMask256 (S : ℕ) (idx : Fin 256 → Fin (2 ^ 12)) (tree : MerkleLevels 12)
    (mv : Hiding.MView GF 512 S 256) (salt : Fin (2 ^ 12) → Dig) : Block.MaskOpening :=
  ⟨List.ofFn (fun k : Fin 1024 => ⟨Fp.ofGF (mv.1 k).1,Fp.ofGF (mv.1 k).2⟩),
    List.ofFn (fun k : Fin 1024 => ⟨Fp.ofGF (mv.2.1 k).1,Fp.ofGF (mv.2.1 k).2⟩),
    List.ofFn (fun j : Fin 256 => ofOCol ((idx j).val,mColFromView mv j,salt (idx j),tree.pathD (idx j).val))⟩

theorem openMask256_indices (S : ℕ) (idx : Fin 256 → Fin (2 ^ 12)) (tree : MerkleLevels 12)
    (mv : Hiding.MView GF 512 S 256) (salt : Fin (2 ^ 12) → Dig) :
    (openMask256 S idx tree mv salt).columns.map Block.Column.j = List.ofFn (fun j => (idx j).val) := by
  simp only [openMask256,List.map_ofFn,ofOCol]
  rfl

theorem openMask256_count (S : ℕ) (idx : Fin 256 → Fin (2 ^ 12)) (tree : MerkleLevels 12)
    (mv : Hiding.MView GF 512 S 256) (salt : Fin (2 ^ 12) → Dig) :
    (openMask256 S idx tree mv salt).columns.length = 256 := by
  simp only [openMask256,List.length_ofFn]

theorem maskOpening_mk_congr (q q' p p' : List Fp2) (cs cs' : List Block.Column)
    (hq : q = q') (hp : p = p') (hc : cs = cs') :
    (⟨q,p,cs⟩ : Block.MaskOpening) = ⟨q',p',cs'⟩ := by
  cases hq
  cases hp
  cases hc
  rfl

/-- Generic native geometry keeps coefficient and column conversion opaque
when the deployed public record is supplied by the consumer. -/
theorem maskValue_native_of_pub (s : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec s))
    (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) (tree : MerkleLevels 12)
    (P : Hiding.MOpenPub GF 512 (shdSegNS s) 256 256)
    (hy : P.y = fun i : Fin 512 => (rootFp 9).toGF ^ i.val)
    (hpi : ∀ t, P.π t = Hiding.mPadPos (shdP_L2_slot_bounds s t).2.2.2)
    (hW : ∀ (t : Fin (shdSegNS s)) (j : Fin 512), Hiding.fp2 shdP_U (P.Wre t j,P.Wim t j) =
      ZK60.Sound.mW 1 (wtOf shdP_U (fs.map toMF) (shdSegNS s)) ((challengeFp2Of (v base)).toK shdP_U) t j)
    (hra : ∀ (t : Fin (shdSegNS s)) (k : Bool), Hiding.fp2 shdP_U (P.ρa t k) =
      ((fpVec v (base + 1 + 1) (2 * shdSegNS s + 2)).getD (2 * t.val + if k then 0 else 1) Fp2.zero).toK shdP_U)
    (hrb : ∀ k : Bool, Hiding.fp2 shdP_U (P.ρb k) =
      ((fpVec v (base + 1 + 1) (2 * shdSegNS s + 2)).getD (2 * shdSegNS s + if k then 0 else 1) Fp2.zero).toK shdP_U)
    (hx : ∀ j : Fin 256, P.x j = (cosetPt (rootFp 12) (maskIndices v base (shdSegNS s) j).val).toGF) :
    maskValue shdP_U shdP_hbij true (nativeMTable s c) (shdSegNS s) tree fs v base =
      openMask256 (shdSegNS s) (maskIndices v base (shdSegNS s)) tree
        (Hiding.mOpenView (7 : GF) P (by norm_num) (segMaskW s c.1.1) c.1.2) c.2 := by
  let M := nativeMTable s c
  let mv := Hiding.mOpenView (7 : GF) P (by norm_num) (segMaskW s c.1.1) c.1.2
  have hqp := qPoly_pPoly_eq_mOpenView s c P hy hpi fs (challengeFp2Of (v base))
    (fpVec v (base + 1 + 1) (2 * shdSegNS s + 2))
    hW hra hrb
  dsimp only at hqp
  have hq := polyWords_eq_of_coeff
    (qPoly shdP_U (algebraMap GF shdP_K (rootFp 9).toGF) M (shdSegNS s) (fs.map toMF)
      ((challengeFp2Of (v base)).toK shdP_U)) mv.1 hqp.1
  have hp := polyWords_eq_of_coeff
    (pPoly shdP_U M (shdSegNS s) (fpVec v (base + 1 + 1) (2 * shdSegNS s + 2))) mv.2.1 hqp.2
  obtain ⟨hA,hB,hU⟩ := mkMTable_row_eq_mOpen s c P hy hpi
  have hc : ∀ j : Fin 256, mCol (shdSegNS s) (cosetPt (rootFp 12)) M (maskIndices v base (shdSegNS s) j).val =
      mColFromView mv j := by
    intro j
    exact mCol_eq_mColFromView_of_rows (cosetPt (rootFp 12)) M mv _ j (P.x j) (hx j).symm
      (fun t b => congrArg (fun p : GF[X] => p.eval (P.x j)) (hA t b))
      (fun b => congrArg (fun p : GF[X] => p.eval (P.x j)) (hB b))
      (fun b => congrArg (fun p : GF[X] => p.eval (P.x j)) (hU b))
  have hcols := congrArg (List.map (fun j => ofOCol (j,mCol (shdSegNS s) (cosetPt (rootFp 12)) M j,M.salts j,tree.pathD j)))
    (maskIndices_values v base (shdSegNS s))
  rw [List.map_ofFn] at hcols
  have hv := maskValue_normal M (shdSegNS s) tree fs v base
  have hval : maskValue shdP_U shdP_hbij true M (shdSegNS s) tree fs v base =
      ⟨List.ofFn (fun k : Fin 1024 => ⟨Fp.ofGF (mv.1 k).1,Fp.ofGF (mv.1 k).2⟩),
        List.ofFn (fun k : Fin 1024 => ⟨Fp.ofGF (mv.2.1 k).1,Fp.ofGF (mv.2.1 k).2⟩),
        List.ofFn (fun j : Fin 256 => ofOCol ((maskIndices v base (shdSegNS s) j).val,
          mCol (shdSegNS s) (cosetPt (rootFp 12)) M (maskIndices v base (shdSegNS s) j).val,
          M.salts (maskIndices v base (shdSegNS s) j).val,tree.pathD (maskIndices v base (shdSegNS s) j).val))⟩ := by
    rw [hv]
    exact maskOpening_mk_congr _ _ _ _ _ _ hq hp hcols.symm
  refine hval.trans ?_
  unfold openMask256
  apply maskOpening_mk_congr
  · apply congrArg List.ofFn
    funext k
    rfl
  · apply congrArg List.ofFn
    funext k
    rfl
  · apply congrArg List.ofFn
    funext j
    rw [hc j]
    have hs : M.salts (maskIndices v base (shdSegNS s) j).val = c.2 (maskIndices v base (shdSegNS s) j) :=
      extSalt_lt c.2 (maskIndices v base (shdSegNS s) j).isLt
    rw [hs]

/-- Exact raw256 native reconstruction, with every generic geometry input
discharged by the actual fixed-answer public record. -/
theorem maskValue_native (s : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec s))
    (fs : List Block.MaskFunctional) (v : ℕ → Dig) (base : ℕ) (tree : MerkleLevels 12) :
    maskValue shdP_U shdP_hbij true (nativeMTable s c) (shdSegNS s) tree fs v base =
      openMask256 (shdSegNS s) (maskIndices v base (shdSegNS s)) tree (nativeMaskView s c fs v base) c.2 :=
  maskValue_native_of_pub s c fs v base tree (maskPub256 s fs v base) rfl (fun _ => rfl)
    (fun _ _ => (Equiv.ofBijective (Hiding.fp2 shdP_U) shdP_hbij).apply_symm_apply _)
    (fun _ _ => (Equiv.ofBijective (Hiding.fp2 shdP_U) shdP_hbij).apply_symm_apply _)
    (fun _ => (Equiv.ofBijective (Hiding.fp2 shdP_U) shdP_hbij).apply_symm_apply _) (fun _ => rfl)

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf hvOf mkStartState jInBase jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.B1ShapeIndep (jInOpenBase jOutOpenBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk stages_shape head_start_shape)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf inputAMLen outputAMLen)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ZK60.Lib.SegmentRun.JPrivacy.B1TowerSuffix (treePtLen)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageShape (CursorShapeEq)
open private input_config output_config from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts
open private output_params_refl from ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DCursorParts

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

/-- Both original mask caches are fixed public answer trees at depth12. -/
theorem ends_mask_trees {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    e.input.am.2.1 = levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA)) ∧
      e.output.am.2.1 = levelsOfV v 12 (jOutBase + treePtLen (.inl .outA)) := by
  let P := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P
  let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
  let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
  let st := mkStartState s h.header h.source
  have hi := SolB1DGlobalValues.input_prefix_trees hL cs C (B1StageRunIn.shieldConfigR_inc_stgSame P)
    s true st H v jInBase e.input he.2.1
  have ho := SolB1DGlobalValues.output_prefix_trees hL cs C (B1StageRunIn.shieldConfigR_outc_stgSame P)
    s true e.stages.block.1 H v jOutBase e.output he.2.2.1
  exact ⟨hi.2.1,ho.2.1⟩

/-- Each accepted global packet's six after-transcripts have the direct
fixed-answer normal form at its actual closing cursor. -/
theorem ends_phase_tails {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let ci := cursorOf (mkStartState s h.header h.source) e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2
    let co := cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2
    (⟨e.inOpen.afterM,e.inOpen.afterA,e.inOpen.afterH⟩ : PhaseTails) =
      phaseTails v jInOpenBase 4 3 41 3 4 76 4 256 ci.tr ∧
    (⟨e.outOpen.afterM,e.outOpen.afterA,e.outOpen.afterH⟩ : PhaseTails) =
      phaseTails v jOutOpenBase 8 29 76 16 10 38 5 256 co.tr := by
  intro s h ci co
  let P := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P
  exact ⟨actual_phase_tails hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
      (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h e.input.am.2.2.1)
      e.input.am.2.1 e.input.am.1 e.input.slots.1 C.input.lay.nFunctionals false C.input.lay.logupSumClaim
      e.input.slots.2.2.1.isSome ci H v jInOpenBase e.inOpen he.2.2.2.2.1,
    actual_phase_tails hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
      (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h e.output.am.2.2.1)
      e.output.am.2.1 e.output.am.1 e.output.slots.1 C.output.lay.nFunctionals true C.output.lay.logupSumClaim
      e.output.slots.2.2.1.isSome co H v jOutOpenBase e.outOpen he.2.2.2.2.2.2.2⟩

/-- Original cursor coupling, including the incoming challenge counters,
from two proved global packets. No cursor invariant is assumed. -/
theorem ends_cursor_coupling {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂) :
    let s₁ := dSampleStatic R hR hW hIn hOut cfg dBase x₁ cs₁
    let s₂ := dSampleStatic R hR hW hIn hOut cfg dBase x₂ cs₂
    let hd₁ := headAt hL cfg hdom hsh cs₁ s₁ (verdictOf x₁) H v
    let hd₂ := headAt hL cfg hdom hsh cs₂ s₂ (verdictOf x₂) H v
    let st₁ := mkStartState s₁ hd₁.header hd₁.source
    let st₂ := mkStartState s₂ hd₂.header hd₂.source
    CursorShapeEq (cursorOf st₁ e₁.input.slots.2.1 e₁.input.slots.2.2.1 e₁.input.slots.2.2.2)
      (cursorOf st₂ e₂.input.slots.2.1 e₂.input.slots.2.2.1 e₂.input.slots.2.2.2) ∧
    CursorShapeEq (cursorOf e₁.stages.block.1 e₁.output.slots.2.1 e₁.output.slots.2.2.1 e₁.output.slots.2.2.2)
      (cursorOf e₂.stages.block.1 e₂.output.slots.2.1 e₂.output.slots.2.2.1 e₂.output.slots.2.2.2) := by
  intro s₁ s₂ hd₁ hd₂ st₁ st₂
  have hs := stages_shape hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁.stages e₂.stages h₁.1 h₂.1
  have hstart := head_start_shape hL cfg hdom hsh cs₁ cs₂ s₁ s₂ (verdictOf x₁) (verdictOf x₂) H v
  have hC := congrArg (fun vr => shieldConfigR lrV2 (dInstStatic cfg vr)) hv
  have hi₂ := input_config hL hC cs₂ s₂ true st₂ H v jInBase e₂.input h₂.2.1
  have ho₂ := output_config hL hC cs₂ s₂ true e₂.stages.block.1 H v jOutBase e₂.output h₂.2.2.1
  have hi := SolB1DCursorParts.input_prefix_shape hL (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_inc_stgSame (dInstStatic cfg (verdictOf x₁))) cs₁ cs₂ s₁ s₂ true hstart
    H v jInBase e₁.input e₂.input h₁.2.1 hi₂
  have ho := SolB1DCursorParts.output_prefix_shape hL
    (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁))) (shieldConfigR lrV2 (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁)))
    (B1StageRunIn.shieldConfigR_outc_stgSame (dInstStatic cfg (verdictOf x₁))) (output_params_refl _)
    cs₁ cs₂ s₁ s₂ true hs.2 H v jOutBase e₁.output e₂.output h₁.2.2.1 ho₂
  exact ⟨hi.2.1,ho.2.1⟩

/-- All six full after-transcripts agree between actual and public-reference
executions in the same verdict class, for arbitrary original native coins. -/
theorem ends_tails_congr {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x₁ x₂ : JAdmInput R) (hv : verdictOf x₁ = verdictOf x₂)
    (cs₁ cs₂ : JFullSaltedCoins rJ tJ rB tB) (H : QB L → Dig) (v : ℕ → Dig) (e₁ e₂ : Ends)
    (h₁ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁)
    (h₂ : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂) :
    (⟨e₁.inOpen.afterM,e₁.inOpen.afterA,e₁.inOpen.afterH⟩ : PhaseTails) = ⟨e₂.inOpen.afterM,e₂.inOpen.afterA,e₂.inOpen.afterH⟩ ∧
    (⟨e₁.outOpen.afterM,e₁.outOpen.afterA,e₁.outOpen.afterH⟩ : PhaseTails) = ⟨e₂.outOpen.afterM,e₂.outOpen.afterA,e₂.outOpen.afterH⟩ := by
  have hc := ends_cursor_coupling hL R hR hW hIn hOut cfg hdom hsh dBase x₁ x₂ hv cs₁ cs₂ H v e₁ e₂ h₁ h₂
  have ht₁ := ends_phase_tails hL R hR hW hIn hOut cfg hdom hsh dBase x₁ cs₁ H v e₁ h₁
  have ht₂ := ends_phase_tails hL R hR hW hIn hOut cfg hdom hsh dBase x₂ cs₂ H v e₂ h₂
  exact ⟨ht₁.1.trans ((phaseTails_counter_congr v jInOpenBase 4 3 41 3 4 76 4 256 _ _ hc.1.ctr).trans ht₂.1.symm),
    ht₁.2.trans ((phaseTails_counter_congr v jOutOpenBase 8 29 76 16 10 38 5 256 _ _ hc.2.ctr).trans ht₂.2.symm)⟩

/-- Both complete original mask wire values at their public depth12 caches. -/
theorem ends_mask_values {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let ci := cursorOf (mkStartState s h.header h.source) e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2
    let co := cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2
    e.inOpen.maskProof = maskValue shdP_U shdP_hbij true s.input.m 4
      (levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA))) (ci.acc.fs ++ ci.acc.hostFs) v jInOpenBase ∧
    e.outOpen.maskProof = maskValue shdP_U shdP_hbij true s.output.m 8
      (levelsOfV v 12 (jOutBase + treePtLen (.inl .outA))) (co.acc.fs ++ co.acc.hostFs) v jOutOpenBase := by
  intro s h ci co
  let P := dInstStatic cfg (verdictOf x)
  let C := shieldConfigR lrV2 P
  have hm := ends_mask_trees hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e he
  have hi := actual_phase_mask hL shdP_U shdP_hbij shdP_stgPrm 14 4 3 41 3 4 76 4
    (QLInC.geoA C.input) (QLInC.geoH C.input) s.input.m s.input.a (s.input.h e.input.am.2.2.1)
    e.input.am.2.1 e.input.am.1 e.input.slots.1 C.input.lay.nFunctionals false C.input.lay.logupSumClaim
    e.input.slots.2.2.1.isSome ci H v jInOpenBase e.inOpen he.2.2.2.2.1
  have ho := actual_phase_mask hL shdP_U shdP_hbij shdP_stgPrm 14 8 29 76 16 10 38 5
    (QLOutC.geoA C.output) (QLOutC.geoH C.output) s.output.m s.output.a (s.output.h e.output.am.2.2.1)
    e.output.am.2.1 e.output.am.1 e.output.slots.1 C.output.lay.nFunctionals true C.output.lay.logupSumClaim
    e.output.slots.2.2.1.isSome co H v jOutOpenBase e.outOpen he.2.2.2.2.2.2.2
  rw [hm.1] at hi
  rw [hm.2] at ho
  exact ⟨hi,ho⟩


open NativeWiring (ShieldInstance)
open ZK60.RunShape (classifySpecP)

/-- The ACTUAL v2 full-salted endpoint mask tables are exactly the native
Level-2 tables, including their original salt functions. -/
theorem sample_mask_tables (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)
    s.input.m = nativeMTable ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩) ∧
      s.output.m = nativeMTable ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩) := by
  have hs := SolB1DGlobalValues.sampleS_endpoints P hR hw hi ho tok hv d cs
  have hiM := (CompleteNativeCoinsBridge.jComplete_input_tables_exact P hR hw hi ho tok hv
    (jInstallTowerSalts d cs.2) cs.1).2.2.1
  have hoM := (CompleteNativeCoinsBridge.jComplete_output_tables_exact P hR hw hi ho tok hv
    (jInstallTowerSalts d cs.2) cs.1).2.2.1
  exact ⟨(congrArg (fun a : OpeningBackends.StageTables => a.m) hs.1).trans hiM,
    (congrArg (fun a : OpeningBackends.StageTables => a.m) hs.2).trans hoM⟩

/-- Both ACTUAL accepted endpoint mask openings are recovered from native
M views and original Level-2 salts at public fixed-answer caches. The fs
argument here is the actual cursor's functionals; selecting the public
reference functional terms remains the subsequent data-assembly step. -/
theorem ends_native_masks {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let s := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let h := headAt hL cfg hdom hsh cs s (verdictOf x) H v
    let ci := cursorOf (mkStartState s h.header h.source) e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2
    let co := cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2
    e.inOpen.maskProof = openMask256 4 (maskIndices v jInOpenBase 4)
      (levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA)))
      (nativeMaskView ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩) (ci.acc.fs ++ ci.acc.hostFs) v jInOpenBase) (cs.1.2 ⟨0,by decide⟩).2 ∧
    e.outOpen.maskProof = openMask256 8 (maskIndices v jOutOpenBase 8)
      (levelsOfV v 12 (jOutBase + treePtLen (.inl .outA)))
      (nativeMaskView ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩) (co.acc.fs ++ co.acc.hostFs) v jOutOpenBase) (cs.1.2 ⟨27,by decide⟩).2 := by
  intro s h ci co
  have hm := ends_mask_values hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e he
  have ht := sample_mask_tables (dInstStatic cfg (verdictOf x)) (cfg.hStmt₀.symm ▸ hR) (cfg.hStmt₀.symm ▸ hW)
    (cfg.hStmt₀.symm ▸ hIn) (cfg.hStmt₀.symm ▸ hOut) x.val (cfg.hStmt₀.symm ▸ hvOf x) dBase cs
  have hi := hm.1
  have ho := hm.2
  have hti : s.input.m = nativeMTable ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩) := ht.1
  have hto : s.output.m = nativeMTable ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩) := ht.2
  have hvi := congrArg (fun M : MTable => maskValue shdP_U shdP_hbij true M 4
    (levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA))) (ci.acc.fs ++ ci.acc.hostFs) v jInOpenBase) hti
  have hvo := congrArg (fun M : MTable => maskValue shdP_U shdP_hbij true M 8
    (levelsOfV v 12 (jOutBase + treePtLen (.inl .outA))) (co.acc.fs ++ co.acc.hostFs) v jOutOpenBase) hto
  exact ⟨hi.trans (hvi.trans (maskValue_native ⟨0,by decide⟩ (cs.1.2 ⟨0,by decide⟩)
      (ci.acc.fs ++ ci.acc.hostFs) v jInOpenBase (levelsOfV v 12 (jInBase + 4 + treePtLen (.inl .inA))))),
    ho.trans (hvo.trans (maskValue_native ⟨27,by decide⟩ (cs.1.2 ⟨27,by decide⟩)
      (co.acc.fs ++ co.acc.hostFs) v jOutOpenBase (levelsOfV v 12 (jOutBase + treePtLen (.inl .outA)))))⟩


/-- Mask functional values do not enter the transmitted product polynomial;
ordinary functional terms are the remaining public-reference metadata. -/
theorem maskValue_terms (M : MTable) (S : ℕ) (tree : MerkleLevels 12)
    (fs₁ fs₂ : List Block.MaskFunctional)
    (hp : fs₁.map Block.MaskFunctional.terms = fs₂.map Block.MaskFunctional.terms)
    (v : ℕ → Dig) (base : ℕ) :
    maskValue shdP_U shdP_hbij true M S tree fs₁ v base =
      maskValue shdP_U shdP_hbij true M S tree fs₂ v base := by
  unfold maskValue
  rw [qPoly_eq_of_terms M S fs₁ fs₂ hp]

theorem maskValue_reference (s : Fin 28) (c : SegL2Coins GF shdP_K (shdP_L2Spec s))
    (fs ref : List Block.MaskFunctional)
    (hp : fs.map Block.MaskFunctional.terms = ref.map Block.MaskFunctional.terms)
    (v : ℕ → Dig) (base : ℕ) (tree : MerkleLevels 12) :
    maskValue shdP_U shdP_hbij true (nativeMTable s c) (shdSegNS s) tree fs v base =
      openMask256 (shdSegNS s) (maskIndices v base (shdSegNS s))
        tree (nativeMaskView s c ref v base) c.2 :=
  (maskValue_terms (nativeMTable s c) (shdSegNS s) tree fs ref hp v base).trans (maskValue_native s c ref v base tree)

open SolB1DFixedDraws (fixtureAnswers fixtureTr)

noncomputable def maskNVProg (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩))
    (tree : MerkleLevels 12) (active : Bool) :=
  zkBMaskFixedProg (2 ^ 20) (by decide) JTrTag.stage.key shdP_U shdP_hbij active
    (nativeMTable ⟨0,by decide⟩ c) 4 tree [] fixtureTr

/-- Original mask PProg on genuine native coins, for every public cache. -/
theorem mask_nv_native (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (tree : MerkleLevels 12) :
    (maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38 =
      (openMask256 4 (maskIndices fixtureAnswers 38 4)
        tree (nativeMaskView ⟨0,by decide⟩ c [] fixtureAnswers 38) c.2,
        maskAfter fixtureAnswers JTrTag.stage.key 38 4 fixtureTr) := by
  unfold maskNVProg
  rw [mask_programme_res]
  exact Prod.ext (maskValue_native ⟨0,by decide⟩ c [] fixtureAnswers 38 tree) rfl

theorem mask_nv_on_length (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (tree : MerkleLevels 12) :
    ((maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38).1.q.length = 1024 := by
  exact mask_programme_q_length (by decide : 2 ^ 20 ≤ 2 ^ 20) JTrTag.stage.key shdP_U shdP_hbij
    (nativeMTable ⟨0,by decide⟩ c) 4 tree [] fixtureTr (fun _ => zeroDig) fixtureAnswers 38

theorem mask_nv_off (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (tree : MerkleLevels 12) :
    ((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1.q = [] ∧
      ((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1.prox = [] := by
  unfold maskNVProg
  rw [mask_programme_res]
  exact ⟨rfl,rfl⟩

theorem mask_nv_discriminates (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) (tree : MerkleLevels 12) :
    ((maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38).1 ≠
      ((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1 := by
  intro he
  have hl := congrArg (fun m : Block.MaskOpening => m.q.length) he
  rw [mask_nv_on_length c tree,(mask_nv_off c tree).1] at hl
  cases hl

/-- The original mask PProg has1024 active coefficients, reconstructs from
native M views at every cache, and discriminates its inactive branch.
This component fixture is not a complete production serving vector. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)
  premises c := ∀ tree : MerkleLevels 12,
    ((maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38).1.q.length = 1024
  honestAccepts c := ∀ tree : MerkleLevels 12,
    ((maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38 =
      (openMask256 4 (maskIndices fixtureAnswers 38 4)
        tree (nativeMaskView ⟨0,by decide⟩ c [] fixtureAnswers 38) c.2,
        maskAfter fixtureAnswers JTrTag.stage.key 38 4 fixtureTr)) ∧
    (((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1.q = [] ∧
      ((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1.prox = []) ∧
    ((maskNVProg c tree true).res (fun _ => zeroDig) fixtureAnswers 38).1 ≠
      ((maskNVProg c tree false).res (fun _ => zeroDig) fixtureAnswers 38).1

theorem mask_nv_witness (c : SegL2Coins GF shdP_K (shdP_L2Spec ⟨0,by decide⟩)) :
    ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨c,mask_nv_on_length c,fun tree =>
    ⟨mask_nv_native c tree,mask_nv_off c tree,mask_nv_discriminates c tree⟩⟩

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  mask_nv_witness SolB1DAHRows.fixtureL2

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DMProof
