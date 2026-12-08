/-
Profile J v2 (D109), the reduction lane, NoTraceC part 10: **the block tower's rungs keep `NoTrG.TrOK` on their
transcripts, their queries meeting `NoTrG.NTq`** (at S's leaf `lrV2OC`).

Every transcript step of a rung is one of the `SrcSkip.RepP` replays already proved (`repP_ab`, `repP_chFp2`,
`repP_fold`, `repP_chIdx`, `repP_draws`, `repP_drawField`, `jOpsOC`), so one lemma turns a replay of operations meeting
`OpOK` into a triple (`trpN_repP`). Every absorb of a rung is either of fixed size (labels, roots, geometry bytes, one or
two `Fp2` words, a `u64`) or of the masked message / pads of BASE, whose lengths `verifyBaseOC` checks BEFORE absorbing
(`p.msg.length = s.width ∧ p.pads.length = s.pads`); no absorb label has a trailing bind label's length (27 or 33).
The Merkle checks ask only salted leaves (`32 + 8·lanes` bytes) and nodes (`64` bytes), never `47` bytes.

* the calculus: `trpN_jcOGuard`, `trpN_jcOBind`, **`trpN_repP`**, `trpN_repPO`, `trpN_repPT`, `trpN_nl`;
* operations: `opOK_sq`, `opOK_rep`, `shpBytes_len`, `opOK_short`, `foldOps_ok`, `idxOps_ok`, `drawsOps_ok`,
  `firstT0Ops_ok`, `firstStartOps_ok`, `blockT3Ops_ok`, `laterT0Ops_ok`, `laterT3Ops_ok`;
* the Merkle checks: `authOC_nl`, `oldColsOC_nl`, `laterColsOC_nl`, `baseColsOC_nl`;
* the rungs: `batTail_tr`, `firstT0OC_trpN`, **`firstReplayOC_trpN`** (from its own fresh start under `some K_open`),
  **`replayOC_trpN`**, **`verifyBaseOC_trpN`** (BASE's message and pads fit: `71 + 16·width ≤ L`,
  `68 + 16·pads ≤ L`), **`laterChainOC_trpN`**.

No premise carries a conclusion: the fits are facts of the public geometry. No probability bound; the constant is
untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a 64-byte Merkle node query meets `NL`; failure control: a squeeze query
(47 bytes) does not.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RedSt
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TailRep
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.TermPos
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFirstW
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RedTwP

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep (jcSqOC jcAbOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcChIdxOC jcFoldRoundsOC jcDrawFieldOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcDrawsOC jcLaterT0OC jcLaterT0Ops jcLaterT3OC jcLaterT3Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay (jcOBind jcOGuard jcOGuard_pos jcOGuard_neg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcChFp2OC jcFirstT0OC jcFirstT0Ops jcFirstStartOps
  jcBlockT3Ops jcBatTail)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (RepP repP_ab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TailRep (repP_chFp2 repP_fold repP_chIdx repP_draws foldOps advOps idxOps
  drawsOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (repP_drawField)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_bind allQ_mono)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (towerDom towerDom_hs towerDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrG
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrD (NL noSq_of_nl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.NoTrM (colLeafOC_mq jcFoldPathOC_mq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RedSt (absOK)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (authOC laterColsOC baseColsOC replayOC verifyBaseOC laterChainOC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (oldColsOC firstBlockReplayOC)

/-! ## 1. The calculus -/

section Calc

variable {L : ℕ} {kJ : Dig}

theorem trpN_jcOGuard {β : Type} {Pre : Lg L → Prop} {Post : Lg L → Option β → Prop} (p : Prop) [Decidable p]
    {k : OC (QB L) Dig (Option β)} (hn : ∀ lg, Pre lg → Post lg none) (hk : p → TrpN kJ Pre k Post) :
    TrpN kJ Pre (jcOGuard p k) Post := by
  by_cases hp : p
  · rw [jcOGuard_pos p hp]
    exact hk hp
  · rw [jcOGuard_neg p hp]
    exact trpN_ret none hn

theorem trpN_jcOBind {α β : Type} {Pre : Lg L → Prop} {Mid : Lg L → Option α → Prop}
    {Post : Lg L → Option β → Prop} {x : OC (QB L) Dig (Option α)} {k : α → OC (QB L) Dig (Option β)}
    (hx : TrpN kJ Pre x Mid) (hn : ∀ lg, Mid lg none → Post lg none)
    (hk : ∀ a, TrpN kJ (fun lg => Mid lg (some a)) (k a) Post) : TrpN kJ Pre (jcOBind x k) Post := by
  unfold jcOBind
  refine trpN_bind hx fun o => ?_
  cases o with
  | none => exact trpN_ret none hn
  | some a => exact hk a

variable (hL64 : L < 2 ^ 64) (h47 : 47 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hL64 h47 hF

/-- **A replay of operations meeting `OpOK` is a triple**: from `TrOK` of its transcript its queries meet `NTq`, and
when it accepts, the transcript after it meets `TrOK` again. -/
theorem trpN_repP {α : Type} {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {ok : α → Prop} {out : α → Tr}
    (hR : ∀ G, RepP G x t ops ok out) (hops : ∀ op ∈ ops, OpOK L op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) x (fun lg v => F lg ∧ (ok v → TrOK kJ lg (out v))) := by
  intro G pre hp
  obtain ⟨n, hn⟩ := (hR G).pfx
  have h1 := jOpsOC_trp (kJ := kJ) hL64 h47 hF (ops.take n) t (fun op h => hops op (List.mem_of_mem_take h)) G pre hp
  refine ⟨?_, ?_, fun hok => ?_⟩
  · rw [hn]
    exact h1.1
  · rw [hn]
    exact h1.2.1
  · obtain ⟨hl, ho⟩ := (hR G).full hok
    have h2 := jOpsOC_trp (kJ := kJ) hL64 h47 hF ops t hops G pre hp
    rw [hl, ho]
    exact h2.2.2.1

theorem trpN_repPO {α : Type} {x : OC (QB L) Dig (Option α)} {t d : Tr} {ops : List Op} {f : α → Tr}
    (hR : ∀ G, RepP G x t ops (fun o => o.isSome = true) (fun o => (o.map f).getD d))
    (hops : ∀ op ∈ ops, OpOK L op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) x (fun lg o => F lg ∧ ∀ a, o = some a → TrOK kJ lg (f a)) :=
  trpN_mono (trpN_repP hL64 h47 hF hR hops) (fun _ h => h) (fun lg o h => ⟨h.1, fun a ha => by
    subst ha
    exact h.2 rfl⟩)

theorem trpN_repPT {α : Type} {x : OC (QB L) Dig α} {t : Tr} {ops : List Op} {out : α → Tr}
    (hR : ∀ G, RepP G x t ops (fun _ => True) out) (hops : ∀ op ∈ ops, OpOK L op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) x (fun lg v => F lg ∧ TrOK kJ lg (out v)) :=
  trpN_mono (trpN_repP hL64 h47 hF hR hops) (fun _ h => h) (fun _ _ h => ⟨h.1, h.2 trivial⟩)

/-- `jOpsOC` of operations meeting `OpOK` keeps `TrOK`. -/
theorem jOps_trpN (ops : List Op) (t : Tr) (hops : ∀ op ∈ ops, OpOK L op) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg t) (jOpsOC t ops) (fun lg t' => F lg ∧ TrOK kJ lg t') :=
  trpN_mono (jOpsOC_trp hL64 h47 hF ops t hops) (fun _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)

omit hL64 h47 in
/-- A computation asking no `47`-byte query keeps every append-monotone fact. -/
theorem trpN_nl {β : Type} {x : OC (QB L) Dig β} (hx : AllQ (NL (L := L)) x) :
    TrpN kJ F x (fun lg _ => F lg) :=
  trpN_allQ hF x (allQ_mono (fun _ h => noSq_of_nl h) hx)

end Calc

/-! ## 2. The operations meet `OpOK` -/

section Ops

variable {L : ℕ} (hL20 : 2 ^ 20 ≤ L)
include hL20

theorem opOK_sq : OpOK L .squeeze :=
  ⟨show 47 ≤ L by omega, fun _ _ h => by cases h⟩

theorem opOK_rep (n : ℕ) : ∀ op ∈ List.replicate n Op.squeeze, OpOK L op := fun op hop => by
  rw [List.eq_of_mem_replicate hop]
  exact opOK_sq hL20

omit hL20 in
theorem shpBytes_len (s : Shp) : s.bytes.length = 40 := by
  simp only [Shp.bytes, List.length_append, le64_length]

omit hL20 in
theorem fp2Bytes_len (v : List Fp2) : (v.flatMap Fp2.toBytes).length = 16 * v.length :=
  ZK60.Exec.Link.flatMap_toBytes_len v

/-- A short absorb with a short label meets `OpOK` at `2^20 ≤ L`. -/
theorem absOKs (l x : List UInt8) (hl : l.length ≠ 27 ∧ l.length ≠ 33) (hl2 : l.length ≤ 100)
    (hx : x.length ≤ 900) : OpOK L (.absorb l x) :=
  absOK hL20 l x hl (by omega)

theorem foldOps_ok (ms : List (Fp2 × Fp2)) : ∀ op ∈ foldOps ms, OpOK L op := by
  intro op hop
  simp only [foldOps, List.mem_flatMap] at hop
  obtain ⟨m, -, hm⟩ := hop
  simp only [advOps, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  · exact opOK_sq hL20

theorem idxOps_ok (n : ℕ) : ∀ op ∈ idxOps n, OpOK L op := opOK_rep hL20 _

theorem drawsOps_ok (label : List UInt8) (hl : label.length ≠ 27 ∧ label.length ≠ 33) (hl2 : label.length ≤ 100)
    (n : ℕ) : ∀ op ∈ drawsOps label n, OpOK L op := by
  intro op hop
  simp only [drawsOps, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with (rfl | rfl) | h
  · exact absOKs hL20 _ _ hl hl2 (by decide +kernel)
  · exact opOK_sq hL20
  · exact opOK_rep hL20 _ op h

theorem firstT0Ops_ok (G : FirstGeo) (parent : Dig) : ∀ op ∈ jcFirstT0Ops G parent, OpOK L op := by
  intro op hop
  simp only [jcFirstT0Ops, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)

theorem firstStartOps_ok (G : FirstGeo) (aRoot hRoot : Dig) (tgt ms : Fp2) :
    ∀ op ∈ jcFirstStartOps G aRoot hRoot tgt ms, OpOK L op := by
  intro op hop
  simp only [jcFirstStartOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel)
      (by simp only [List.length_append, le64_length]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)

theorem blockT3Ops_ok (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : ∀ op ∈ jcBlockT3Ops pt gens, OpOK L op := by
  intro op hop
  simp only [jcBlockT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | ⟨g, -, rfl | rfl⟩
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)

theorem laterT0Ops_ok (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    ∀ op ∈ jcLaterT0Ops T root b p, OpOK L op := by
  intro op hop
  simp only [jcLaterT0Ops, List.mem_cons, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)

theorem laterT3Ops_ok (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : ∀ op ∈ jcLaterT3Ops pt gens, OpOK L op := by
  intro op hop
  simp only [jcLaterT3Ops, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hop
  rcases hop with rfl | ⟨g, -, rfl | rfl⟩
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [le64_length]; omega)
  · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)

end Ops

/-! ## 3. The Merkle checks ask no `47`-byte query -/

section Merk

variable {L : ℕ}

theorem authOC_nl (tags : Role → MTag) (s : Shp) (root : Dig) (pos : ℕ) (c : Col) :
    AllQ (NL (L := L)) (authOC (lrV2OC (L := L)) tags s root pos c) := by
  unfold authOC
  split_ifs
  · exact allQ_mono (fun _ h => h.1) (allQ_bind (colLeafOC_mq _ _ _) fun lf =>
      allQ_bind (jcFoldPathOC_mq _ lf _ _) fun _ => trivial)
  · trivial
  · trivial

theorem oldColsOC_nl (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × OldCol), AllQ (NL (L := L)) (oldColsOC (lrV2OC (L := L)) tags G aRoot hRoot point xs)
  | [] => trivial
  | x :: xs => by
    unfold oldColsOC
    refine allQ_bind (authOC_nl _ _ _ _ _) fun okA => allQ_bind (authOC_nl _ _ _ _ _) fun okH => ?_
    split
    · trivial
    · exact allQ_bind (oldColsOC_nl tags G aRoot hRoot point xs) fun _ => trivial

theorem laterColsOC_nl (tags : Role → MTag) (T : Trans) (root : Dig) (point : List Fp2) :
    ∀ xs : List (ℕ × Opened), AllQ (NL (L := L)) (laterColsOC (lrV2OC (L := L)) tags T root point xs)
  | [] => trivial
  | x :: xs => by
    unfold laterColsOC
    refine allQ_bind (authOC_nl _ _ _ _ _) fun ok => ?_
    split
    · trivial
    · exact allQ_bind (laterColsOC_nl tags T root point xs) fun _ => trivial

theorem baseColsOC_nl (tags : Role → MTag) (s : Shp) (root : Dig) (lam : Fp2) (maskRoot : Dig)
    (msg pads : List Fp2) : ∀ xs : List (ℕ × BaseCol),
      AllQ (NL (L := L)) (baseColsOC (lrV2OC (L := L)) tags s root lam maskRoot msg pads xs)
  | [] => trivial
  | x :: xs => by
    unfold baseColsOC
    refine allQ_bind (authOC_nl _ _ _ _ _) fun ok1 => allQ_bind (authOC_nl _ _ _ _ _) fun ok2 => ?_
    split
    · trivial
    · exact allQ_bind (baseColsOC_nl tags s root lam maskRoot msg pads xs) fun _ => trivial

end Merk

/-! ## 4. The rungs -/

section Rungs

variable {L : ℕ} {kJ : Dig} (hL64 : L < 2 ^ 64) (hL20 : 2 ^ 20 ≤ L) {F : Lg L → Prop} (hF : AppM F)
include hL64 hL20 hF

omit hL64 hL20 hF in
theorem batTail_tr (nttLog : ℕ) (src : Shp) (mw : ℕ) (nxt : Shp) (eps : Fp2) (point : List Fp2) (ts : List WTerm)
    (z : Bool) (r : Fp2 × Fp2 × List (ℕ × Fp2 × Fp2) × Tr) (b : Batch)
    (h : jcBatTail nttLog src mw nxt eps point ts z r = some b) : b.tr = r.2.2.2 := by
  unfold jcBatTail at h
  cases hw : generatorWeights nttLog src mw nxt r.2.2.1 with
  | none => rw [hw] at h; cases h
  | some w => rw [hw] at h; cases h; rfl

theorem appTr (t : Tr) : AppM (fun lg => F lg ∧ TrOK kJ lg t) := fun lg l' h => ⟨hF lg l' h.1, trOK_mono h.2 l'⟩

/-- **The first rung's fresh transcript** (`newTagged(firstOpeningProfile, K_open)` and five absorbs). -/
theorem firstT0OC_trpN (kO : Dig) (hkO : kO ≠ kJ) (G : FirstGeo) (parent : Dig) :
    TrpN kJ F (jcFirstT0OC kO G parent) (fun lg t => F lg ∧ TrOK kJ lg t) := by
  unfold jcFirstT0OC
  have hL : (startMsg (ascii firstOpeningProfile)).length ≤ L := by
    have := towerDom_len; unfold towerDom at this; omega
  refine trpN_bind (jcNewOC_trp hF _ _ towerDom_hs hL (fun k hk => by cases hk; exact hkO)) fun t => ?_
  exact trpN_mono (jOpsOC_trp hL64 (by omega) hF _ t (firstT0Ops_ok hL20 G parent)) (fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ _ h => ⟨h.1, h.2.1⟩)

/-- **THE FIRST-RUNG REPLAY** (S's leaf): from its own fresh start under `some K_open`, its queries meet `NTq`; an
accepted batch's transcript meets `TrOK`. -/
theorem firstReplayOC_trpN (tags : Role → MTag) (G : FirstGeo) (kO : Dig) (hkO : kO ≠ kJ) (nttLog : ℕ) (z : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    TrpN kJ F (firstBlockReplayOC (lrV2OC (L := L)) tags G kO nttLog z src parent ws aRoot hRoot p)
      (fun lg o => F lg ∧ ∀ b, o = some b → TrOK kJ lg b.tr) := by
  have h47 : 47 ≤ L := by omega
  have hN : ∀ lg, F lg → F lg ∧ ∀ b : Batch, (none : Option Batch) = some b → TrOK kJ lg b.tr :=
    fun lg h => ⟨h, fun _ hb => by cases hb⟩
  unfold firstBlockReplayOC
  refine trpN_jcOGuard _ hN fun _ => ?_
  split
  · exact trpN_ret none hN
  · rename_i tgt ts _
    refine trpN_jcOGuard _ hN fun _ => trpN_jcOGuard _ hN fun _ => trpN_jcOGuard _ hN fun _ => ?_
    refine trpN_bind (firstT0OC_trpN hL64 hL20 hF kO hkO G parent) fun t0 => ?_
    refine trpN_bind (jOps_trpN hL64 h47 hF _ t0 (firstStartOps_ok hL20 G aRoot hRoot _ _)) fun t1 => ?_
    refine trpN_bind (trpN_repPT hL64 h47 hF (fun G' => repP_chFp2 G' t1) (fun op hop => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      subst hop
      exact opOK_sq hL20)) fun e => ?_
    refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
    refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_fold G' e.2 _ _ _ e.2 _) (foldOps_ok hL20 _))
      (fun lg h => hN lg h.1) fun r2 => ?_
    refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r2.2.2.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩)
      (fun _ _ h => h)
    refine trpN_bind (trpN_repPT hL64 h47 hF (fun G' => repP_ab G' _ _ _) (fun op hop => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
      subst hop
      exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega))) fun t3 => ?_
    refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_chIdx G' t3 _ _) (idxOps_ok hL20 _))
      (fun lg h => hN lg h.1) fun r3 => ?_
    refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r3.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩)
      (fun _ _ h => h)
    refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
    refine trpN_jcOBind (trpN_mono (trpN_nl (appTr hL64 hL20 hF r3.2) (oldColsOC_nl _ _ _ _ _ _))
      (fun _ h => h) (fun _ _ h => h)) (fun lg h => hN lg h.1) fun gens => ?_
    refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
    refine trpN_bind (jOps_trpN hL64 h47 hF _ r3.2 (blockT3Ops_ok hL20 _ gens)) fun t4 => ?_
    refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_draws G' t4 _ _ gens z)
      (drawsOps_ok hL20 _ (by decide +kernel) (by decide +kernel) _)) (fun lg h => hN lg h.1) fun r5 => ?_
    refine trpN_ret _ fun lg h => ⟨h.1, fun b hb => ?_⟩
    rw [batTail_tr _ _ _ _ _ _ _ _ _ b hb]
    exact h.2 _ rfl

/-- **ONE LATER RUNG** (S's leaf): from a batch whose transcript meets `TrOK`, its queries meet `NTq`; an accepted
batch's transcript meets `TrOK`. -/
theorem replayOC_trpN (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg b.tr) (replayOC (lrV2OC (L := L)) tags nttLog T root b p)
      (fun lg o => F lg ∧ ∀ b', o = some b' → TrOK kJ lg b'.tr) := by
  have h47 : 47 ≤ L := by omega
  have hN : ∀ lg, F lg → F lg ∧ ∀ b' : Batch, (none : Option Batch) = some b' → TrOK kJ lg b'.tr :=
    fun lg h => ⟨h, fun _ hb => by cases hb⟩
  unfold replayOC
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ =>
    trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_bind (jOps_trpN hL64 h47 hF _ b.tr (laterT0Ops_ok hL20 T root b p)) fun t0 => ?_
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_drawField G' t0 b.allowZero) (opOK_rep hL20 1))
    (fun lg h => hN lg h.1) fun r1 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r1.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_fold G' r1.2 _ _ _ r1.2 _) (foldOps_ok hL20 _))
    (fun lg h => hN lg h.1) fun r2 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r2.2.2.1) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩)
    (fun _ _ h => h)
  refine trpN_bind (trpN_repPT hL64 h47 hF (fun G' => repP_ab G' _ _ _) (fun op hop => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    subst hop
    exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega))) fun t3 => ?_
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_chIdx G' t3 _ _) (idxOps_ok hL20 _))
    (fun lg h => hN lg h.1) fun r3 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r3.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩)
    (fun _ _ h => h)
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_jcOBind (trpN_mono (trpN_nl (appTr hL64 hL20 hF r3.2) (laterColsOC_nl _ _ _ _ _))
    (fun _ h => h) (fun _ _ h => h)) (fun lg h => hN lg h.1) fun gens => ?_
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_bind (jOps_trpN hL64 h47 hF _ r3.2 (laterT3Ops_ok hL20 _ gens)) fun t4 => ?_
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_draws G' t4 _ _ gens b.allowZero)
    (drawsOps_ok hL20 _ (by decide +kernel) (by decide +kernel) _)) (fun lg h => hN lg h.1) fun r5 => ?_
  refine trpN_ret _ fun lg h => ⟨h.1, fun b' hb => ?_⟩
  cases hw : generatorWeights nttLog T.src T.src.maskWords T.nxt r5.2.2.1 with
  | none => rw [hw] at hb; cases hb
  | some w =>
    rw [hw] at hb
    cases hb
    exact h.2 _ rfl

/-- **BASE** (S's leaf): from a batch whose transcript meets `TrOK`, its queries meet `NTq` (its message and pads
fit: `verifyBaseOC` checks their lengths before absorbing them); an accepted check returns a transcript meeting
`TrOK`. -/
theorem verifyBaseOC_trpN (tags : Role → MTag) (s : Shp) (hW : 71 + 16 * s.width ≤ L) (hP : 68 + 16 * s.pads ≤ L)
    (root : Dig) (b : Batch) (p : BaseP) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg b.tr) (verifyBaseOC (lrV2OC (L := L)) tags s root b p)
      (fun lg o => F lg ∧ ∀ t, o = some t → TrOK kJ lg t) := by
  have h47 : 47 ≤ L := by omega
  have hN : ∀ lg, F lg → F lg ∧ ∀ t : Tr, (none : Option Tr) = some t → TrOK kJ lg t :=
    fun lg h => ⟨h, fun _ hb => by cases hb⟩
  unfold verifyBaseOC
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_bind (jOps_trpN hL64 h47 hF _ b.tr ?_) fun t1 => ?_
  · intro op hop
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [shpBytes_len]; omega)
    · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
    · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [NoTrP.digLenN]; omega)
    · exact absOKs hL20 _ _ (by decide +kernel) (by decide +kernel) (by rw [fp2Bytes_len]; simp)
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_drawField G' t1 b.allowZero) (opOK_rep hL20 1))
    (fun lg h => hN lg h.1) fun r1 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r1.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun hlen => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_bind (jOps_trpN hL64 h47 hF _ r1.2 ?_) fun t2 => ?_
  · intro op hop
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl
    · refine NoTrP.opOK_abs _ _ (by decide +kernel) ?_
      rw [fp2Bytes_len, hlen.1]
      have : (ascii "b6b-base-masked-message").length = 23 := by decide +kernel
      omega
    · refine NoTrP.opOK_abs _ _ (by decide +kernel) ?_
      rw [fp2Bytes_len, hlen.2]
      have : (ascii "b6b-base-masked-pads").length = 20 := by decide +kernel
      omega
  refine trpN_jcOBind (trpN_repPO hL64 h47 hF (fun G' => repP_chIdx G' t2 _ _) (idxOps_ok hL20 _))
    (fun lg h => hN lg h.1) fun r3 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg r3.2) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩)
    (fun _ _ h => h)
  refine trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ =>
    trpN_jcOGuard _ (fun lg h => hN lg h.1) fun _ => ?_
  refine trpN_jcOBind (trpN_mono (trpN_nl (appTr hL64 hL20 hF r3.2) (baseColsOC_nl _ _ _ _ _ _ _ _))
    (fun _ h => h) (fun _ _ h => h)) (fun lg h => hN lg h.1) fun _ => ?_
  exact trpN_ret _ fun lg h => ⟨h.1, fun t ht => by cases ht; exact h.2⟩

/-- **THE LATER CHAIN** (S's leaf): W2's and W3's rungs, then BASE, from a batch whose transcript meets `TrOK`. -/
theorem laterChainOC_trpN (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (hW : 71 + 16 * Gm.w4.width ≤ L)
    (hP : 68 + 16 * Gm.w4.pads ≤ L) (w2Root : Dig) (b2 : Batch) (p : LaterTail) :
    TrpN kJ (fun lg => F lg ∧ TrOK kJ lg b2.tr) (laterChainOC (lrV2OC (L := L)) tags nttLog Gm w2Root b2 p)
      (fun lg o => F lg ∧ ∀ t, o = some t → TrOK kJ lg t) := by
  have hN : ∀ lg, F lg → F lg ∧ ∀ t : Tr, (none : Option Tr) = some t → TrOK kJ lg t :=
    fun lg h => ⟨h, fun _ hb => by cases hb⟩
  unfold laterChainOC
  refine trpN_jcOBind (replayOC_trpN hL64 hL20 hF tags nttLog _ _ b2 _) (fun lg h => hN lg h.1) fun b3 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg b3.tr) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  refine trpN_jcOBind (replayOC_trpN hL64 hL20 hF tags nttLog _ _ b3 _) (fun lg h => hN lg h.1) fun b4 => ?_
  refine trpN_mono (Pre := fun lg => F lg ∧ TrOK kJ lg b4.tr) ?_ (fun lg h => ⟨h.1, h.2 _ rfl⟩) (fun _ _ h => h)
  exact verifyBaseOC_trpN hL64 hL20 hF tags Gm.w4 hW hP _ b4 _

end Rungs

/-! ## 5. Non-vacuity -/

section NonVac

/-- A 64-byte node query. -/
def fxNode : QB 64 := (none, ⟨List.replicate 64 0, by simp⟩)

/-- A 47-byte squeeze query. -/
def fxSq : QB 64 := (none, ⟨List.replicate 47 0, by simp⟩)

theorem fx_nl : NL fxNode := by
  show (List.replicate 64 (0 : UInt8)).length ≠ 47
  simp

theorem fx_nl_fail : ¬ NL fxSq := fun h => h (by simp [fxSq])

/-- Honest: a 64-byte node query meets `NL`; control: a 47-byte query does not. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := NL fxNode ∧ ¬ NL fxSq

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), trivial, fx_nl, fx_nl_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RedTwP
