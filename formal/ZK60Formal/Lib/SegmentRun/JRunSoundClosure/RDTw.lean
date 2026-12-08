/-
D108, the S bundle's window system (the J7 instance lane), the hposN choice, item 2: **the tower records' length at
every oracle**, by the tower twins' own guards.

`RDSe2.vOCSE2` replays block `k`'s tower record `out.2.getD k []` capped at `nT = NRS`; the cap never bites when
every record is at most `NRS` long. The record is the terminal twin's (`TwTerm.jcTermOCHT`): the first rung's
recording replay, then the later chain's. Every recorded loop is bounded by a guard the twin checks BEFORE it
records (the fold's round count, the index loop's fuel, the column count), so at every oracle:

* **`RecB A n`** (the record of the twin `A` has at most `n` operations at every oracle) and its combinators
  `recB_mono`, `recB_wRet`, `recB_wLift`, `recB_wBind`, `recB_wOBind`, `recB_wOGuard`, `recB_wOps`;
* the primitives: `recB_sq`, `recB_ab`, `recB_chFp2`, `recB_drawField`, `recB_adv` (2), **`recB_fold`** (`2·|ms|`),
  **`recB_idx`** (the fuel), `recB_chIdx`, `recB_drawStep` (2), `recB_drawFold` (`2·|gs|`), `recB_draws`
  (`2 + 2·|gens|`), `recB_firstT0` (5), `blockT3_len`, `laterT3_len` (`1 + 2·|gens|`);
* the rungs: **`recB_first`** (`16 + 2·G.k + 5·G.a.checks`), **`recB_replay`** (`10 + 2·rowVars + 5·checks` of the
  source shape), **`recB_base`** (`7 + checks`), **`recB_later`** (`nLat Gm`, the sum over the two later rungs and the
  base), **`recB_termTower`**, **`recB_term`**, **`recB_blk`** (`nF + nLat cfg.later`, given the first rung's
  replay bound `nF`);
* the pass: **`spLoopT_recB`**, **`vSingOCT_recB`**, **`vOCJsTG_recB`**: every tower record of the recording pass has
  at most `N` operations when every block computation's record does.

Named premises: the first rung's replay bound `hF` (generic first rung; at S it is `recB_first`). None carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): one squeeze's twin meets `RecB _ 1`; failure control: it does not meet
`RecB _ 0` (the bound counts the recorded squeeze).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.VSingT
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunOpsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDLn
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDTw

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.SlotRep
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermBase
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (jcFirstT0Ops jcFirstStartOps jcBlockT3Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (FirstOCT jcTermTowerOCHT jcTermOCHT jcBlkOCT blkOCJT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT (StT spStepT spLoopT outOCT vSingOCT vOCJsTG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (outOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunOpsJ (inPre_pred)

/-! ## 1. The record bound and its combinators -/

section W

variable {L : ℕ} {α β : Type}

/-- **The twin `A` records at most `n` operations at every oracle.** -/
def RecB (A : OC (QB L) Dig (α × List Op)) (n : ℕ) : Prop := ∀ G : QB L → Dig, (A.run G).2.length ≤ n

theorem recB_mono {A : OC (QB L) Dig (α × List Op)} {n m : ℕ} (h : RecB A n) (hm : n ≤ m) : RecB A m :=
  fun G => (h G).trans hm

theorem recB_wRet (a : α) (n : ℕ) : RecB (L := L) (wRet a) n := fun _ => Nat.zero_le n

theorem recB_wLift (A : OC (QB L) Dig α) (n : ℕ) : RecB (wLift A) n := fun G => by
  unfold wLift
  rw [OC.run_bind]
  exact Nat.zero_le n

theorem recB_wBind {A : OC (QB L) Dig (α × List Op)} {k : α → OC (QB L) Dig (β × List Op)} {n m t : ℕ}
    (hA : RecB A n) (hk : ∀ a, RecB (k a) m) (h : n + m ≤ t) : RecB (wBind A k) t := fun G => by
  unfold wBind
  simp only [OC.run_bind]
  show ((A.run G).2 ++ ((k (A.run G).1).run G).2).length ≤ t
  rw [List.length_append]
  exact le_trans (Nat.add_le_add (hA G) (hk _ G)) h

theorem recB_wOBind {A : OC (QB L) Dig (Option α × List Op)} {k : α → OC (QB L) Dig (Option β × List Op)}
    {n m t : ℕ} (hA : RecB A n) (hk : ∀ a, RecB (k a) m) (h : n + m ≤ t) : RecB (wOBind A k) t := by
  unfold wOBind
  refine recB_wBind hA (fun x => ?_) h
  rcases x with _ | a
  · exact recB_wRet _ _
  · exact hk a

theorem recB_wOGuard (p : Prop) [Decidable p] {k : OC (QB L) Dig (Option β × List Op)} {n : ℕ}
    (hk : p → RecB k n) : RecB (wOGuard p k) n := by
  unfold wOGuard
  split_ifs with hp
  · exact hk hp
  · exact recB_wRet _ _

theorem recB_wOps (t : Tr) (ops : List Op) {n : ℕ} (h : ops.length ≤ n) : RecB (L := L) (wOps t ops) n :=
  fun G => by
    unfold wOps
    rw [OC.run_bind]
    exact h

end W

/-! ## 2. The primitives -/

section Prim

variable {L : ℕ}

theorem recB_sq (t : Tr) {n : ℕ} (h : 1 ≤ n) : RecB (L := L) (jcSqOCT t) n := fun G => by
  unfold jcSqOCT
  rw [OC.run_bind]
  exact h

theorem recB_ab (t : Tr) (l x : List UInt8) {n : ℕ} (h : 1 ≤ n) : RecB (L := L) (jcAbOCT t l x) n :=
  recB_wOps t _ h

theorem recB_chFp2 (t : Tr) {n : ℕ} (h : 1 ≤ n) : RecB (L := L) (jcChFp2OCT t) n :=
  recB_wBind (recB_sq t le_rfl) (fun _ => recB_wRet _ 0) h

theorem recB_drawField (t : Tr) (z : Bool) {n : ℕ} (h : 1 ≤ n) : RecB (L := L) (jcDrawFieldOCT t z) n :=
  recB_wBind (recB_sq t le_rfl) (fun _ => recB_wRet _ 0) h

theorem recB_adv (m : Fp2 × Fp2) (target : Fp2) (t : Tr) : RecB (L := L) (jcAdvanceOCT m target t) 2 := by
  unfold jcAdvanceOCT
  split
  · exact recB_wBind (n := 1) (m := 1) (recB_ab _ _ _ le_rfl)
      (fun _ => recB_wBind (n := 1) (m := 0) (recB_sq _ le_rfl) (fun _ => recB_wRet _ 0) le_rfl) le_rfl
  · exact recB_wRet _ _

theorem recB_fold : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr) (c : List Fp2),
    RecB (L := L) (jcFoldRoundsOCT ms pt tgt t c) (2 * ms.length)
  | [], _, _, _, _ => recB_wRet _ _
  | m :: ms, pt, tgt, t, c => by
    rw [jcFoldRoundsOCT]
    refine recB_wBind (n := 2) (m := 2 * ms.length) (recB_adv m tgt t) (fun o => ?_)
      (by rw [List.length_cons]; omega)
    rcases o with _ | ⟨x, tgt', t'⟩
    · exact recB_wRet _ _
    · exact recB_fold ms _ _ _ _

theorem recB_idx (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    RecB (L := L) (jcIdxLoopOCT bound fuel t rem acc) fuel
  | 0, _, _, _ => recB_wRet _ _
  | fuel + 1, t, rem, acc => by
    rw [jcIdxLoopOCT]
    by_cases h0 : rem = 0
    · simp only [h0, ↓reduceIte]
      exact recB_wRet _ _
    · simp only [h0, ↓reduceIte]
      refine recB_wBind (n := 1) (m := fuel) (recB_sq t le_rfl) (fun r => ?_) (by omega)
      by_cases h4 : rem ≤ 4
      · simp only [h4, ↓reduceIte]
        exact recB_wRet _ _
      · simp only [h4, ↓reduceIte]
        exact recB_idx bound fuel _ _ _

theorem recB_chIdx (t : Tr) (n bound : ℕ) : RecB (L := L) (jcChIdxOCT t n bound) n := by
  unfold jcChIdxOCT
  split_ifs
  · exact recB_wBind (recB_idx bound n t n []) (fun _ => recB_wRet _ 0) (Nat.add_zero n).le
  · exact recB_wRet _ _

theorem recB_drawStep (z : Bool) (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (g : ℕ × Fp2 × Fp2) :
    RecB (L := L) (jcDrawStepOCT z acc g) 2 := by
  unfold jcDrawStepOCT
  rcases acc with _ | ⟨tg, ps, t⟩
  · exact recB_wRet _ _
  · refine recB_wBind (n := 1) (m := 1) (recB_drawField t z le_rfl) (fun o => ?_) le_rfl
    rcases o with _ | ⟨a, t1⟩
    · exact recB_wRet _ _
    · refine recB_wBind (n := 1) (m := 0) (recB_drawField t1 z le_rfl) (fun o2 => ?_) le_rfl
      rcases o2 with _ | ⟨u, t2⟩
      · exact recB_wRet _ _
      · exact recB_wRet _ _

theorem recB_drawFold (z : Bool) : ∀ (acc : Option (Fp2 × List (ℕ × Fp2 × Fp2) × Tr)) (gs : List (ℕ × Fp2 × Fp2)),
    RecB (L := L) (jcDrawFoldOCT z acc gs) (2 * gs.length)
  | _, [] => recB_wRet _ _
  | acc, g :: gs => by
    rw [jcDrawFoldOCT]
    exact recB_wBind (n := 2) (m := 2 * gs.length) (recB_drawStep z acc g) (fun acc' => recB_drawFold z acc' gs)
      (by rw [List.length_cons]; omega)

theorem recB_draws (t : Tr) (label : List UInt8) (target : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (z : Bool) :
    RecB (L := L) (jcDrawsOCT t label target gens z) (2 + 2 * gens.length) := by
  unfold jcDrawsOCT
  refine recB_wBind (n := 1) (m := 1 + 2 * gens.length) (recB_ab _ _ _ le_rfl) (fun t1 => ?_) (by omega)
  refine recB_wBind (n := 1) (m := 2 * gens.length) (recB_drawField _ _ le_rfl) (fun o => ?_) le_rfl
  rcases o with _ | ⟨sc, t2⟩
  · exact recB_wRet _ _
  · exact recB_wBind (recB_drawFold z _ gens) (fun _ => recB_wRet _ 0) (Nat.add_zero _).le

theorem recB_firstT0 (kOpen : Dig) (G : FirstGeo) (parent : Dig) : RecB (L := L) (jcFirstT0OCT kOpen G parent) 5 :=
  recB_wBind (n := 0) (m := 5) (recB_wLift _ 0) (fun t => recB_wOps t _ (le_of_eq rfl)) le_rfl

theorem flat2_len (f : ℕ × Fp2 × Fp2 → List Op) (hf : ∀ g, (f g).length = 2) :
    ∀ gens : List (ℕ × Fp2 × Fp2), (gens.flatMap f).length = 2 * gens.length
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, List.length_append, hf, flat2_len f hf gs, List.length_cons]
    omega

theorem blockT3_len (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcBlockT3Ops pt gens).length = 1 + 2 * gens.length := by
  unfold jcBlockT3Ops
  rw [List.length_cons, flat2_len _ (fun _ => rfl)]
  omega

theorem laterT3_len (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (jcLaterT3Ops pt gens).length = 1 + 2 * gens.length := by
  unfold jcLaterT3Ops
  rw [List.length_cons, flat2_len _ (fun _ => rfl)]
  omega

end Prim

/-! ## 3. The rungs -/

section Rungs

variable {L : ℕ}

/-- **The first rung's recording replay records at most `16 + 2·G.k + 5·G.a.checks` operations.** -/
theorem recB_first (au : AuOC L) (tags : Role → MTag) (G : FirstGeo) (kOpen : Dig) (nttLog : ℕ) (allowZero : Bool)
    (src : BlockSrc) (parent : Dig) (ws : List Fp2) (aRoot hRoot : Dig) (p : FirstRungP) :
    RecB (jcFirstReplayOCT au tags G kOpen nttLog allowZero src parent ws aRoot hRoot p)
      (16 + 2 * G.k + 5 * G.a.checks) := by
  unfold jcFirstReplayOCT
  refine recB_wOGuard _ fun _ => ?_
  generalize claimBatch G.k G.a.width allowZero [(0, src.a), (G.a.rows, src.h)] ws = cb
  rcases cb with _ | ⟨tgt, ts⟩
  · exact recB_wRet _ _
  · refine recB_wOGuard _ fun hk => recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
    refine recB_wBind (n := 5) (m := 11 + 2 * G.k + 5 * G.a.checks) (recB_firstT0 _ _ _) (fun t0 => ?_) (by omega)
    refine recB_wBind (n := 6) (m := 5 + 2 * G.k + 5 * G.a.checks) (recB_wOps _ _ (le_of_eq rfl)) (fun t1 => ?_)
      (by omega)
    refine recB_wBind (n := 1) (m := 4 + 2 * G.k + 5 * G.a.checks) (recB_chFp2 _ le_rfl) (fun e => ?_) (by omega)
    refine recB_wOGuard _ fun _ => ?_
    refine recB_wOBind (n := 2 * G.k) (m := 4 + 5 * G.a.checks) (recB_mono (recB_fold _ _ _ _ _) (by rw [hk]))
      (fun r2 => ?_) (by omega)
    refine recB_wBind (n := 1) (m := 3 + 5 * G.a.checks) (recB_ab _ _ _ le_rfl) (fun t3 => ?_) (by omega)
    refine recB_wOBind (n := G.a.checks) (m := 3 + 4 * G.a.checks) (recB_chIdx _ _ _) (fun r3 => ?_) (by omega)
    refine recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
    refine recB_wOBind (n := 0) (m := 3 + 4 * G.a.checks) (recB_wLift _ 0) (fun gens => ?_) (by omega)
    refine recB_wOGuard _ fun hg => ?_
    refine recB_wBind (n := 1 + 2 * G.a.checks) (m := 2 + 2 * G.a.checks)
      (recB_wOps _ _ (by rw [blockT3_len]; omega)) (fun t4 => ?_) (by omega)
    exact recB_wOBind (n := 2 + 2 * G.a.checks) (m := 0) (recB_mono (recB_draws _ _ _ _ _) (by omega))
      (fun _ => recB_wRet _ _) (by omega)

/-- **A later rung's recording replay records at most `10 + 2·rowVars + 5·checks` of its source shape.** -/
theorem recB_replay (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch)
    (p : LaterP) : RecB (jcReplayOCT au tags nttLog T root b p) (10 + 2 * T.src.rowVars + 5 * T.src.checks) := by
  unfold jcReplayOCT
  refine recB_wOGuard _ fun hr => recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
  refine recB_wBind (n := 5) (m := 5 + 2 * T.src.rowVars + 5 * T.src.checks) (recB_wOps _ _ (le_of_eq rfl))
    (fun t0 => ?_) (by omega)
  refine recB_wOBind (n := 1) (m := 4 + 2 * T.src.rowVars + 5 * T.src.checks) (recB_drawField _ _ le_rfl)
    (fun r1 => ?_) (by omega)
  refine recB_wOGuard _ fun _ => ?_
  refine recB_wOBind (n := 2 * T.src.rowVars) (m := 4 + 5 * T.src.checks)
    (recB_mono (recB_fold _ _ _ _ _) (by rw [hr])) (fun r2 => ?_) (by omega)
  refine recB_wBind (n := 1) (m := 3 + 5 * T.src.checks) (recB_ab _ _ _ le_rfl) (fun t3 => ?_) (by omega)
  refine recB_wOBind (n := T.src.checks) (m := 3 + 4 * T.src.checks) (recB_chIdx _ _ _) (fun r3 => ?_) (by omega)
  refine recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
  refine recB_wOBind (n := 0) (m := 3 + 4 * T.src.checks) (recB_wLift _ 0) (fun gens => ?_) (by omega)
  refine recB_wOGuard _ fun hg => ?_
  refine recB_wBind (n := 1 + 2 * T.src.checks) (m := 2 + 2 * T.src.checks)
    (recB_wOps _ _ (by rw [laterT3_len]; omega)) (fun t4 => ?_) (by omega)
  exact recB_wOBind (n := 2 + 2 * T.src.checks) (m := 0) (recB_mono (recB_draws _ _ _ _ _) (by omega))
    (fun _ => recB_wRet _ _) (by omega)

/-- **The base's recording verifier records at most `7 + checks`.** -/
theorem recB_base (au : AuOC L) (tags : Role → MTag) (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    RecB (jcVerifyBaseOCT au tags s root b p) (7 + s.checks) := by
  unfold jcVerifyBaseOCT
  refine recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
  refine recB_wBind (n := 4) (m := 3 + s.checks) (recB_wOps _ _ (le_of_eq rfl)) (fun t1 => ?_) (by omega)
  refine recB_wOBind (n := 1) (m := 2 + s.checks) (recB_drawField _ _ le_rfl) (fun r1 => ?_) (by omega)
  refine recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
  refine recB_wBind (n := 2) (m := s.checks) (recB_wOps _ _ (le_of_eq rfl)) (fun t2 => ?_) (by omega)
  refine recB_wOBind (n := s.checks) (m := 0) (recB_chIdx _ _ _) (fun r3 => ?_) (by omega)
  refine recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => recB_wOGuard _ fun _ => ?_
  exact recB_wOBind (n := 0) (m := 0) (recB_wLift _ 0) (fun _ => recB_wRet _ _) le_rfl

/-- The later chain's record bound at a later geometry. -/
def nLat (Gm : LaterGeo) : ℕ :=
  (10 + 2 * Gm.w2.rowVars + 5 * Gm.w2.checks) + ((10 + 2 * Gm.w3.rowVars + 5 * Gm.w3.checks) + (7 + Gm.w4.checks))

/-- **The later chain's recording twin records at most `nLat Gm`.** -/
theorem recB_later (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (p : LaterTail) : RecB (jcLaterChainOCT au tags nttLog Gm w2Root b2 p) (nLat Gm) := by
  unfold jcLaterChainOCT
  exact recB_wOBind (recB_replay au tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 p.second)
    (fun b3 => recB_wOBind (recB_replay au tags nttLog ⟨Gm.w3, Gm.w4⟩ p.second.nextRoot b3 p.third)
      (fun b4 => recB_base au tags Gm.w4 p.third.nextRoot b4 p.base) le_rfl) le_rfl

end Rungs

/-! ## 4. The terminal part and the block computation -/

section Term

variable {L : ℕ} {SrcC FP : Type}

/-- **The terminal tower twin records at most `nF + nLat cfg.later`**, given the first rung's replay bound `nF`. -/
theorem recB_termTower (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nF : ℕ)
    (hF : ∀ sc cx ws a h fp, RecB (F.repT sc cx ws a h fp) nF) (sc : SrcC) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) :
    RecB (jcTermTowerOCHT au tags cfg F sc outer aRoot hRoot va vh bytes) (nF + nLat cfg.later) := by
  unfold jcTermTowerOCHT
  refine recB_wOBind (n := 0) (recB_wLift _ 0) (fun d => ?_) (Nat.zero_add _).le
  refine recB_wOBind (n := 0) (recB_wLift _ 0) (fun r => ?_) (Nat.zero_add _).le
  refine recB_wBind (n := 0) (recB_wLift _ 0) (fun cx => ?_) (Nat.zero_add _).le
  exact recB_wOBind (hF _ _ _ _ _ _) (fun b2 => recB_later au tags cfg.nttLog cfg.later _ b2 _) le_rfl

theorem recB_term (au : AuOC L) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L SrcC FP) (nB : ℕ → ℕ) (nF : ℕ)
    (hF : ∀ sc cx ws a h fp, RecB (F.repT sc cx ws a h fp) nF) (j : ℕ) (fr : Core × Option (List UInt8))
    (sc : SrcC × List Fp2 × List Fp2) (tM : Tr) :
    RecB (jcTermOCHT au tags cfg F nB j fr sc tM) (nF + nLat cfg.later) := by
  unfold jcTermOCHT
  split_ifs
  · exact recB_wBind (recB_termTower au tags cfg F nF hF _ _ _ _ _ _ _) (fun _ => recB_wRet _ 0)
      (Nat.add_zero _).le
  · exact recB_wRet _ _

/-- **A block computation's tower record is its terminal part's**: at most `N` when the terminal twin's is. -/
theorem recB_blkT (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (N : ℕ) (hT : ∀ j fr sc t, RecB (termOCT j fr sc t) N) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    RecB (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) N := by
  unfold jcBlkOCT
  refine recB_wBind (n := 0) (recB_wLift _ 0) (fun t0 => ?_) (Nat.zero_add _).le
  refine recB_wBind (n := 0) (recB_wLift _ 0) (fun sc => ?_) (Nat.zero_add _).le
  refine recB_wBind (n := 0) (recB_wLift _ 0) (fun tM => ?_) (Nat.zero_add _).le
  exact recB_wBind (hT _ _ _ _) (fun _ => recB_wBind (n := 0) (recB_wLift _ 0) (fun _ => recB_wRet _ 0) le_rfl)
    (Nat.add_zero _).le

/-- **J's recording block computation's record is at most `nF + nLat cfg.later`.** -/
theorem recB_blk (au : AuOC L) (J : ℕ → JParams BlockSrc FP) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FP) (nF : ℕ)
    (hF : ∀ sc cx ws a h fp, RecB (F.repT sc cx ws a h fp) nF) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    RecB (blkOCJT au J bdig0 nB d0 tags cfg F j fr t) (nF + nLat cfg.later) :=
  recB_blkT J _ bdig0 nB _ _ _ (fun j' fr' sc t' => recB_term au tags cfg F nB nF hF j' fr' sc t') j fr t

end Term

/-! ## 5. The recording pass -/

section Pass

variable {L : ℕ} {Bytes InSeg Oo : Type}

/-- **Every record in the list has at most `N` operations.** -/
def AllLe (N : ℕ) (rs : List (List Op)) : Prop := ∀ r ∈ rs, r.length ≤ N

theorem allLe_snoc {N : ℕ} {rs : List (List Op)} {r : List Op} (h : AllLe N rs) (hr : r.length ≤ N) :
    AllLe N (rs ++ [r]) := by
  intro x hx
  rcases List.mem_append.mp hx with h1 | h1
  · exact h x h1
  · rw [List.mem_singleton.mp h1]
    exact hr

theorem allLe_rep (N n : ℕ) : AllLe N (List.replicate n []) := fun r hr => by
  rw [List.eq_of_mem_replicate hr]
  exact Nat.zero_le _

theorem allLe_getD {N : ℕ} {rs : List (List Op)} (h : AllLe N rs) (k : ℕ) : (rs.getD k []).length ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : rs[k]? with
  | none => exact Nat.zero_le _
  | some r => exact h r (List.mem_of_getElem? hk)

/-- **The recording loop's records are within `N`** when every block computation's record is. -/
theorem spLoopT_recB (G : QB L → Dig)
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
    (o0 : JOut) (segs : List Bytes) (N : ℕ) (hB : ∀ j fr t, RecB (blkOCT j fr t) N) (x : Tr × List Op) :
    ∀ n, AllLe N ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).2
  | 0 => by
    intro r hr
    cases hr
  | n + 1 => by
    rw [spLoopT, OC.run_bind]
    have ih := spLoopT_recB G decFC posC b blkOCT bdig0 o0 segs N hB x n
    generalize (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G = y at ih
    unfold spStepT
    have hd : AllLe N (y.2 ++ [[]]) := allLe_snoc ih (Nat.zero_le _)
    rcases segs[n + 1]? with _ | raw
    · exact hd
    · simp only [OC.run_bind]
      rcases (decFC n raw b ((posC y.1.1.1).run G)).run G with _ | d
      · exact hd
      · dsimp only
        rw [OC.run_bind]
        exact allLe_snoc ih (hB n d.1 y.1.1.1 G)

/-- **The recording pass's tower records are within `N`** when every block computation's record is. -/
theorem vSingOCT_recB (G : QB L → Dig) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (bdig0 : ℕ → Dig) (st0 : Tr → Dig)
    (posC : Tr → OC (QB L) Dig Dig) (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig)))
    (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (o0 : JOut) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (segs : List Bytes) (N : ℕ)
    (hB : ∀ j fr t, RecB (blkOCT j fr t) N) :
    AllLe N ((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run
      G).2 := by
  unfold vSingOCT
  refine inPre_pred (fun r : ((List JOut × Option Oo) × List (List Op) × List Op) × List (List Op) => AllLe N r.2)
    G domain key hdr inOps inLen stmtD0 st0 posC decInC segs _ _ (allLe_rep N nb) ?_
  intro t0 x
  rw [OC.run_bind]
  have h := spLoopT_recB G decFC posC (st0 t0) blkOCT bdig0 o0 segs N hB x nb
  generalize (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).run G = y at h
  unfold outOCT
  rw [OC.run_bind]
  exact h

end Pass

section J

open ZK60.Exec.StageV (IncV StageSeg IncCtx)
open ZK60.ProtocolClassify (RtPart)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)

variable {L : ℕ} {PB FPj : Type}

/-- **J's recording pass: every tower record is within `nF + nLat cfg.later`** (generic in the authenticator and the
decoders, given the first rung's replay bound `nF`). -/
theorem vOCJsTG_recB (G : QB L → Dig) (au : AuOC L) (domain : List UInt8) (key : Option Dig) (hdr : List Op)
    (Vi : IncV) (p : RtPart) (cx0 : IncCtx) (V : PublicInstance PB)
    (decIn : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (JInSeg Vi p × Dig × Dig)))
    (decF : ℕ → List UInt8 → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
    (decOut : List UInt8 → Dig → Dig → OC (QB L) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
    (J : ℕ → JParams BlockSrc FPj) (nB : ℕ → ℕ)
    (d0 : BlockSrc × List Fp2 × List Fp2) (tags : Role → MTag) (cfg : BlockCfg) (F : FirstOCT L BlockSrc FPj)
    (o0 : JOut) (segs : List (List UInt8)) (nF : ℕ) (hF : ∀ sc cx ws a h fp, RecB (F.repT sc cx ws a h fp) nF) :
    AllLe (nF + nLat cfg.later)
      ((vOCJsTG au domain key hdr Vi p cx0 V decIn decF decOut J nB d0 tags cfg F o0 segs).run G).2 :=
  vSingOCT_recB G domain key hdr _ _ _ _ _ _ decIn decF _ o0 blocks decOut segs _
    (recB_blk au J V.blockDigest nB d0 tags cfg F nF hF)

end J

/-! ## 6. At S -/

section AtS

open ZK60.ProtocolClassify (ClsStmt)
open ZK60.Exec.StageV (StageSeg)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (vOCS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDLn (NRS NRS_eq)

/-- **S's tower record bound**: the first rung's `16 + 2·7 + 5·275 = 1,405` and the later chain's
`(10 + 12 + 690) + (10 + 12 + 600) + (7 + 120) = 1,461`. -/
def nTS : ℕ := 1405 + 1461

theorem nTS_eq : nTS = 2866 := rfl

theorem nTS_le : nTS ≤ NRS := by
  rw [nTS_eq, NRS_eq]
  norm_num

theorem first_numS (kO : Dig) (n : ℕ) :
    16 + 2 * (blockFirstGeometry kO n).k + 5 * (blockFirstGeometry kO n).a.checks = 1405 := by
  have e : blockFirstGeometry kO n = ⟨shpAV2, shpHV2, laterV2.w2⟩ := rfl
  have hk : (blockFirstGeometry kO n).k = 7 := by
    rw [e]
    decide
  have hc : (blockFirstGeometry kO n).a.checks = 275 := rfl
  rw [hk, hc]

theorem nLat_S : nLat laterV2 = 1461 := by decide

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig → OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut)

/-- **AT S, EVERY TOWER RECORD OF THE RECORDING PASS HAS AT MOST `nTS = 2,866` OPERATIONS**, at every input and
oracle (any OUT-C decoder). -/
theorem vOCS_towLen (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    AllLe nTS ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2 := by
  have h : AllLe (16 + 2 * (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).k
      + 5 * (blockFirstGeometry (cfg.pubAt b.1).blockKey (cfg.pubAt b.1).nttLog).a.checks
      + nLat (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later)
      ((vOCS Lq cfg sJ decOut d0 o0 b).run G).2 :=
    vOCJsTG_recB G (auLeaf (lrV2OC (L := Lq)).oc) cfg.domain cfg.key _ _ _ _ (cfg.pubAt b.1) _ _
      (decOut b.1) _ _ d0 _ (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt b.1))
      o0 b.2 _ (fun _ _ _ _ _ _ => recB_first _ _ _ _ _ _ _ _ _ _ _ _)
  rw [first_numS] at h
  have e : (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later = laterV2 := rfl
  rw [e, nLat_S] at h
  exact h

/-- **AT S BLOCK `k`'S TOWER RECORD NEVER EXCEEDS THE REPLAY CAP `nT = NRS`**, at every input and oracle. -/
theorem vOCS_towLen_NRS (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) (k : ℕ) :
    ((((vOCS Lq cfg sJ decOut d0 o0 b).run G).2).getD k []).length ≤ NRS :=
  (allLe_getD (vOCS_towLen Lq cfg sJ decOut d0 o0 b G) k).trans nTS_le

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Honest: one squeeze's twin records within `1`. Failure control: not within `0`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Tr
  premises t := ∀ G : QB 256 → Dig, ((jcSqOCT (L := 256) t).run G).2 = [Op.squeeze]
  honestAccepts t := RecB (L := 256) (jcSqOCT t) 1 ∧ ¬ RecB (L := 256) (jcSqOCT t) 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨⟨zeroDig, 0, none⟩, fun G => ncSqT_rec G _, recB_sq _ le_rfl, fun h => by
    have := h (fun _ => zeroDig)
    rw [ncSqT_rec] at this
    simp at this⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDTw
