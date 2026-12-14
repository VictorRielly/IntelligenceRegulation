/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, the census window's step list, part 2: **the census
rule `WfC` and the whole-step parse of the census operations on an accepting census replay**.

The census window's heads (`SBHdC.hdCen`) are the lifted heads of `CBHdr.parseR (fun c => Wf (c + off (some kJ)))`
of the census operations `SBHdC.cenOps` (the child's eight header absorbs, then the record of `SBRb2.jVerT`). Here:

* **`nsCen Gm := rsRep sJ ++ rsLat Gm`**: the census chain's squeeze runs (the joint first rung's `ε`, its
  `sJ.rowVars` fold rounds, its `idxN` positions and `1 + 2·sJ.checks` BAT draws, then the later chain's runs
  `SWTwB.rsLat`); **`WfC ns c := Link.wRuns 0 ns c.toNat`** (the census rule, offset `0`), `WfC_pos`, `WfC_le`;
* **`stpOK_WfC`**: a step list whose squeeze runs are `ns` (summing below `2^64`) is whole-stepped under `WfC ns`
  from counter `0`;
* `chIdxT_len`, **`rpT_recL`**, **`chainT_recL`**: the recording rungs' records (as `SBRec.rpT_rec`,
  `SBRec.chainT_rec`) with the lengths kept: `|rounds| = rowVars` and `|gens| = checks`, so the BAT draw counts are
  the geometry's `1 + 2·checks`;
* **`Zc`** (the census step list: the child's absorbs, `SBRec.fjStpsC`, both later rungs' `LaterRd.lStps`,
  BASE's `LaterBaseRd.bStps`), **`sqLs_Zc`** (its runs are `nsCen` at the shape's lengths), **`stpOK_Zc`**,
  **`parse_Zc`** (`parseR` of its operations IS `Zc`, at any offset map that is `0` at `some kJ`);
* **`cenOps_Zc`**: on an accepting recording joint verification, the census operations ARE the operations of a `Zc`
  at the run's values (first rung, both later rungs, BASE: run equations returned), and their parse IS that `Zc`;
* at S (`shield3bOutJointGeo`): `geoS` (positive check counts), `sumS` (the runs sum below `2^64`).

Named premises: only public-geometry facts (positive check counts, the run sum below `2^64`), discharged at S by
`decide`. No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a two-run step list parses under `WfC [2, 1]` (`fx_parse`); failure
control: under `WfC [1, 1]` the same list is not whole-stepped (`fx_fail`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBRec
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHdC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTwB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBOf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcDrawFieldOC jcFoldRoundsOC jcChIdxOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung (jcLaterT0Ops jcLaterT3Ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_rec wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRecJ (none_ne wBind_eq wOGuard_some wOBind_some wOps_run jcAbOCT_run
  wLift_fst foldOpsT foldT_rec chIdxT_rec drawsT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFjT (firstJointOCAT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (s2C t3StpsC batStpsC foldAbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC lStps_ops fjT_rec jVerT_rec jcLaterColsOCA_len bsT_rec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps cenOps_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA (sqLs sqLs_append idxN stpOK_sqLs idxN_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsRep rsLat)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps lPre rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps bPre rsB0 bMsg rsB1)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

/-! ## 1. The census rule -/

section Rule

/-- `idxN` (the twins' index-loop count) is `idxCnt`. -/
theorem idxN_idxCnt : ∀ f r : ℕ, idxN f r = idxCnt f r
  | 0, _ => rfl
  | f + 1, r => by
    show (if r = 0 then 0 else if r ≤ 4 then 1 else 1 + idxN f (r - 4))
      = (if r = 0 then 0 else if r ≤ 4 then 1 else idxCnt f (r - 4) + 1)
    rw [idxN_idxCnt f (r - 4), Nat.add_comm 1]

/-- **The census chain's squeeze runs**: the joint first rung's, then the later chain's. -/
def nsCen (Gm : LaterGeo) : List ℕ := rsRep sJ ++ rsLat Gm

/-- **THE CENSUS RULE**: the runs `ns` back to back from counter `0`, every other counter `1`. -/
def WfC (ns : List ℕ) : UInt64 → ℕ := fun c => Link.wRuns 0 ns c.toNat

theorem WfC_pos (ns : List ℕ) (h : ∀ n ∈ ns, 0 < n) : ∀ k, 0 < WfC ns k := fun k => Link.wRuns_pos 0 ns h k.toNat

theorem WfC_le (ns : List ℕ) (h : ∀ n ∈ ns, n ≤ 2 ^ 64) : ∀ k, WfC ns k ≤ 2 ^ 64 :=
  fun k => Link.wRuns_le 0 ns (2 ^ 64) Nat.one_le_two_pow h k.toNat

/-- **A step list whose squeeze runs are `ns` is whole-stepped under `WfC ns`** from counter `0`. -/
theorem stpOK_WfC (Z : List Link.Stp) (ns : List ℕ) (e : sqLs Z = ns) (hpos : ∀ n ∈ ns, 0 < n)
    (hs : ns.sum < 2 ^ 64) : Link.StpOK (WfC ns) 0 Z := by
  have h := stpOK_sqLs (WfC ns) Z 0 0 ns (by rw [e]) (by rw [e]; exact hpos) (fun i hi => by
    rw [e] at hi
    unfold WfC
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  exact h

theorem rsRep_pos (s : Shp) (h : 0 < s.checks) : ∀ n ∈ rsRep s, 0 < n := by
  intro n hn
  simp only [rsRep, List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | ⟨-, rfl⟩ | rfl | rfl
  · exact Nat.one_pos
  · exact Nat.one_pos
  · exact idxN_pos _ h
  · omega

theorem nsCen_pos (Gm : LaterGeo)
    (hG : 0 < sJ.checks ∧ 0 < Gm.w2.checks ∧ 0 < Gm.w3.checks ∧ 0 < Gm.w4.checks) : ∀ n ∈ nsCen Gm, 0 < n := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  intro n hn
  simp only [nsCen, rsLat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | rfl | rfl
  · exact rsRep_pos sJ h1 n h
  · exact rsRep_pos _ h2 n h
  · exact rsRep_pos _ h3 n h
  · exact Nat.one_pos
  · exact idxN_pos _ h4

end Rule

/-! ## 2. Squeeze runs of the census steps -/

section Runs

theorem sqLs_rdStps : ∀ rs : List (List UInt8 × List UInt8 × ℕ), sqLs (rdStps rs) = rs.map (fun r => r.2.2)
  | [] => rfl
  | r :: rs => by
    have ih := sqLs_rdStps rs
    unfold rdStps at ih ⊢
    rw [List.flatMap_cons, sqLs_append, ih]
    rfl

theorem sqLs_foldStps : ∀ fs : List (List UInt8 × List UInt8), sqLs (foldStps fs) = List.replicate fs.length 1
  | [] => rfl
  | f :: fs => by
    have ih := sqLs_foldStps fs
    unfold foldStps at ih ⊢
    rw [List.flatMap_cons, sqLs_append, ih, List.length_cons, List.replicate_succ]
    rfl

theorem sqLs_flatMap_nil {β : Type} (f : β → List Link.Stp) (hf : ∀ x, sqLs (f x) = []) :
    ∀ xs : List β, sqLs (xs.flatMap f) = []
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, sqLs_append, hf x, sqLs_flatMap_nil f hf xs]; rfl

theorem sqLs_t3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : sqLs (t3StpsC pt gens) = [] := by
  unfold t3StpsC
  exact sqLs_flatMap_nil _ (fun _ => rfl) gens

theorem sqLs_lt3 (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : sqLs (lt3Stps pt gens) = [] := by
  unfold lt3Stps
  exact sqLs_flatMap_nil _ (fun _ => rfl) gens

theorem sqLs_fjStpsC (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    sqLs (fjStpsC ms rs w2 tgt pt gens)
      = 1 :: (List.replicate rs.length 1 ++ [idxCnt sJ.checks sJ.checks, 1 + 2 * gens.length]) := by
  unfold fjStpsC s2C batStpsC
  rw [sqLs_append, sqLs_append, sqLs_t3]
  show 1 :: sqLs (foldStps (foldAbC rs) ++ _) ++ ([] ++ [1 + 2 * gens.length]) = _
  rw [sqLs_append, sqLs_foldStps]
  simp [foldAbC]
  rfl

theorem sqLs_lStps (T : Trans) (root : Dig) (b : Batch) (p : LaterP) (m2 : ℕ) (pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) :
    sqLs (lStps T root b p m2 pt gens wB) = 1 :: (List.replicate p.fold.rounds.length 1 ++ [m2, wB]) := by
  unfold lStps
  rw [sqLs_append, sqLs_append, sqLs_append, sqLs_lt3, sqLs_rdStps, sqLs_rdStps]
  show [] ++ (_ ++ ([] ++ _)) = _
  simp [rsL, rsLB, fRs, Function.comp_def]

theorem sqLs_bStps (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2 : ℕ) : sqLs (bStps s root b p m2) = [1, m2] :=
  rfl

theorem sqLs_child (kJ key : Dig) (J : JointGeo) (root : Dig) (t : Tr) :
    sqLs (Link.opsStps (jointChildOps kJ key J root t)) = [] := rfl

end Runs

/-! ## 3. The census step list, its rule and its parse -/

section Zc

/-- **THE CENSUS STEP LIST**: the child's eight header absorbs, the joint first rung's steps, both later rungs' steps
(BAT draws at the geometry's `1 + 2·checks`), BASE's steps. -/
def Zc (kJ key : Dig) (J : JointGeo) (root : Dig) (trial : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig)
    (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2)) : List Link.Stp :=
  Link.opsStps (jointChildOps kJ key J root trial) ++ (fjStpsC ms rs w2 tgt pt gens
    ++ (lStps ⟨J.later.w2, J.later.w3⟩ w2 b2 tl.second (idxCnt J.later.w2.checks J.later.w2.checks) pt2 gens2
        (1 + 2 * J.later.w2.checks)
      ++ (lStps ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt J.later.w3.checks J.later.w3.checks)
          pt3 gens3 (1 + 2 * J.later.w3.checks)
        ++ bStps J.later.w4 tl.third.nextRoot b4 tl.base (idxCnt J.later.w4.checks J.later.w4.checks))))

variable (kJ key : Dig) (J : JointGeo) (root : Dig) (trial : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig)
  (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
  (gens2 gens3 : List (ℕ × Fp2 × Fp2))

/-- **The census step list's runs are `nsCen`** at the shape's lengths. -/
theorem sqLs_Zc (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks)
    (h3 : tl.second.fold.rounds.length = J.later.w2.rowVars) (h4 : tl.third.fold.rounds.length = J.later.w3.rowVars) :
    sqLs (Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3) = nsCen J.later := by
  unfold Zc nsCen rsLat rsRep
  rw [sqLs_append, sqLs_child, sqLs_append, sqLs_fjStpsC, sqLs_append, sqLs_lStps, sqLs_append, sqLs_lStps,
    sqLs_bStps, h1, h2, h3, h4]
  simp only [idxN_idxCnt, List.nil_append, List.cons_append, List.append_assoc]

/-- **THE CENSUS STEP LIST IS WHOLE-STEPPED UNDER THE CENSUS RULE** from counter `0`. -/
theorem stpOK_Zc (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks)
    (h3 : tl.second.fold.rounds.length = J.later.w2.rowVars) (h4 : tl.third.fold.rounds.length = J.later.w3.rowVars)
    (hG : 0 < sJ.checks ∧ 0 < J.later.w2.checks ∧ 0 < J.later.w3.checks ∧ 0 < J.later.w4.checks)
    (hs : (nsCen J.later).sum < 2 ^ 64) :
    Link.StpOK (WfC (nsCen J.later)) 0 (Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3) :=
  stpOK_WfC _ _ (sqLs_Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3 h1 h2 h3 h4)
    (nsCen_pos J.later hG) hs

/-- **THE PARSE OF THE CENSUS OPERATIONS IS `Zc`**, at any offset map that is `0` at the census key. -/
theorem parse_Zc (off : Option Dig → UInt64) (hoff : off (some kJ) = 0) (h1 : rs.length = sJ.rowVars)
    (h2 : gens.length = sJ.checks)
    (h3 : tl.second.fold.rounds.length = J.later.w2.rowVars) (h4 : tl.third.fold.rounds.length = J.later.w3.rowVars)
    (hG : 0 < sJ.checks ∧ 0 < J.later.w2.checks ∧ 0 < J.later.w3.checks ∧ 0 < J.later.w4.checks)
    (hs : (nsCen J.later).sum < 2 ^ 64) :
    CBHdr.parseR (fun c => WfC (nsCen J.later) (c + off (some kJ)))
        (Link.stpsOps (Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3))
      = Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3 := by
  have e : (fun c => WfC (nsCen J.later) (c + off (some kJ))) = WfC (nsCen J.later) := funext fun c => by
    rw [hoff, show (0 : UInt64) = UInt64.ofNat 0 from rfl, Link.u64_add_ofNat_zero]
  rw [e]
  exact CBHdr.parseR_eq _ _ _ rfl (stpOK_Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3
    h1 h2 h3 h4 hG hs)

end Zc

/-! ## 4. The recording rungs' records with their lengths -/

section Rec

variable {L : ℕ} (Gr : QB L → Dig)

/-- The twin index loop returns exactly `n` positions. -/
theorem chIdxT_len (t : Tr) (n bound : ℕ) (x : List ℕ × Tr)
    (h : ((jcChIdxOCT (L := L) t n bound).run Gr).1 = some x) : x.1.length = n := by
  rw [prj_run, prj_jcChIdxOCT, TermPrim.jcChIdxOC_run] at h
  exact SBOf.chIdx_len (liftH Gr) t n bound x.1 x.2 h

/-- **THE RECORD OF AN ACCEPTING LATER RUNG, WITH ITS LENGTHS** (any column authenticator). -/
theorem rpT_recL (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (T : Trans) (root : Dig) (b : Batch) (p : LaterP)
    (b' : Batch) (h : ((jcReplayOCT au tags nttLog T root b p).run Gr).1 = some b') :
    ∃ (r2 : List Fp2 × Fp2 × Tr × List Fp2) (gens : List (ℕ × Fp2 × Fp2)),
      p.fold.rounds.length = T.src.rowVars ∧ gens.length = T.src.checks
      ∧ ((jcReplayOCT au tags nttLog T root b p).run Gr).2
          = Link.stpsOps (lStps T root b p (idxCnt T.src.checks T.src.checks) r2.2.1 gens (1 + 2 * T.src.checks)) := by
  unfold jcReplayOCT at h ⊢
  obtain ⟨g1, e1⟩ := wOGuard_some Gr _ _ h
  rw [e1] at h ⊢
  obtain ⟨-, e2⟩ := wOGuard_some Gr _ _ h
  rw [e2] at h ⊢
  obtain ⟨-, e3⟩ := wOGuard_some Gr _ _ h
  rw [e3] at h ⊢
  rw [wBind_eq Gr (wOps b.tr (jcLaterT0Ops T root b p)) _ _ _ (wOps_run Gr b.tr (jcLaterT0Ops T root b p))] at h ⊢
  generalize runOps (liftH Gr) b.tr (jcLaterT0Ops T root b p) = t0 at h ⊢
  obtain ⟨r1, -, h, hrec1⟩ := wOBind_some Gr (jcDrawFieldOCT _ b.allowZero) _ h
  rw [hrec1, BatRecJ.jcDrawFieldOCT_snd]
  obtain ⟨-, e4⟩ := wOGuard_some Gr _ _ h
  rw [e4] at h ⊢
  obtain ⟨r2, hr2, h, hrec2⟩ := wOBind_some Gr _ _ h
  rw [hrec2, foldT_rec Gr _ _ _ _ _ r2 hr2]
  rw [wBind_eq Gr _ _ _ _ (jcAbOCT_run Gr _ _ _)] at h ⊢
  obtain ⟨r3, hr3, h, hrec3⟩ := wOBind_some Gr _ _ h
  rw [hrec3, chIdxT_rec Gr _ _ _ r3 hr3]
  obtain ⟨g5, e5⟩ := wOGuard_some Gr _ _ h
  rw [e5] at h ⊢
  obtain ⟨-, e6⟩ := wOGuard_some Gr _ _ h
  rw [e6] at h ⊢
  obtain ⟨gens, hg, h, hrec4⟩ := wOBind_some Gr _ _ h
  rw [hrec4, wLift_run]
  rw [wLift_fst] at hg
  obtain ⟨-, e7⟩ := wOGuard_some Gr _ _ h
  rw [e7] at h ⊢
  rw [wBind_eq Gr (wOps r3.2 _) _ _ _ (wOps_run Gr r3.2 _)] at h ⊢
  obtain ⟨r5, hr5, -, hrec5⟩ := wOBind_some Gr _ _ h
  rw [hrec5, drawsT_rec Gr _ _ _ _ _ r5 hr5]
  have hlen : gens.length = T.src.checks := by
    rw [jcLaterColsOCA_len Gr au tags T root r2.1 _ gens hg, List.length_zip, ← g5, Nat.min_self]
    exact chIdxT_len Gr _ _ _ r3 hr3
  refine ⟨r2, gens, g1, hlen, ?_⟩
  rw [← hlen, lStps_ops]
  simp only [wRet, OC.run, List.append_nil, List.nil_append, List.cons_append]

/-- **THE RECORD OF AN ACCEPTING LATER CHAIN, WITH ITS LENGTHS**. -/
theorem chainT_recL (au : AuOC L) (tags : Role → MTag) (nttLog : ℕ) (Gm : LaterGeo) (w2Root : Dig) (b2 : Batch)
    (tl : LaterTail) (t' : Tr) (h : ((jcLaterChainOCT au tags nttLog Gm w2Root b2 tl).run Gr).1 = some t') :
    ∃ (b3 b4 : Batch) (pt2 pt3 : Fp2) (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      ((jcReplayOCT au tags nttLog ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second).run Gr).1 = some b3
      ∧ ((jcReplayOCT au tags nttLog ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third).run Gr).1 = some b4
      ∧ ((jcVerifyBaseOCT au tags Gm.w4 tl.third.nextRoot b4 tl.base).run Gr).1 = some t'
      ∧ tl.second.fold.rounds.length = Gm.w2.rowVars ∧ gens2.length = Gm.w2.checks
      ∧ tl.third.fold.rounds.length = Gm.w3.rowVars ∧ gens3.length = Gm.w3.checks
      ∧ ((jcLaterChainOCT au tags nttLog Gm w2Root b2 tl).run Gr).2
          = Link.stpsOps (lStps ⟨Gm.w2, Gm.w3⟩ w2Root b2 tl.second (idxCnt Gm.w2.checks Gm.w2.checks) pt2 gens2
              (1 + 2 * Gm.w2.checks))
            ++ (Link.stpsOps (lStps ⟨Gm.w3, Gm.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt Gm.w3.checks Gm.w3.checks)
              pt3 gens3 (1 + 2 * Gm.w3.checks))
            ++ Link.stpsOps (bStps Gm.w4 tl.third.nextRoot b4 tl.base (idxCnt Gm.w4.checks Gm.w4.checks))) := by
  unfold jcLaterChainOCT at h ⊢
  obtain ⟨b3, hb3, h, hrec1⟩ := wOBind_some Gr _ _ h
  obtain ⟨b4, hb4, h, hrec2⟩ := wOBind_some Gr _ _ h
  obtain ⟨r2, gens2, l2, g2, hR2⟩ := rpT_recL Gr au tags nttLog _ _ b2 _ b3 hb3
  obtain ⟨r3, gens3, l3, g3, hR3⟩ := rpT_recL Gr au tags nttLog _ _ b3 _ b4 hb4
  refine ⟨b3, b4, r2.2.1, r3.2.1, gens2, gens3, hb3, hb4, h, l2, g2, l3, g3, ?_⟩
  rw [hrec1, hrec2, hR2, hR3, bsT_rec Gr au tags _ _ b4 _ t' h]

/-- **ON AN ACCEPTING RECORDING JOINT VERIFICATION THE CENSUS OPERATIONS ARE A `Zc`'s, AND THEIR PARSE IS IT**: the
first rung's values (`SBRec.fjT_rec`'s), the later chain's (`chainT_recL`), with their run equations. -/
theorem cenOps_Zc (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) (kJ : Dig) (J : JointGeo) {σ : Type}
    (b : σ) (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig) (hk : x.1.key = some key)
    (tl : LaterTail) (t' : Tr)
    (hacc : ((jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr).1 = some t')
    (off : Option Dig → UInt64) (hoff : off (some kJ) = 0)
    (hG : 0 < sJ.checks ∧ 0 < J.later.w2.checks ∧ 0 < J.later.w3.checks ∧ 0 < J.later.w4.checks)
    (hs : (nsCen J.later).sum < 2 ^ 64) :
    ∃ (b2 : Batch) (tgt : Fp2) (ts : List WTerm) (r1 : Fp2 × Tr) (r2 : List Fp2 × Fp2 × Tr × List Fp2)
      (r3 : List ℕ × Tr) (gens : List (ℕ × Fp2 × Fp2)) (b3 b4 : Batch) (pt2 pt3 : Fp2)
      (gens2 gens3 : List (ℕ × Fp2 × Fp2)),
      ((firstJointOCAT au tags C x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2).run Gr).1 = some b2
      ∧ claimBatch sJ.rowVars sJ.width true [(0, x.2.2.1.map fun c => (c.terms, c.value))] z.2.2 = some (tgt, ts)
      ∧ ((jcDrawFieldOCT (L := L) (runOps (liftH Gr) z.2.1
          [.absorb (ascii "joint-classifier-fold-target") ([tgt].flatMap Fp2.toBytes),
           .absorb (ascii "joint-classifier-fold-mask-sum") ([x.2.2.2.fold.maskSum].flatMap Fp2.toBytes)]) true).run
            Gr).1 = some r1
      ∧ ((jcFoldRoundsOCT (L := L) x.2.2.2.fold.rounds [] (x.2.2.2.fold.maskSum.add (r1.1.mul tgt)) r1.2 []).run
          Gr).1 = some r2
      ∧ ((jcChIdxOCT (L := L) (r2.2.2.1.absorb (liftH Gr) (ascii "joint-classifier-w2-root-before-source-columns")
          x.2.2.2.nextRoot.toList) sJ.checks sJ.domain).run Gr).1 = some r3
      ∧ (CenFjOCSJ.jcSrcColsOCA au tags x.2.1 r2.1 (r3.1.zip x.2.2.2.cols)).run Gr = some gens
      ∧ ((jcReplayOCT au tags nL ⟨J.later.w2, J.later.w3⟩ x.2.2.2.nextRoot b2 tl.second).run Gr).1 = some b3
      ∧ ((jcReplayOCT au tags nL ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third).run Gr).1 = some b4
      ∧ ((jcVerifyBaseOCT au tags J.later.w4 tl.third.nextRoot b4 tl.base).run Gr).1 = some t'
      ∧ x.2.2.2.fold.rounds.length = sJ.rowVars ∧ gens.length = sJ.checks
      ∧ tl.second.fold.rounds.length = J.later.w2.rowVars ∧ gens2.length = J.later.w2.checks
      ∧ tl.third.fold.rounds.length = J.later.w3.rowVars ∧ gens3.length = J.later.w3.checks
      ∧ cenOps kJ J (b, some (x, some z), (jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr)
        = Link.stpsOps (Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
            gens b2 b3 b4 tl pt2 pt3 gens2 gens3)
      ∧ CBHdr.parseR (fun c => WfC (nsCen J.later) (c + off (some kJ)))
          (cenOps kJ J (b, some (x, some z), (jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr))
        = Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
            gens b2 b3 b4 tl pt2 pt3 gens2 gens3 := by
  obtain ⟨b2, hb2, hch, hrec⟩ := jVerT_rec Gr au tags C nL J _ _ _ _ _ _ t' hacc
  obtain ⟨tgt, ts, r1, r2, r3, gens, hcb, hrl, hr1, hr2, hr3, g6, hg, hlen, hrecF⟩ :=
    fjT_rec Gr au tags C _ _ _ _ _ b2 hb2
  obtain ⟨b3, b4, pt2, pt3, gens2, gens3, hb3, hb4, hbs, l2, g2, l3, g3, hrecC⟩ :=
    chainT_recL Gr au tags nL J.later _ b2 tl t' hch
  have hgl : gens.length = sJ.checks := by
    rw [hlen, ← g6]
    exact chIdxT_len Gr _ _ _ r3 hr3
  have hops : cenOps kJ J (b, some (x, some z), (jVerT au tags C nL J x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr)
      = Link.stpsOps (Zc kJ key J x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
          gens b2 b3 b4 tl pt2 pt3 gens2 gens3) := by
    rw [cenOps_some kJ J b x z _ key hk, hrec, hrecF, hrecC]
    simp only [Zc, Link.stpsOps_append, Link.stpsOps_opsStps]
  refine ⟨b2, tgt, ts, r1, r2, r3, gens, b3, b4, pt2, pt3, gens2, gens3, hb2, hcb, hr1, hr2, hr3, hg, hb3, hb4, hbs,
    hrl, hgl, l2, g2, l3, g3, hops, ?_⟩
  rw [hops]
  exact parse_Zc kJ key J _ _ _ _ _ _ _ _ b2 b3 b4 tl pt2 pt3 gens2 gens3 off hoff hrl hgl l2 l3 hG hs

end Rec

/-! ## 5. At S -/

section AtS

/-- The joint geometry's check counts are positive. -/
theorem geoS : 0 < sJ.checks ∧ 0 < shield3bOutJointGeo.later.w2.checks ∧ 0 < shield3bOutJointGeo.later.w3.checks
    ∧ 0 < shield3bOutJointGeo.later.w4.checks := by decide

/-- The census runs sum below `2^64`. -/
theorem sumS : (nsCen shield3bOutJointGeo.later).sum < 2 ^ 64 := by decide +kernel

end AtS

/-! ## Non-vacuity -/

section NonVac

/-- Two squeeze runs, `2` then `1`, between absorbs. -/
def fxZ : List Link.Stp := [.ab [] [], .sq 2, .ab [] [], .sq 1]

theorem fx_parse : CBHdr.parseR (WfC [2, 1]) (Link.stpsOps fxZ) = fxZ :=
  CBHdr.parseR_eq _ _ _ rfl (stpOK_WfC fxZ [2, 1] rfl (by decide) (by norm_num))

theorem fx_fail : ¬ Link.StpOK (WfC [1, 1]) 0 fxZ := fun h => absurd h.1 (by decide)

/-- The component's non-vacuity: a two-run step list parses under `WfC [2, 1]` (`fx_parse`); failure control: under
`WfC [1, 1]` it is not whole-stepped (`fx_fail`). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List ℕ
  premises ns := ns = [2, 1]
  honestAccepts ns := CBHdr.parseR (WfC ns) (Link.stpsOps fxZ) = fxZ ∧ ¬ Link.StpOK (WfC [1, 1]) 0 fxZ

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨[2, 1], rfl, fx_parse, fx_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc
