/-
Profile J v2 (D109), lane J7b, the block facts provider (`SBKlP.BlkFactsSG`), part 5: **the block record's whole
steps** (`SBXk.LaterChainFactsG`'s `hpre`, `hok2`, `hok3`, `hokB` at the block), the twin of the census's
`SBZc.sqLs_Zc` / `stpOK_Zc` and `SBCc.cutC` at S's tower rule.

* `sqLs_abOnly`, **`sqLs_towStps`**: the tower steps' squeeze runs are `1`, one `1` per fold round, `m2`, `wB`;
* **`stpOK_blk`**: the block step list `towStps .. ++ (lStps W2 ++ (lStps W3 ++ bStps))` at `laterV2`'s shapes is
  whole under S's rule `WfS cIn gO 7 69 551 (rsLat laterV2)` at `K_open`'s offset from counter `0`, when the first rung
  has `7` fold rounds, `m2 = 69`, `wB = 551` and the later rungs have their shapes' round counts (its squeeze runs are
  exactly the rule's tower segment `twS`, `WinSWf.WfS_tow`);
* **`stpOK_cut4`** (generic): a whole-stepped list `Z ++ (A ++ (B ++ C))` from counter `0` is whole-stepped piecewise
  at the counters of the transcripts the pieces run on from a counter-`0` start;
* **`tRem_pre`** (generic): the keyed trace of a whole-stepped list from a counter-`0` start has no squeeze left.

Premises: public shape facts (round counts, the pinned `m2`, `wB`) and the rule's 64-bit room. None carries a
conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-step list parses under its own runs; failure control:
under runs `[1, 1]` it is not whole).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBPnB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWDry3
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBStB

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.B6b.TowerExec (Batch LaterTail)
open ZK60.Lib.SegmentRun.JTower (JHd JSegP idxCnt AbOnly s2 foldAb t3Stps batStps stpOK_left stpOK_right abOnly_t3
  keyE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwA (sqLs sqLs_append stpOK_sqLs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre abOnly_towPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS offS twS WfS_tow)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTwB (rsLat rsRep)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps tRem_keyed)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)

/-! ## 1. Squeeze runs of the tower steps -/

theorem sqLs_abOnly : ∀ Z : List Link.Stp, AbOnly Z → sqLs Z = []
  | [], _ => rfl
  | s :: Z, h => by
    obtain ⟨l, x, rfl⟩ := h s List.mem_cons_self
    simp only [sqLs]
    exact sqLs_abOnly Z (fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- **The tower steps' squeeze runs**: `1` (`ε`), one `1` per fold round, `m2`, `wB`. -/
theorem sqLs_towStps (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    sqLs (towStps P o cx tgt pt gens) = 1 :: (List.replicate o.rung.fold.rounds.length 1 ++ [P.m2, P.wB]) := by
  have ht : sqLs (t3Stps pt gens) = [] :=
    sqLs_abOnly _ (fun s hs => abOnly_t3 pt gens s (List.mem_append_left _ hs))
  unfold towStps s2 batStps
  rw [sqLs_append, sqLs_abOnly _ (abOnly_towPre P o cx)]
  simp only [List.cons_append, sqLs, sqLs_append, SBZc.sqLs_foldStps, ht, foldAb, List.length_map,
    List.nil_append, List.append_assoc, List.cons_append]

/-! ## 2. The block step list is whole under S's rule -/

/-- **THE BLOCK STEP LIST IS WHOLE UNDER S'S RULE** from counter `0` (module header). -/
theorem stpOK_blk (cIn gO : ℕ) (kO : Dig) (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (w2 : Dig) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (hkr : o.rung.fold.rounds.length = 7) (hm2 : P.m2 = 69) (hwB : P.wB = 551)
    (h3 : tl.second.fold.rounds.length = laterV2.w2.rowVars) (h4 : tl.third.fold.rounds.length = laterV2.w3.rowVars)
    (h64 : cIn + 28366 + gO + 2866 < 2 ^ 64) :
    Link.StpOK (fun c => WfS cIn gO 7 69 551 (rsLat laterV2) (c + offS kO cIn gO (some kO))) 0
      (towStps P o cx tgt pt gens
        ++ (lStps ⟨laterV2.w2, laterV2.w3⟩ w2 b2 tl.second (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2
              (1 + 2 * laterV2.w2.checks)
          ++ (lStps ⟨laterV2.w3, laterV2.w4⟩ tl.second.nextRoot b3 tl.third
                (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)
            ++ bStps laterV2.w4 tl.third.nextRoot b4 tl.base (idxCnt laterV2.w4.checks laterV2.w4.checks)))) := by
  have hs : sqLs (towStps P o cx tgt pt gens
        ++ (lStps ⟨laterV2.w2, laterV2.w3⟩ w2 b2 tl.second (idxCnt laterV2.w2.checks laterV2.w2.checks) pt2 gens2
              (1 + 2 * laterV2.w2.checks)
          ++ (lStps ⟨laterV2.w3, laterV2.w4⟩ tl.second.nextRoot b3 tl.third
                (idxCnt laterV2.w3.checks laterV2.w3.checks) pt3 gens3 (1 + 2 * laterV2.w3.checks)
            ++ bStps laterV2.w4 tl.third.nextRoot b4 tl.base (idxCnt laterV2.w4.checks laterV2.w4.checks))))
      = twS 7 69 551 (rsLat laterV2) := by
    rw [sqLs_append, sqLs_append, sqLs_append, sqLs_towStps, SBZc.sqLs_lStps, SBZc.sqLs_lStps, SBZc.sqLs_bStps,
      hkr, hm2, hwB, h3, h4]
    unfold twS rsLat rsRep
    simp only [SBZc.idxN_idxCnt, List.cons_append, List.nil_append, List.append_assoc,
      List.replicate_succ]
  have hsum : (twS 7 69 551 (rsLat laterV2)).sum ≤ 2866 := by decide
  have hpos : ∀ n ∈ twS 7 69 551 (rsLat laterV2), 0 < n := by decide
  have h := stpOK_sqLs (fun c => WfS cIn gO 7 69 551 (rsLat laterV2) (c + offS kO cIn gO (some kO))) _ 0 0
    (twS 7 69 551 (rsLat laterV2)) (by rw [hs]) (by rw [hs]; exact hpos) (fun i hi => by
      rw [hs] at hi
      simp only [Nat.zero_add]
      exact WfS_tow cIn gO 7 69 551 (rsLat laterV2) kO i (by omega))
  exact h

/-! ## 3. Cutting a whole-stepped list at its transcripts (generic) -/

section Cut

variable (W : UInt64 → ℕ) (H : HIn → Dig)

/-- **A WHOLE-STEPPED LIST, CUT AT ITS TRANSCRIPTS** (module header). -/
theorem stpOK_cut4 (Z A B C : List Link.Stp) (t0 t1 t2 t3 : Tr) (h : Link.StpOK W 0 (Z ++ (A ++ (B ++ C))))
    (h0 : t0.counter = 0) (h1 : t1 = runOps H t0 (Link.stpsOps Z)) (h2 : t2 = runOps H t1 (Link.stpsOps A))
    (h3 : t3 = runOps H t2 (Link.stpsOps B)) :
    Link.StpOK W 0 Z ∧ Link.StpOK W t1.counter A ∧ Link.StpOK W t2.counter B ∧ Link.StpOK W t3.counter C := by
  have hZ := stpOK_left W 0 _ _ h
  have hR := stpOK_right W 0 _ _ h
  have c1 : t1.counter = 0 + UInt64.ofNat (Link.stpsSq Z) := by rw [h1, runOps_counter, Link.opsCtr_stpsOps, h0]
  rw [← c1] at hR
  have c2 : t2.counter = t1.counter + UInt64.ofNat (Link.stpsSq A) := by rw [h2, runOps_counter, Link.opsCtr_stpsOps]
  have c3 : t3.counter = t2.counter + UInt64.ofNat (Link.stpsSq B) := by rw [h3, runOps_counter, Link.opsCtr_stpsOps]
  have hA := stpOK_left W _ _ _ hR
  have hR2 := stpOK_right W _ _ _ hR
  rw [← c2] at hR2
  have hB := stpOK_left W _ _ _ hR2
  have hC := stpOK_right W _ _ _ hR2
  rw [← c3] at hC
  exact ⟨hZ, hA, hB, hC⟩

/-- **THE KEYED TRACE OF A WHOLE-STEPPED LIST FROM A COUNTER-`0` START HAS NO SQUEEZE LEFT** (`hpre`'s form). -/
theorem tRem_pre (kk : Option Dig) (off : Option Dig → UInt64) (t0 : Tr) (h0 : t0.counter = 0) (Z : List Link.Stp)
    (hok : Link.StpOK (fun c => W (c + off kk)) 0 Z) :
    tRem W ((opTrace H t0 (Link.stpsOps Z)).map (keyE kk off)) = some 0 := by
  have h := tRem_keyed H W kk off [] t0 Z rfl (by rw [h0]; exact hok)
  rw [List.nil_append] at h
  exact h

end Cut

/-! ## Non-vacuity -/

/-- `SBZc`'s (a two-step list parses under its own runs; failure control: under runs `[1, 1]` it is not whole). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBStB
