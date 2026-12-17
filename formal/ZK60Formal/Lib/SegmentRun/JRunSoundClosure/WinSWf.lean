/-
D108, the S bundle's shared window system (one owner, the J7 instance lane), piece 1: **THE STEP RULE `Wf` AND THE
OFFSETS `off`**, fixed for every window of `BundleSG.J7DataTQS`, with `hWf`, `hW64` and the tower premises of the
first-rung window.

**The definitions** (posted for every lane that reads `Wf` / `off`):

* `twS kr m2 wB lat := replicate (kr + 1) 1 ++ [m2, wB] ++ lat`: the tower key's runs, the first rung's (`ε` and the
  `kr` fold rounds one squeeze each, `m2` positions, `wB` BAT draws) then the later rungs' runs `lat`
  (`LaterWidths.nsLat` for W2, W3, BASE);
* `tlWS gO kr m2 wB lat := replicate gO 1 ++ twS kr m2 wB lat`: the run rule's tail, `gO` unit runs (OUT-C's single
  squeezes) then the tower segment;
* **`WfS cIn gO kr m2 wB lat := CBHdrJ.wRunJ cIn (tlWS gO kr m2 wB lat)`**, i.e. `wRunJ cIn (replicate gO 1 ++ tl0)`
  with `tl0 := twS …`: ONE rule for the run transcript (offset `0`: header, IN-C, the 26 block segments, OUT-C) and
  the tower key;
* `oTS cIn gO := CBRun.offT 23 156 (gsJ cIn) gO`, and **`offS kO cIn gO := JTower.offJ kO (oTS cIn gO)`**: `K_open`
  at `oTS = cIn + 28366 + gO` (`oTS_eq`), every other key at `0`.

**What is proved.** `oTS_eq`; `offS_open`, `offS_key` (the run key reads offset `0` when it is not `some kO`);
**`hWf_S`**, **`hW64_S`** (the bundle's `hWf`, `hW64`); **`WfS_tow`** (at `K_open` the rule reads `twS` from the
tower counter `0`); for the first-rung window's `TowHd` (`BatFstJ.towHd_rungHdG`): **`hok_S`** (the tower chain's
steps `towStps` are whole steps of `WfS` at `K_open`), **`hfit_S`** (every item fits at `Rm := fun _ => false`),
**`hm_S`** (at most `16 + 2·kr + wB` heads, the head count `mH`), `towV_gens_le` (an accepting `TowV` has at most
`|cols|` pairs).

**FINDING (Lean-checked here, `h1ok_false`)**: the bind window's premise `h1ok`
(`StpOK (fun c => Wf (c + off P.key)) 0 (vSJ pr o.jo ++ Y)`, in `BatFldG.FstBatG` and `FirstCtAsm.BindHd`) is FALSE
at this `Wf` for every block whose header holds at least `cIn + 824` squeezes, i.e. every block `k ≥ 1`
(`hdrSq = cIn + 1091·k`): `vSJ` steps the cumulative header one squeeze at a time, while the run rule reads block
`0`'s row-coefficient run (`48`) at counter `cIn + 823`. Any single rule that keeps block `0`'s `M` run whole has the
same conflict (the M windows need it). Recorded for the coordinator; nothing here assumes it.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `cIn = gO = 0`, `kr = 0`, `m2 = 2`, `wB = 3`, `lat = []`, the rule
read at `K_open`'s offset and tower counter `1` is `m2 = 2` (`fx_tow`); failure control `fx_run`: the same counter
WITHOUT the offset (the run key) reads `1`, so the offset is load-bearing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatTwJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBHdrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterWidths
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (NIt NItB rekeyShaped Role)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWidths (stpOK_runs)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun (wRun wRun_pos wRun_le wRun_tower wRun_blk offT pfxJ cMJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (gsJ wRunJ gsJ_length pfxJ_J cMJ_J)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwA (towStps towPre abOnly_towPre)

/-! ## 1. The rule and the offsets -/

section Rule

/-- **The tower key's runs**: the first rung's (`kr + 1` unit runs, `m2`, `wB`), then the later rungs' `lat`. -/
def twS (kr m2 wB : ℕ) (lat : List ℕ) : List ℕ := List.replicate (kr + 1) 1 ++ [m2, wB] ++ lat

/-- **The run rule's tail**: `gO` unit runs (OUT-C's single squeezes), then the tower segment. -/
def tlWS (gO kr m2 wB : ℕ) (lat : List ℕ) : List ℕ := List.replicate gO 1 ++ twS kr m2 wB lat

/-- **THE BUNDLE'S STEP RULE `Wf`**: `wRunJ cIn (replicate gO 1 ++ tl0)`, `tl0 := twS kr m2 wB lat`. -/
def WfS (cIn gO kr m2 wB : ℕ) (lat : List ℕ) : UInt64 → ℕ := wRunJ cIn (tlWS gO kr m2 wB lat)

/-- `K_open`'s offset: past the 26 block segments and `gO` unit runs. -/
def oTS (cIn gO : ℕ) : ℕ := offT 23 156 (gsJ cIn) gO

/-- **THE BUNDLE'S OFFSETS `off`**: `K_open` at `oTS cIn gO`, every other key at `0`. -/
def offS (kO : Dig) (cIn gO : ℕ) : Option Dig → UInt64 := offJ kO (oTS cIn gO)

variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig)

/-- **Where `K_open` starts**: `cIn + 28366 + gO` (26 segments of `1091` past the first gap's `cIn`). -/
theorem oTS_eq : oTS cIn gO = cIn + 28366 + gO := by
  have h := pfxJ_J cIn 26 le_rfl
  unfold pfxJ at h
  rw [List.take_of_length_le (by rw [gsJ_length])] at h
  unfold oTS offT
  rw [h]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte]

theorem offS_open : offS kO cIn gO (some kO) = UInt64.ofNat (cIn + 28366 + gO) := by
  rw [offS, offJ_open, oTS_eq]

theorem offS_key (key : Option Dig) (h : key ≠ some kO) : offS kO cIn gO key = 0 :=
  offJ_key kO _ key h

theorem tlWS_pos (hm2 : 0 < m2) (hwB : 0 < wB) (hlat : ∀ n ∈ lat, 0 < n) : ∀ n ∈ tlWS gO kr m2 wB lat, 0 < n := by
  intro n hn
  simp only [tlWS, twS, List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with ⟨-, rfl⟩ | (⟨-, rfl⟩ | rfl | rfl) | h
  · exact Nat.one_pos
  · exact Nat.one_pos
  · exact hm2
  · exact hwB
  · exact hlat n h

theorem tlWS_le (hm2 : m2 ≤ 2 ^ 64) (hwB : wB ≤ 2 ^ 64) (hlat : ∀ n ∈ lat, n ≤ 2 ^ 64) :
    ∀ n ∈ tlWS gO kr m2 wB lat, n ≤ 2 ^ 64 := by
  intro n hn
  simp only [tlWS, twS, List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with ⟨-, rfl⟩ | (⟨-, rfl⟩ | rfl | rfl) | h
  · norm_num
  · norm_num
  · exact hm2
  · exact hwB
  · exact hlat n h

/-- **`hWf`**. -/
theorem hWf_S (hm2 : 0 < m2) (hwB : 0 < wB) (hlat : ∀ n ∈ lat, 0 < n) : ∀ k, 0 < WfS cIn gO kr m2 wB lat k :=
  wRun_pos 23 156 (gsJ cIn) _ (by norm_num) (tlWS_pos gO kr m2 wB lat hm2 hwB hlat)

/-- **`hW64`**. -/
theorem hW64_S (hm2 : m2 ≤ 2 ^ 64) (hwB : wB ≤ 2 ^ 64) (hlat : ∀ n ∈ lat, n ≤ 2 ^ 64) :
    ∀ k, WfS cIn gO kr m2 wB lat k ≤ 2 ^ 64 :=
  wRun_le 23 156 (gsJ cIn) _ (by norm_num) (by norm_num) (tlWS_le gO kr m2 wB lat hm2 hwB hlat)

/-- **At `K_open` the rule reads the tower runs** from the tower counter `0`. -/
theorem WfS_tow (c : ℕ) (h64 : cIn + 28366 + gO + c < 2 ^ 64) :
    WfS cIn gO kr m2 wB lat (UInt64.ofNat c + offS kO cIn gO (some kO)) = Link.wRuns 0 (twS kr m2 wB lat) c := by
  rw [offS_open, Link.u64_ofNat_add, show c + (cIn + 28366 + gO) = oTS cIn gO + c by rw [oTS_eq]; omega]
  unfold WfS wRunJ tlWS oTS
  exact wRun_tower 23 156 (gsJ cIn) (by norm_num) gO _ c (by rw [← oTS, oTS_eq]; exact h64)

end Rule

/-! ## 2. The first-rung window's tower premises -/

section Tower

variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig)

/-- **`hok`: the tower chain's steps are whole steps of `WfS` at `K_open`**, at every target, scalar target and pair
list, when the rung has `kr` fold rounds and `P`'s position and BAT counts are the rule's. -/
theorem hok_S (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hkO : P.kOpen = kO) (hPm : P.m2 = m2) (hPw : P.wB = wB) (hkr : o.rung.fold.rounds.length = kr)
    (hm2 : 0 < m2) (hwB : 0 < wB) (h64 : cIn + 28366 + gO + (kr + 1 + m2) < 2 ^ 64) :
    Link.StpOK (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO (some P.kOpen))) 0
      (towStps P o cx tgt pt gens) := by
  unfold towStps
  refine stpOK_ab _ 0 _ _ (abOnly_towPre P o cx) ?_
  rw [← rung_s2_s3 P o tgt pt gens, hPm, hPw, hkO]
  have h := stpOK_runs (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO (some kO))) 0 0 kr m2 wB lat _
    (foldAb o) _ _ (abOnly_s2pre o tgt) (abOnly_w2 o) (abOnly_t3 pt gens)
    (by simp only [foldAb, List.length_map, hkr]) hm2 hwB (fun i hi => by
      simp only [Nat.zero_add]
      rw [WfS_tow cIn gO kr m2 wB lat kO i (by omega), twS, List.append_assoc])
  exact h

/-- At `Rm := fun _ => false` a fitting standard item fits whatever the rekey predicate was. -/
theorem fitsF_of (R : List UInt8 → Bool) (L : ℕ) (k : Option Dig) (it : TItem) (h : NIt.Fits R L (.std k it)) :
    NIt.Fits (fun _ => false) L (.std k it) :=
  ⟨h.1, h.2.1, by cases it <;> simp [rekeyShaped]⟩

theorem fits_app (P : TItem → Prop) (c : UInt64) (a b : List Op) (ha : ∀ it ∈ opItems c a, P it)
    (hb : ∀ it ∈ opItems (opsCtr c a) b, P it) : ∀ it ∈ opItems c (a ++ b), P it := by
  intro it hit
  rw [opItems_append] at hit
  rcases List.mem_append.mp hit with h | h
  · exact ha it h
  · exact hb it h

/-- **`hfit`: every item of the tower chain's steps fits** at `Rm := fun _ => false`. -/
theorem hfit_S (L : ℕ) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (k : Option Dig) (P : JSegP) (o : JHd) (cx : Dig)
    (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    ∀ it ∈ opItems 0 (Link.stpsOps (towStps P o cx tgt pt gens)), NIt.Fits (fun _ => false) L (.std k it) := by
  have hpre : opsCtr 0 (Link.stpsOps (towPre P o cx)) = 0 := by
    rw [Link.opsCtr_stpsOps, stpsSq_ab _ (abOnly_towPre P o cx), Link.u64_add_ofNat_zero]
  unfold towStps
  rw [Link.stpsOps_append]
  refine fits_app _ 0 _ _ ?_ ?_
  · -- `towPre`: the parent absorb, then the geometry and start absorbs
    unfold towPre
    rw [Link.stpsOps_cons]
    refine fits_app _ 0 _ _ ?_ ?_
    · refine fits_stps (fun _ => false) L (by omega) hL64 k 0 [.ab (ascii "b6b-native-rung-parent") cx.toList]
        (fun l x h => ?_)
      simp only [List.mem_singleton, Link.Stp.ab.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, rfl⟩
      rw [List.Vector.toList_length, show (ascii "b6b-native-rung-parent").length = 22 by decide +kernel]
      omega
    · intro it hit
      rw [show opsCtr 0 (Link.Stp.ab (ascii "b6b-native-rung-parent") cx.toList).ops = 0 from rfl] at hit
      exact fitsF_of _ L k it (hgeo_J L hL20 hL64 k P.G o it hit)
  · rw [hpre, Link.stpsOps_append]
    refine fits_app _ 0 _ _ (fun it hit => fitsF_of _ L k it (h2fit_J L hL20 hL64 k P o tgt it hit)) ?_
    intro it hit
    exact fitsF_of _ L k it (h3fit_J L hL20 hL64 k P.wB _ pt gens it hit)

/-- **`hm`: the tower chain's steps have at most `16 + 2·kr + wB` heads** (`kr` fold rounds, at most `|cols|` pairs,
`wB = 1 + 2·|cols|`). -/
theorem hm_S (R : List UInt8 → Bool) (L : ℕ) (P : JSegP) (o : JHd) (cx : Dig) (tgt pt : Fp2)
    (gens : List (ℕ × Fp2 × Fp2)) (hkr : o.rung.fold.rounds.length = kr) (hg : gens.length ≤ o.rung.cols.length)
    (hPw : P.wB = wB) (hwB : P.wB = 1 + 2 * o.rung.cols.length) :
    (nHeads R L (some kO) 0 (towStps P o cx tgt pt gens)).length ≤ 16 + 2 * kr + wB := by
  refine (nHeads_length_le R L (some kO) 0 _).trans ?_
  have h9 : (towPre P o cx).length = 9 := by
    rw [← len_ops_ab _ (abOnly_towPre P o cx)]
    exact BatTwA.len_towPre P o cx
  unfold towStps
  simp only [List.length_append, h9, s2, List.length_cons, foldStps_length, foldAb, List.length_map, hkr,
    List.length_nil, t3Stps_length, batStps]
  omega

variable (H : HIn → Dig) (domain : List UInt8) {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP}
  (pr : ZK60.J.Blk.JMProf Jp) (tags : Role → MTag)

/-- An accepting `TowV` has at most one pair per old column (`hm_S`'s `hg`). -/
theorem towV_gens_le (P : JSegP) (o : JHd) (pk : Dig) (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (h : BatTwJ.TowV H domain pr tags P o pk tgt pt gens) : gens.length ≤ o.rung.cols.length := by
  obtain ⟨-, -, -, -, -, point, -, -, pos, -, -, -, -, -, -, hold⟩ := h
  rw [oldCols_length H tags P.G o.aRoot o.hRoot point pos o.rung.cols gens hold]
  exact min_le_right _ _

end Tower

/-! ## 3. FINDING: the bind window's `h1ok` fails at the shared rule for every block past the first -/

section Finding

/-- **Unit steps read width `1`** at every squeeze of the operations. -/
theorem stpOK_units (W : UInt64 → ℕ) : ∀ (c : UInt64) (ops : List Op), Link.StpOK W c (Link.opsStps ops) →
    ∀ n < Link.sqN ops, W (c + UInt64.ofNat n) = 1
  | _, [], _, n, hn => absurd hn (by simp [Link.sqN])
  | c, .absorb l x :: ops, h, n, hn => stpOK_units W c ops h n hn
  | c, .squeeze :: ops, h, n, hn => by
    obtain ⟨h1, -, h2⟩ := h
    rcases n with _ | n
    · rw [Link.u64_add_ofNat_zero]
      exact h1
    · have ih := stpOK_units W _ ops h2 n (by simp only [Link.sqN] at hn; omega)
      rw [UInt64.add_assoc, Link.u64_ofNat_add, Nat.add_comm 1 n] at ih
      exact ih

variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ)

/-- **The shared rule reads block `0`'s row-coefficient run** at counter `cIn + 823`: `48`. -/
theorem WfS_M0 (h64 : cIn + 935 < 2 ^ 64) : WfS cIn gO kr m2 wB lat (UInt64.ofNat (cIn + 823)) = 48 := by
  unfold WfS wRunJ
  rw [wRun_blk 23 156 (gsJ cIn) _ (by norm_num) 0 (by rw [gsJ_length]; norm_num) (cIn + 823) (by
      simp [pfxJ]) (by rw [cMJ_J cIn 0 (by norm_num)]; omega) (by omega), cMJ_J cIn 0 (by norm_num)]
  simp [Link.wRuns]

/-- **FINDING (`h1ok`)**: at the shared rule, for a block output whose header holds at least `cIn + 824` squeezes
(every block `k ≥ 1` at J, `hdrSq = cIn + 1091·k`), the run through `M` stepped one squeeze at a time (`vSJ`) is NOT
a whole-step parse, whatever follows it. -/
theorem h1ok_false {SrcC FP : Type} {J : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf J)
    (o : ZK60.J.Blk.JOut) (Y : List Link.Stp) (hsq : cIn + 824 ≤ Link.sqN o.1.1) (h64 : cIn + 935 < 2 ^ 64) :
    ¬ Link.StpOK (fun c => WfS cIn gO kr m2 wB lat (c + 0)) 0 (ZK60.J.Blk.vSJ pr o ++ Y) := by
  intro h
  unfold ZK60.J.Blk.vSJ at h
  rw [List.append_assoc] at h
  have hu := stpOK_units _ 0 _ (stpOK_left _ 0 _ _ h) (cIn + 823) (by
    unfold ZK60.J.Blk.jAllOps
    rw [Link.sqN_append, Link.sqN_append]
    omega)
  rw [UInt64.zero_add, UInt64.add_zero, WfS_M0 cIn gO kr m2 wB lat h64] at hu
  exact absurd hu (by norm_num)

end Finding

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: at `K_open`'s offset the rule reads the tower runs: tower counter `1` is the positions' run `m2 = 2`. -/
theorem fx_tow : WfS 0 0 0 2 3 [] (UInt64.ofNat 1 + offS zeroDig 0 0 (some zeroDig)) = 2 := by
  rw [WfS_tow 0 0 0 2 3 [] zeroDig 1 (by norm_num)]
  decide

/-- **Failure control**: the same counter on the run key (offset `0`) reads `1`. -/
theorem fx_run : WfS 0 0 0 2 3 [] (UInt64.ofNat 1 + offS zeroDig 0 0 none) = 1 := by
  rw [offS_key 0 0 zeroDig none (by simp), UInt64.add_zero]
  unfold WfS wRunJ
  rw [wRun_blk 23 156 (gsJ 0) _ (by norm_num) 0 (by rw [gsJ_length]; norm_num) 1 (by simp [pfxJ])
    (by rw [cMJ_J 0 0 (by norm_num)]; omega) (by norm_num), cMJ_J 0 0 (by norm_num)]
  simp [Link.wRuns]

/-- The component's non-vacuity (gate convention): `fx_tow`; failure control `fx_run`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := WfS 0 0 0 2 3 [] (UInt64.ofNat 1 + offS zeroDig 0 0 none) = 1
  honestAccepts _ := WfS 0 0 0 2 3 [] (UInt64.ofNat 1 + offS zeroDig 0 0 (some zeroDig)) = 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fx_run, fx_tow⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf
