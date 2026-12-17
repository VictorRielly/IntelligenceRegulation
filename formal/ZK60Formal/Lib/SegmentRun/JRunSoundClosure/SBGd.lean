/-
Profile J v2 (D109), lane J7b, ruling (a) on FINDING J7b-hd1, the census window's step list, part 4: **the head guard
on accepting runs**: on the recording census replay's output of an accepting joint verification, the census heads
meet `GdBS sHdC (a2C - 1) nHC`, so `SBHdC.hdCen` IS the unguarded lifted heads `BatSZ.hdBHS` there.

* **`pfxC`** (the census step list's first `sHdC` steps: the child's eight header absorbs, the joint first rung's
  steps, the second rung's first three absorbs) and **`restC`**; **`zc_split`** (`SBZc.Zc = pfxC ++ restC`);
* **`pfxC_len`** (`sHdC` steps), **`pfxC_ops_len`** (`a2C - 1` operations), **`pfxC_fit`** (at S's joint geometry
  every operation of `pfxC` fits `L`, `2^20 ≤ L`);
* **`gdC`**: the guard on an accepting run, from `SBZc.cenOps_Zc` (the parse IS `Zc`), `BindEvJ.bindHd_take` at
  `pfxC` (the first `sHdC` heads give `a2C - 1` entries) and `RDHr.liftF_pfx_items` (all heads give at most the
  operations of a prefix of `Zc`, at most `nHC`; no fit premise on BASE's variable-length absorbs);
* **`hdCen_acc`**: on such an output `hdCen .. sHdC (a2C - 1) nHC = hdBHS ..`.

Premises: `2^20 ≤ L`, `L < 2^64`, the census offset `off (some kJ) = 0`, and the run's acceptance (the output's form).
No premise carries a conclusion. No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBZc`'s (a two-run step list parses under `WfC [2, 1]`; failure
control: under `WfC [1, 1]` it is not whole-stepped).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBZo
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBSz
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDHr
import ZK60Formal.Lib.SegmentRun.JTowerSound.BindEvJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FitJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBGd

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (s2C t3StpsC batStpsC foldAbC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb (RbOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps hdCen hdCen_pos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (Zc nsCen WfC stpOK_Zc cenOps_Zc geoS sumS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZo (fjOps_len fjN a2C sHdC nHC cenOps_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSZ (GdBS hdBHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps jointChildOps_length R_J)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps lPre rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

/-! ## 1. The head part of the census step list -/

section Pfx

variable (kJ key : Dig) (J : JointGeo) (root : Dig) (trial : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig)
  (tgt pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (b2 b3 b4 : Batch) (tl : LaterTail) (pt2 pt3 : Fp2)
  (gens2 gens3 : List (ℕ × Fp2 × Fp2))

/-- **The census step list's first `sHdC` steps.** -/
def pfxC : List Link.Stp :=
  Link.opsStps (jointChildOps kJ key J root trial) ++ (fjStpsC ms rs w2 tgt pt gens
    ++ [.ab (ascii "b6b-later-fold-source") (⟨J.later.w2, J.later.w3⟩ : Trans).src.bytes,
      .ab (ascii "b6b-later-fold-destination") (⟨J.later.w2, J.later.w3⟩ : Trans).nxt.bytes,
      .ab (ascii "b6b-later-fold-data-and-u-root") w2.toList])

/-- The rest of the census step list. -/
def restC : List Link.Stp :=
  .ab (ascii "b6b-later-fold-batched-target") (fpB [b2.target])
    :: ((rdStps (rsL tl.second (idxCnt J.later.w2.checks J.later.w2.checks))
      ++ (lt3Stps pt2 gens2 ++ rdStps (rsLB (1 + 2 * J.later.w2.checks))))
      ++ (lStps ⟨J.later.w3, J.later.w4⟩ tl.second.nextRoot b3 tl.third (idxCnt J.later.w3.checks J.later.w3.checks)
          pt3 gens3 (1 + 2 * J.later.w3.checks)
        ++ bStps J.later.w4 tl.third.nextRoot b4 tl.base (idxCnt J.later.w4.checks J.later.w4.checks)))

/-- **The split**: `Zc = pfxC ++ restC`. -/
theorem zc_split :
    Zc kJ key J root trial ms rs w2 tgt pt gens b2 b3 b4 tl pt2 pt3 gens2 gens3
      = pfxC kJ key J root trial ms rs w2 tgt pt gens ++ restC J b2 b3 b4 tl pt2 pt3 gens2 gens3 := by
  unfold Zc pfxC restC lStps lPre
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem t3g_len : ∀ gens : List (ℕ × Fp2 × Fp2),
    (gens.flatMap (fun g =>
      [Link.Stp.ab (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
        Link.Stp.ab (ascii "joint-classifier-authenticated-source-and-u") (fpB [g.2.1, g.2.2])])).length
      = 2 * gens.length
  | [] => rfl
  | g :: gs => by
    rw [List.flatMap_cons, List.length_append, t3g_len gs, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- **`pfxC` has `sHdC` steps** at the shape's lengths. -/
theorem pfxC_len (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks) :
    (pfxC kJ key J root trial ms rs w2 tgt pt gens).length = sHdC := by
  unfold pfxC fjStpsC s2C t3StpsC batStpsC foldAbC
  simp only [List.length_append, List.length_cons, List.length_nil, Link.opsStps, List.length_map,
    jointChildOps_length, foldStps_length, t3g_len, h1, h2]
  unfold sHdC
  omega

/-- **`pfxC` has `a2C - 1` operations** at the shape's lengths. -/
theorem pfxC_ops_len (h1 : rs.length = sJ.rowVars) (h2 : gens.length = sJ.checks) :
    (Link.stpsOps (pfxC kJ key J root trial ms rs w2 tgt pt gens)).length = a2C - 1 := by
  unfold pfxC
  rw [Link.stpsOps_append, Link.stpsOps_opsStps, Link.stpsOps_append, List.length_append, List.length_append,
    fjOps_len, jointChildOps_length, h1, h2]
  have e : (Link.stpsOps [Link.Stp.ab (ascii "b6b-later-fold-source") (⟨J.later.w2, J.later.w3⟩ : Trans).src.bytes,
      .ab (ascii "b6b-later-fold-destination") (⟨J.later.w2, J.later.w3⟩ : Trans).nxt.bytes,
      .ab (ascii "b6b-later-fold-data-and-u-root") w2.toList]).length = 3 := by
    simp [Link.stpsOps, Link.Stp.ops]
  rw [e]
  unfold a2C fjN
  omega

/-- A step's absorb is short. -/
def AbS : Link.Stp → Prop
  | .ab l x => l.length ≤ 64 ∧ x.length ≤ 64
  | .sq _ => True

theorem fj_abS : ∀ s ∈ fjStpsC ms rs w2 tgt pt gens, AbS s := by
  intro s hs
  unfold fjStpsC at hs
  rcases List.mem_append.mp hs with hs | hs
  · unfold s2C at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨by decide +kernel, by rw [fpB_length]; simp⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨by decide +kernel, by rw [fpB_length]; simp⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · trivial
    rcases List.mem_append.mp hs with hs | hs
    · unfold foldStps foldAbC at hs
      obtain ⟨f, hf, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hf
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨show (ascii "b6b-source-fold-round").length ≤ 64 by decide +kernel, by
          show (fpB [m.1, m.2]).length ≤ 64
          rw [fpB_length]; simp⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · trivial
      exact absurd hs List.not_mem_nil
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨by decide +kernel, by rw [List.Vector.toList_length]; omega⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · trivial
      exact absurd hs List.not_mem_nil
  · rcases List.mem_append.mp hs with hs | hs
    · unfold t3StpsC at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨by decide +kernel, by rw [fpB_length]; simp⟩
      obtain ⟨g, -, hs⟩ := List.mem_flatMap.mp hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨by decide +kernel, by rw [le64_length]; omega⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨by decide +kernel, by rw [fpB_length]; simp⟩
      exact absurd hs List.not_mem_nil
    · unfold batStpsC at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨by decide +kernel, by decide +kernel⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · trivial
      exact absurd hs List.not_mem_nil

/-- **Every operation of `pfxC` fits `L`** at S's joint geometry. -/
theorem pfxC_fit {L : ℕ} (hL : 2 ^ 20 ≤ L) :
    ∀ op ∈ Link.stpsOps (pfxC kJ key shield3bOutJointGeo root trial ms rs w2 tgt pt gens), op.len ≤ L := by
  refine len_mem_stpsOps L (by omega) _ (fun l x hm => ?_)
  unfold pfxC at hm
  rcases List.mem_append.mp hm with hc | hm
  · obtain ⟨op, hop, he⟩ := List.mem_map.mp hc
    obtain ⟨l', x', rfl, hfit⟩ := SBSz.hfitC_S (L := L) (by omega) kJ key root trial op hop
    cases he
    exact hfit
  rcases List.mem_append.mp hm with hf | h3
  · have h := fj_abS ms rs w2 tgt pt gens _ hf
    simp only [AbS] at h
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Link.Stp.ab.injEq] at h3
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have a : (ascii "b6b-later-fold-source").length ≤ 64 := by decide +kernel
      rw [shp_bytes_length]
      omega
    · have a : (ascii "b6b-later-fold-destination").length ≤ 64 := by decide +kernel
      rw [shp_bytes_length]
      omega
    · have a : (ascii "b6b-later-fold-data-and-u-root").length ≤ 64 := by decide +kernel
      rw [List.Vector.toList_length]
      omega

end Pfx

/-! ## 2. The guard on an accepting run -/

section Guard

variable {L : ℕ} (Gr : QB L → Dig) (kJ : Dig)
  (hW : ∀ k, 0 < WfC (nsCen shield3bOutJointGeo.later) k) (hW64 : ∀ k, WfC (nsCen shield3bOutJointGeo.later) k ≤ 2 ^ 64)
  (off : Option Dig → UInt64)

theorem noRkJ (t : TItem) : ¬ rekeyShaped R_J t := by
  cases t with
  | absorb l x => exact fun h => Bool.false_ne_true h.1
  | squeeze _ => exact fun h => h

/-- **THE HEAD GUARD ON AN ACCEPTING RUN**: `GdBS sHdC (a2C - 1) nHC` at the recording census replay's output. -/
theorem gdC (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) {σ : Type} (b : σ)
    (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig) (hk : x.1.key = some key)
    (tl : LaterTail) (t' : Tr)
    (hacc : ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr).1 = some t') :
    GdBS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) hW hW64 off (some kJ) rfl
      (cenOps kJ shield3bOutJointGeo) sHdC (a2C - 1) (nHC shield3bOutJointGeo.later)
      (b, some (x, some z), (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr) := by
  obtain ⟨b2, tgt, ts, r1, r2, r3, gens, b3, b4, pt2, pt3, gens2, gens3, -, -, -, -, -, -, -, -, -, hrl, hgl, l2, g2,
    l3, g3, hops, hpar⟩ := cenOps_Zc Gr au tags C nL kJ shield3bOutJointGeo b x z key hk tl t' hacc off hoff geoS sumS
  have e : (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + off (some kJ)))
      = WfC (nsCen shield3bOutJointGeo.later) := funext fun c => by
    rw [hoff, show (0 : UInt64) = UInt64.ofNat 0 from rfl, Link.u64_add_ofNat_zero]
  have hok : Link.StpOK (fun c => WfC (nsCen shield3bOutJointGeo.later) (c + off (some kJ))) 0
      (Zc kJ key shield3bOutJointGeo x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1
        gens b2 b3 b4 tl pt2 pt3 gens2 gens3) := by
    rw [e]
    exact stpOK_Zc kJ key shield3bOutJointGeo _ _ _ _ _ _ _ _ b2 b3 b4 tl pt2 pt3 gens2 gens3 hrl hgl l2 l3 geoS sumS
  unfold GdBS hdBHS
  rw [hpar]
  refine ⟨?_, ?_⟩
  · rw [zc_split] at hok ⊢
    have hokP := stpOK_left _ 0 _ _ hok
    have hfop := pfxC_fit kJ key x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1 gens
      hL20
    have hfitP : ∀ it ∈ Link.stpHeads 0 (pfxC kJ key shield3bOutJointGeo x.2.1 z.1 x.2.2.2.fold.maskSum
        x.2.2.2.fold.rounds x.2.2.2.nextRoot tgt r2.2.1 gens), it.Ok ∧ it.len ≤ L := fun it hit =>
      opItems_fit L hL64 0 _ hfop it (Link.stpHeads_mem _ 0 _ hokP it hit)
    have h := ZK60.Lib.SegmentRun.JTowerSound.BindEvJ.bindHd_take R_J (KsC kJ) off
      (WfC (nsCen shield3bOutJointGeo.later)) hW hW64 (some kJ) rfl _
      (restC shield3bOutJointGeo b2 b3 b4 tl pt2 pt3 gens2 gens3) hokP hfitP (fun t _ => noRkJ t)
    rw [pfxC_len kJ key shield3bOutJointGeo _ _ _ _ _ _ _ _ hrl hgl,
      pfxC_ops_len kJ key shield3bOutJointGeo _ _ _ _ _ _ _ _ hrl hgl] at h
    exact h
  · obtain ⟨Z1, Z2, hZ, hit⟩ := RDHr.liftF_pfx_items R_J (KsC kJ) L off (WfC (nsCen shield3bOutJointGeo.later)) hW
      hW64 (some kJ) rfl 0 _ hok _ (List.prefix_refl _)
    have hl := congrArg List.length hit
    rw [List.length_map, List.length_map, opItems_length] at hl
    rw [hl]
    have hn := cenOps_len kJ key shield3bOutJointGeo x.2.1 z.1 x.2.2.2.fold.maskSum x.2.2.2.fold.rounds
      x.2.2.2.nextRoot tgt r2.2.1 gens b2 b3 b4 tl pt2 pt3 gens2 gens3 hrl hgl l2 g2 l3 g3
    rw [hZ, Link.stpsOps_append, List.length_append] at hn
    omega

/-- **On an accepting run the census heads are the unguarded lifted heads.** -/
theorem hdCen_acc (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (hoff : off (some kJ) = 0)
    (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) {σ : Type} (b : σ)
    (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig) (hk : x.1.key = some key)
    (tl : LaterTail) (t' : Tr)
    (hacc : ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr).1 = some t') :
    hdCen L kJ shield3bOutJointGeo (WfC (nsCen shield3bOutJointGeo.later)) hW hW64 off sHdC (a2C - 1)
        (nHC shield3bOutJointGeo.later)
        (b, some (x, some z), (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr)
      = hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) off (some kJ) rfl (cenOps kJ shield3bOutJointGeo)
        (b, some (x, some z), (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run Gr) :=
  hdCen_pos L kJ shield3bOutJointGeo _ hW hW64 off _ _ _ _
    (gdC Gr kJ hW hW64 off hL20 hL64 hoff au tags C nL b x z key hk tl t' hacc)

end Guard

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBZc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBZc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBGd
