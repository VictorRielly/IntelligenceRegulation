/-
Profile J v2 (D109), mismatch M2 at S (the coordinator's 15:29:50Z ruling), part 1: **on every run, each block `JOut`
the recording pass collects is the default or a decoded frame's, and the pass's log absorbs that frame's three core
roots** (`aRoot`, `maskRoot`, `hRoot`): the block computation runs the frame's root operations `jRootOps` through the
oracle from a transcript under the run key, inside the cap (`jRootOps` has `16` operations, every cap `jBlkLen ≥ 16`).

* generic: **`JoK`** (a collected `JOut` is the default, or a decoded frame's core whose block computation, from a
  transcript under `key`, has its log in the pass's), `joK_mono`, `spStepT_jo`, **`spLoopT_jo`**, `inPre_casesK`
  (`RungLogJ.inPre_cases` with the loop's entry transcript under `key`), **`vSingOCT_jo`**;
* the block computation `TwTerm.jcBlkOCT`: `jcBlkOCT_key` (it keeps the transcript's key), `jcBlkOCT_preSub` (its
  frame operations' replay is in its log), **`jOpsOC_absMem`** (replaying an absorb that fits asks it, read by the
  code's chain), **`jcBlkOCT_rtAbs`** (the three core roots are absorbed in its log when `16 ≤ nB j`).

No premise carries a conclusion (`hk`, the key fact of the block computation, is discharged at `jcBlkOCT` by
`jcBlkOCT_key`). No probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jRootOps` has `16` operations and S's cap formula `16 + …` meets
`16 ≤ nB`; failure control: a cap of `6` cuts `jRootOps` before the mask root's absorb (`take 6` drops it).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RungLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OwnLogJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoP
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OpnICg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWRtA

open ZK60 ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.Exec.StageV
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcOpsN jcNewOC jcNewOC_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSing (inPre)
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingT
open ZK60.Lib.SegmentRun.JRunSoundClosure.VSingF (outOCF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RungLogJ (Sub sub_refl sub_trans sub_ret sub_bind_l sub_bind_r sub_bindS
  sub_wBind_l sub_wBind_r)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (wBind wLift wRet)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwHead (wBind_run1 wLift_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcBlkOCT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jOpsOC_append4 absOfC_absorbMsg4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OwnLogJ (jOpsOC_run_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoP (RtAbs)

/-! ## 1. The collected `JOut`s of the recording pass -/

section Gen

variable {L : ℕ} {Bytes InSeg Oo : Type} (G : QB L → Dig)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig)
  (blkOCT : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig ((List Op × Tr) × List Op)) (bdig0 : ℕ → Dig)
  (o0 : JOut) (segs : List Bytes) (key : Option Dig)

/-- **A collected `JOut` is the default, or a decoded frame's core** whose block computation at block `j`, from a
transcript under `key`, has its log in `B`'s. -/
def JoK {β : Type} (B : OC (QB L) Dig β) (j : ℕ) (jo : JOut) : Prop :=
  jo = o0 ∨ ∃ (fr : Core × Option (List UInt8)) (t : Tr), jo.2 = fr.1 ∧ t.key = key ∧ Sub G (blkOCT j fr t) B

theorem joK_mono {β γ : Type} {B : OC (QB L) Dig β} {B' : OC (QB L) Dig γ} (h : Sub G B B') (j : ℕ) (jo : JOut)
    (hj : JoK G blkOCT o0 key B j jo) : JoK G blkOCT o0 key B' j jo := by
  rcases hj with h0 | ⟨fr, t, h1, h2, h3⟩
  · exact Or.inl h0
  · exact Or.inr ⟨fr, t, h1, h2, sub_trans G h3 h⟩

/-- **One recording step** keeps the transcript's key and collects one `JOut` with `JoK`. -/
theorem spStepT_jo (hk : ∀ j fr t, (((blkOCT j fr t).run G).1.2).key = t.key) (n : ℕ) (y : StT)
    (hy : y.1.1.1.key = key) :
    ((spStepT decFC posC b blkOCT bdig0 o0 segs n y).run G).1.1.1.key = key
      ∧ ∃ jo, ((spStepT decFC posC b blkOCT bdig0 o0 segs n y).run G).1.2.1 = y.1.2.1 ++ [jo]
        ∧ JoK G blkOCT o0 key (spStepT decFC posC b blkOCT bdig0 o0 segs n y) n jo := by
  unfold spStepT
  rcases segs[n + 1]? with _ | raw
  · exact ⟨hy, o0, rfl, Or.inl rfl⟩
  · rw [OC.run_bind, OC.run_bind]
    rcases hd : (decFC n raw b ((posC y.1.1.1).run G)).run G with _ | d
    · exact ⟨hy, o0, rfl, Or.inl rfl⟩
    · dsimp only
      rw [OC.run_bind]
      refine ⟨(hk n d.1 y.1.1.1).trans hy, _, rfl, Or.inr ⟨d.1, y.1.1.1, rfl, hy, ?_⟩⟩
      refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
      rw [hd]
      exact sub_bind_l G _ _

/-- **The recording loop**: the transcript stays under `key`, one `JOut` per block, each with `JoK`. -/
theorem spLoopT_jo (hk : ∀ j fr t, (((blkOCT j fr t).run G).1.2).key = t.key) (x : Tr × List Op)
    (hx : x.1.key = key) : ∀ n,
    ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.1.1.key = key
      ∧ ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.2.1.length = n
      ∧ ∀ j < n, JoK G blkOCT o0 key (spLoopT decFC posC b blkOCT bdig0 o0 segs x n) j
          (((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G).1.2.1.getD j o0)
  | 0 => ⟨hx, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ih1, ih2, ih3⟩ := spLoopT_jo hk x hx n
    have e : spLoopT decFC posC b blkOCT bdig0 o0 segs x (n + 1)
        = (spLoopT decFC posC b blkOCT bdig0 o0 segs x n).bind (spStepT decFC posC b blkOCT bdig0 o0 segs n) := rfl
    have hS : Sub G (spLoopT decFC posC b blkOCT bdig0 o0 segs x n)
        (spLoopT decFC posC b blkOCT bdig0 o0 segs x (n + 1)) := by
      rw [e]; exact sub_bind_l G _ _
    have hT : Sub G (spStepT decFC posC b blkOCT bdig0 o0 segs n
        ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G))
        (spLoopT decFC posC b blkOCT bdig0 o0 segs x (n + 1)) := by
      rw [e]; exact sub_bind_r G _ _ (sub_refl G _)
    obtain ⟨h1, jo, h2, h3⟩ := spStepT_jo G decFC posC b blkOCT bdig0 o0 segs key hk n
      ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G) ih1
    have er : (spLoopT decFC posC b blkOCT bdig0 o0 segs x (n + 1)).run G
        = (spStepT decFC posC b blkOCT bdig0 o0 segs n ((spLoopT decFC posC b blkOCT bdig0 o0 segs x n).run G)).run G := by
      rw [e, OC.run_bind]
    rw [er, h2]
    refine ⟨h1, by rw [List.length_append, ih2]; rfl, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ih2]; exact hj'),
        ← List.getD_eq_getElem?_getD]
      exact joK_mono G blkOCT o0 key hS j _ (ih3 j hj')
    · subst hj'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ih2]), ih2, Nat.sub_self]
      exact joK_mono G blkOCT o0 key hT _ _ h3

/-- **`RungLogJ.inPre_cases` with the loop's entry transcript under `key`.** -/
theorem inPre_casesK {β : Type} (domain : List UInt8) (hdr : List Op) (inOps : InSeg → List Op)
    (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (d1 : β)
    (c : Tr → Tr × List Op → OC (QB L) Dig β) :
    (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c).run G = d1
      ∨ ∃ t0 x, x.1.key = key ∧ (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c).run G
          = (c t0 x).run G ∧ Sub G (c t0 x) (inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs d1 c) := by
  unfold inPre
  simp only [OC.run_bind]
  rcases h0 : segs[0]? with _ | raw0
  · exact Or.inl rfl
  · dsimp only
    simp only [OC.run_bind]
    rcases hd : (decInC raw0 (st0 _) _).run G with _ | d
    · exact Or.inl rfl
    · right
      set T0 := (jOpsOC ((jcNewOC (L := L) domain key).run G) hdr).run G with hT0
      have hk0 : T0.key = key := by
        rw [hT0, jOpsOC_run_key, jcNewOC_run]
        rfl
      refine ⟨T0, ((jcOpsN (2 + inLen) T0 (jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1)).run G,
        hdr ++ jBindOps (stmtD0 (st0 T0)) d.2.1 ++ inOps d.1), ?_, ?_, ?_⟩
      · show ((jOpsOC T0 _).run G).key = key
        rw [jOpsOC_run_key, hk0]
      · dsimp only
        rw [OC.run_bind]
      · refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [← hT0]
        refine sub_bind_r G _ _ (sub_bind_r G _ _ ?_)
        rw [hd]
        exact sub_bind_r G _ _ (sub_refl G _)

/-- **Every `JOut` the recording pass collects** (`k < nb`) is the default, or a decoded frame's core whose block
computation, from a transcript under the run key, has its log in the pass's. -/
theorem vSingOCT_jo (hk : ∀ j fr t, (((blkOCT j fr t).run G).1.2).key = t.key) (domain : List UInt8) (hdr : List Op)
    (inOps : InSeg → List Op) (inLen : ℕ) (stmtD0 : Dig → Dig) (st0 : Tr → Dig)
    (decInC : Bytes → Dig → Dig → OC (QB L) Dig (Option (InSeg × Dig × Dig))) (nb : ℕ)
    (decOutC : Bytes → Dig → Dig → OC (QB L) Dig (Option Oo)) (k : ℕ) (hkn : k < nb) :
    JoK G blkOCT o0 key (vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs)
      k (((vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs).run G).1.1.1.getD
        k o0) := by
  have eP : vSingOCT domain key hdr inOps inLen stmtD0 bdig0 st0 posC decInC decFC blkOCT o0 nb decOutC segs
      = inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs
        (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
        (fun t0 x => (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).bind
          (outOCT posC decOutC (st0 t0) segs nb)) := rfl
  rw [eP]
  rcases inPre_casesK G posC segs key domain hdr inOps inLen stmtD0 st0 decInC
      (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
      (fun t0 x => (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).bind (outOCT posC decOutC (st0 t0) segs nb))
    with h0 | ⟨t0, x, hx, h1, hs⟩
  · left
    rw [h0]
    simp [List.getD_eq_getElem?_getD, hkn]
  · obtain ⟨-, -, h3⟩ := spLoopT_jo G decFC posC (st0 t0) blkOCT bdig0 o0 segs key hk x hx nb
    have hv : ((inPre domain key hdr inOps inLen stmtD0 st0 posC decInC segs
        (((List.replicate nb o0, none), List.replicate nb [], []), List.replicate nb [])
        (fun t0 x => (spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).bind
          (outOCT posC decOutC (st0 t0) segs nb))).run G).1.1.1
        = ((spLoopT decFC posC (st0 t0) blkOCT bdig0 o0 segs x nb).run G).1.2.1 := by
      rw [h1, OC.run_bind]
      unfold outOCT outOCF
      rw [OC.run_bind, OC.run_bind]
      exact VSing.outOC_run_fst G posC decOutC (st0 t0) segs nb _
    rw [hv]
    exact joK_mono G blkOCT o0 key (sub_trans G (sub_bind_l G _ _) hs) k _ (h3 k hkn)

end Gen

/-! ## 2. The block computation absorbs its frame's core roots -/

section Blk

variable {L : ℕ} {SrcC FP : Type} (G : QB L → Dig)

/-- **The block computation keeps the transcript's key.** -/
theorem jcBlkOCT_key (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    (((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).run G).1.2).key = t.key := by
  unfold jcBlkOCT
  simp only [wBind_run1, wLift_run]
  show ((jcOpsN (nB j) _ _).run G).key = t.key
  rw [jcOpsN, jOpsOC_run_key, jcOpsN, jOpsOC_run_key, jcOpsN, jOpsOC_run_key]

/-- **The frame operations' replay is in the block computation's log.** -/
theorem jcBlkOCT_preSub (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    Sub G (jcOpsN (nB j) ((jcOpsN 2 t (jStageOps j (bdig0 j))).run G) (jcPreOps J mS j fr))
      (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) := by
  unfold jcBlkOCT
  refine sub_wBind_r G _ _ ?_
  rw [wLift_run]
  refine sub_wBind_r G _ _ ?_
  rw [wLift_run]
  exact sub_wBind_l G _ _ (sub_bind_l G _ _)

/-- **Replaying an absorb that fits asks it**, from a transcript under the chain's key, and the code's chain reads it
as absorbing its bytes. -/
theorem jOpsOC_absMem (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL64 : L < 2 ^ 64) (l x : List UInt8) (hfit : 48 + l.length + x.length ≤ L) :
    ∀ (t : Tr) (ops : List Op), t.key = key → Op.absorb l x ∈ ops →
      ∃ e ∈ ((jOpsOC t ops).runLog G).2, absOfC (chainEncB key domain hs L hL) e.1 = some x
  | _, [], _, hm => absurd hm List.not_mem_nil
  | t, .absorb l' x' :: ops, hk, hm => by
    by_cases hl : (absorbMsg t.state l' x').length ≤ L
    · simp only [jOpsOC, hl, ↓reduceDIte, OC.runLog, List.mem_cons]
      rcases List.mem_cons.mp hm with he | he
      · cases he
        refine ⟨_, Or.inl rfl, ?_⟩
        exact absOfC_absorbMsg4 key domain hs hL _ t.state l x hk rfl
          ⟨by omega, by omega⟩ hfit
      · obtain ⟨e, he1, he2⟩ := jOpsOC_absMem key domain hs hL hL64 l x hfit
          { t with state := G (t.key, ⟨absorbMsg t.state l' x', hl⟩) } ops hk he
        exact ⟨e, Or.inr he1, he2⟩
    · rcases List.mem_cons.mp hm with he | he
      · cases he
        exact absurd (by rw [ZK60.Lib.SegmentRun.JRunSoundClosure.OpnICg.absorbMsg_len]; exact hfit) hl
      · simp only [jOpsOC, hl, ↓reduceDIte]
        exact jOpsOC_absMem key domain hs hL hL64 l x hfit { t with state := zeroDig } ops hk he
  | t, .squeeze :: ops, hk, hm => by
    have he : Op.absorb l x ∈ ops := by
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact he
    by_cases hl : (squeezeMsg t.state t.counter).length ≤ L
    · simp only [jOpsOC, hl, ↓reduceDIte, OC.runLog, List.mem_cons]
      obtain ⟨e, he1, he2⟩ := jOpsOC_absMem key domain hs hL hL64 l x hfit
        { t with state := G (t.key, ⟨squeezeMsg t.state t.counter, hl⟩), counter := t.counter + 1 } ops hk he
      exact ⟨e, Or.inr he1, he2⟩
    · simp only [jOpsOC, hl, ↓reduceDIte]
      exact jOpsOC_absMem key domain hs hL hL64 l x hfit { t with state := zeroDig, counter := t.counter + 1 } ops hk he

/-- **The block computation absorbs its frame's three core roots** (cap `16 ≤ nB j`, `L ≥ 2^20`, transcript under the
chain's key). -/
theorem jcBlkOCT_rtAbs (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOCT : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig (Tr × List Op))
    (j : ℕ) (hnB : 16 ≤ nB j) (fr : Core × Option (List UInt8)) (t : Tr) (hk : t.key = key) :
    RtAbs (absOfC (chainEncB key domain hs L hL)) ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).runLog G).2
      (rootsOf fr.1) := by
  set t0 := (jcOpsN 2 t (jStageOps j (bdig0 j))).run G with ht0
  have hk0 : t0.key = key := by rw [ht0, jcOpsN, jOpsOC_run_key, hk]
  have hS := jcBlkOCT_preSub G J mS bdig0 nB srcOC termOCT j fr t
  have hsplit : jcPreOps J mS j fr = jRootOps (J j).srcA (J j).srcH fr.1
      ++ (fullOps (J j).P 0 fr.1.slots ++ ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS j) fr.1.maskOpen)) := by
    unfold jcPreOps; rw [List.append_assoc]
  have htake : (jcPreOps J mS j fr).take (nB j) = jRootOps (J j).srcA (J j).srcH fr.1
      ++ (fullOps (J j).P 0 fr.1.slots ++ ZK60.Exec.Link.stpsOps (ZK60.Exec.Link.mStps (mS j) fr.1.maskOpen)).take
        (nB j - 16) := by
    rw [hsplit, List.take_append, List.take_of_length_le (by rw [ZK60.J.Blk.jRootOps_length]; exact hnB),
      ZK60.J.Blk.jRootOps_length]
  have hR : Sub G (jOpsOC t0 (jRootOps (J j).srcA (J j).srcH fr.1))
      (jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t) := by
    refine sub_trans G ?_ hS
    show Sub G _ (jOpsOC t0 ((jcPreOps J mS j fr).take (nB j)))
    rw [htake, jOpsOC_append4]
    exact sub_bind_l G _ _
  have h32 : ∀ d : Dig, d.toList.length = 32 := fun d => List.Vector.toList_length d
  have hab : ∀ (l x : List UInt8), l.length = 1 → x.length = 32 → Op.absorb l x ∈ jRootOps (J j).srcA (J j).srcH fr.1 →
      ∃ e ∈ ((jcBlkOCT J mS bdig0 nB srcOC termOCT j fr t).runLog G).2,
        absOfC (chainEncB key domain hs L hL) e.1 = some x := by
    intro l x hl hx hm
    obtain ⟨e, he1, he2⟩ := jOpsOC_absMem G key domain hs hL hL64 l x (by rw [hl, hx]; omega) t0 _ hk0 hm
    exact ⟨e, hR e he1, he2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · cases hx
    exact hab labA _ rfl (h32 _) (by simp [jRootOps, jRootOpsA, srcOps])
  · cases hx
    exact hab labM _ rfl (h32 _) (by simp [jRootOps, jRootOpsA])
  · cases hx
    exact hab labH _ rfl (h32 _) (by simp [jRootOps, jRootOpsH, srcOps])

end Blk

/-! ## Non-vacuity -/

/-- Premises: the line length is at least `2^20`. Honest: the core roots' absorbs (`48 + |labA| + 32` bytes) fit it,
so `jOpsOC_absMem` applies. Failure control: they do not fit a `64`-byte line. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L
  honestAccepts L := 48 + labA.length + 32 ≤ L ∧ ¬ (48 + labA.length + 32 ≤ 64)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), le_refl _, by dsimp only [nonVacuitySpec]; decide⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWRtA
