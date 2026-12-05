/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L15 (record item (b)): **BASE's
chain-level reading: on the executable's accepting run, BASE's positions window (BP) is ALIVE at the end.**

`verifyBase` absorbs three header items (geometry, data root, independent mask root), then round 0's message (the
targets `[T, Mt]`) and draws `λ` (one squeeze), absorbs the masked message (read by the tail as a header item, not a
round), then round 1's message (the masked pads) and draws the positions (`idxCnt` squeezes). The steps are written out
(`bPre`, `rsB0`, `bMsg`, `rsB1`, `bStps`); BASE's two windows are `headSub cB 1` (BL, at the targets absorb) and
`tailSubE W cB 1 aP .. extB` (BP, at the pads absorb), where `extB` prefixes the tail's message with the bytes of the
header's last absorb (the masked message), so the two rounds BP hands to BASE's state are exactly the executable's
reading `LaterBaseX.bRd`.

**What is proved.**
* `bPre`, `rsB0`, `bMsg`, `rsB1`, `bStps`, `extB`; `baseT0_ops` (`baseT0` is the run of `bPre`, then the targets
  absorb), `extB_snoc` (on a header ending in an absorb, `extB` prefixes its bytes);
* **`bp_alive_exec`**: on a header `pre ++ (keyed trace of bStps) ++ Z` (`pre` whole steps, the steps' widths those of
  the chain's rule `hok`), with BASE's window at the targets absorb (`pre.length + 3`) and BP's at the pads absorb
  (`pre.length + 6`), an accepting `verifyBase` makes BP ALIVE on the whole header (`LaterBase.splitE_alive` +
  `LaterBaseX.lbase_exec`). Premises: the rounds' keyed labels and messages (`hM0`, `hl0`, `hmP0`, `hlP`), and
  `lbase_exec`'s own at the statement BASE reads at its window: `hH` (BASE's rung is `baseRungOf` at the incoming
  weights: definitional at J's instance, `LaterSixJ.ljClaimB`), `hT` (the target link) and `hD`, `hM` (the
  column links: extraction facts, the inclusion's events). None carries the conclusion.

Witness (`nonVacuity`): `extB` on a header whose last entry is the absorb of `[7]` prefixes `[7]` to the message `[9]`
(`[7, 9]`); failure fixture: on a header ending in a squeeze it does NOT (`[9]`), so the header-read message is a real
read of the masked-message absorb. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBaseX

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Circuit (GF gP)

/-! ## 1. BASE's steps -/

/-- BASE's three header absorbs before the targets: geometry, data root, independent mask root. -/
def bPre (s : Shp) (root : Dig) (p : BaseP) : List Link.Stp :=
  [.ab (ascii "b6b-base-geometry") s.bytes, .ab (ascii "b6b-base-data-root") root.toList,
    .ab (ascii "b6b-base-independent-mask-root") p.maskRoot.toList]

/-- **Round 0**: the targets `[T, Mt]` with `λ`'s one squeeze. -/
def rsB0 (b : Batch) (p : BaseP) : List (List UInt8 × List UInt8 × ℕ) :=
  [(ascii "b6b-base-targets", fpB [b.target, p.maskTarget], 1)]

/-- The masked message absorb (read by BP as a header item). -/
def bMsg (p : BaseP) : List Link.Stp := [.ab (ascii "b6b-base-masked-message") (fpB p.msg)]

/-- **Round 1**: the masked pads with the `m2` position squeezes. -/
def rsB1 (p : BaseP) (m2 : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  [(ascii "b6b-base-masked-pads", fpB p.pads, m2)]

/-- **BASE's steps on its transcript.** -/
def bStps (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2 : ℕ) : List Link.Stp :=
  bPre s root p ++ (rdStps (rsB0 b p) ++ (bMsg p ++ rdStps (rsB1 p m2)))

/-- **BASE's header-read message**: the bytes of the header's last absorb, then the round's message. -/
def extB {D : Type} (hdr : List (TItem × D)) (r : List UInt8) : List UInt8 :=
  match hdr.getLast? with
  | some (.absorb _ bs, _) => bs ++ r
  | _ => r

theorem extB_snoc {D : Type} (hdr : List (TItem × D)) (l bs : List UInt8) (d : D) (r : List UInt8) :
    extB (hdr ++ [(.absorb l bs, d)]) r = bs ++ r := by
  unfold extB
  rw [List.getLast?_concat]

theorem stpsSq_bPre (s : Shp) (root : Dig) (p : BaseP) : Link.stpsSq (bPre s root p) = 0 := rfl

variable (H : HIn → Dig)

/-- **`baseT0` is the run of `bPre`, then the targets absorb.** -/
theorem baseT0_ops (s : Shp) (root : Dig) (b : Batch) (p : BaseP) :
    baseT0 H s root b p = (runOps H b.tr (Link.stpsOps (bPre s root p))).absorb H (ascii "b6b-base-targets")
      (fpB [b.target, p.maskTarget]) := by
  unfold baseT0 bPre
  simp only [Link.stpsOps, List.flatMap_cons, List.flatMap_nil, Link.Stp.ops, List.cons_append, List.nil_append,
    List.append_nil, runOps]
  rfl

/-- **BASE's header up to its window**: the whole-step prefix, then the keyed trace of `bPre`. -/
def bHd (pre : List (TItem × Dig)) (kk : Option Dig) (off : Option Dig → UInt64) (s : Shp) (root : Dig) (b : Batch)
    (p : BaseP) : List (TItem × Dig) :=
  pre ++ (opTrace H b.tr (Link.stpsOps (bPre s root p))).map (keyE kk off)

/-! ## 2. BP alive at the end of BASE's run -/

section Alive

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tags : Role → MTag)

/-- **BP is alive on the header holding BASE's accepting run.** The header is a whole-step prefix `pre`, the keyed
trace of BASE's steps from the incoming transcript `b.tr`, then anything `Z`; BASE's window is at the targets absorb
(`pre.length + 3`), BP's at the pads absorb (`pre.length + 6`). On an accepting `verifyBase`, BP (`tailSubE` of BASE's
`lbaseCSub` with J's decoders, header-read message `extB`) is alive on the header. Premises: the steps' widths are the
chain rule's (`hok`), the rounds' keyed labels (`hM0`, `hl0`, `hmP0`, `hlP`), and `lbase_exec`'s at the statement
`xOfB (bHd ..)`: `hH`, `hT`, `hD`, `hM`. -/
theorem bp_alive_exec (hU : U ^ 2 = algebraMap GF K 7) {Sx : Type} (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (t : Tr) (hacc : verifyBase H tags s root b p = some t) (n Q e : ℕ) (hn : 0 < n) (hw : s.width = n)
    (hq : s.pads = Q) (hc : 0 < s.checks) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (HB : Sx → BaseRung K (Fin (2 ^ s.codeLog)) (Fin (n + Q))) (dat : Sx → LBaseData K (Fin (2 ^ s.codeLog)))
    (A eA : ℕ) (hasMsgB : ℕ → Bool) (labB : ℕ → List UInt8) (xOfB : List (TItem × Dig) → Sx)
    (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (W : UInt64 → ℕ) (kk : Option Dig) (off : Option Dig → UInt64) (pre Z : List (TItem × Dig))
    (hpre : tRem W pre = some 0)
    (hok : Link.StpOK (fun c => W (c + off kk)) b.tr.counter (bStps s root b p (idxCnt s.checks s.checks)))
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (hH : HB (xOfB (bHd H pre kk off s root b p)) = baseRungOf n Q s.codeLog e hn (wK U b.weights n))
    (hT : (dat (xOfB (bHd H pre kk off s root b p))).T = b.target.toK U)
    (hD : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat (xOfB (bHd H pre kk off s root b p))).d₀ ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat (xOfB (bHd H pre kk off s root b p))).m ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.m.toK U) :
    rdAlive W (tailSubE W (lbaseCSub gP (Equiv.ofBijective _ hbij) s.codeLog s.checks (idxCnt s.checks s.checks) hnQ
        (gMtB U) (gRB U n Q) HB dat A eA (pre.length + 3) hasMsgB labB xOfB id relB) 1 (pre.length + 6) hmP labP extB)
      (pre ++ ((opTrace H b.tr (Link.stpsOps (bStps s root b p (idxCnt s.checks s.checks)))).map (keyE kk off) ++ Z)) := by
  have hst := lbase_exec H U hbij tags hU s root b p t hacc n Q e hn hw hq hc hnQ HB dat _ hH hT hD hM
  set m2 := idxCnt s.checks s.checks with hm2
  set cB := lbaseCSub gP (Equiv.ofBijective _ hbij) s.codeLog s.checks m2 hnQ (gMtB U) (gRB U n Q) HB dat A eA
    (pre.length + 3) hasMsgB labB xOfB id relB with hcB
  set t0 := runOps H b.tr (Link.stpsOps (bPre s root p)) with ht0
  have hA : t0.absorb H (ascii "b6b-base-targets") (fpB [b.target, p.maskTarget]) = baseT0 H s root b p :=
    (baseT0_ops H s root b p).symm
  set t1 := ((baseT0 H s root b p).squeeze H).2 with ht1
  set tM := t1.absorb H (ascii "b6b-base-masked-message") (fpB p.msg) with htM
  set K0 := (opTrace H b.tr (Link.stpsOps (bPre s root p))).map (keyE kk off) with hK0
  set KE := (opTrace H t0 (Link.stpsOps (rdStps (rsB0 b p)))).map (keyE kk off) with hKE
  set KI := (opTrace H t1 (Link.stpsOps (bMsg p))).map (keyE kk off) with hKI
  set KB := (opTrace H tM (Link.stpsOps (rdStps (rsB1 p m2)))).map (keyE kk off) with hKB
  have hE1 : runOps H t0 (Link.stpsOps (rdStps (rsB0 b p))) = t1 := by
    rw [ht1, ← hA]
    rfl
  have htr : (opTrace H b.tr (Link.stpsOps (bStps s root b p m2))).map (keyE kk off) = K0 ++ (KE ++ (KI ++ KB)) := by
    unfold bStps
    rw [Link.stpsOps_append, Block.opTrace_append, Link.stpsOps_append, Block.opTrace_append, Link.stpsOps_append,
      Block.opTrace_append, ← ht0, hE1]
    simp only [List.map_append]
    rfl
  have hK0l : K0.length = 3 := by
    rw [hK0, List.length_map, Block.opTrace_length]
    rfl
  have hKEl : KE.length = 2 := by
    rw [hKE, List.length_map, Block.opTrace_length]
    rfl
  obtain ⟨dI, hKI'⟩ : ∃ dI, KI = [(TItem.absorb (keyBytes kk ++ ascii "b6b-base-masked-message") (fpB p.msg), dI)] :=
    ⟨_, rfl⟩
  -- the widths
  have hc0 : t0.counter = b.tr.counter := by
    rw [ht0, runOps_counter, Link.opsCtr_stpsOps, stpsSq_bPre, Link.u64_add_ofNat_zero]
  have hok' : Link.StpOK (fun c => W (c + off kk)) b.tr.counter
      ((bPre s root p ++ (rdStps (rsB0 b p) ++ bMsg p)) ++ rdStps (rsB1 p m2)) := by
    have e : (bPre s root p ++ (rdStps (rsB0 b p) ++ bMsg p)) ++ rdStps (rsB1 p m2) = bStps s root b p m2 := by
      simp only [bStps, List.append_assoc]
    rw [e]
    exact hok
  have hokI := stpOK_left _ _ _ _ hok'
  have hokE : Link.StpOK (fun c => W (c + off kk)) t0.counter (rdStps (rsB0 b p)) := by
    have h := stpOK_right _ _ _ _ hokI
    rw [stpsSq_bPre, Link.u64_add_ofNat_zero] at h
    rw [hc0]
    exact stpOK_left _ _ _ _ h
  have hrunM : runOps H b.tr (Link.stpsOps (bPre s root p ++ (rdStps (rsB0 b p) ++ bMsg p))) = tM := by
    rw [htM, ht1, ← hA]
    rfl
  have hokB : Link.StpOK (fun c => W (c + off kk)) tM.counter (rdStps (rsB1 p m2)) := by
    rw [← hrunM, runOps_counter, Link.opsCtr_stpsOps]
    exact stpOK_right _ _ _ _ hok'
  have ht : tRem W (pre ++ K0) = some 0 :=
    tRem_keyed H W kk off pre b.tr (bPre s root p) hpre (stpOK_left _ _ _ _ hokI)
  have ht3 : tRem W (pre ++ K0 ++ KE ++ KI) = some 0 := by
    have h := tRem_keyed H W kk off pre b.tr _ hpre hokI
    have e : (opTrace H b.tr (Link.stpsOps (bPre s root p ++ (rdStps (rsB0 b p) ++ bMsg p)))).map (keyE kk off)
        = K0 ++ (KE ++ KI) := by
      rw [Link.stpsOps_append, Block.opTrace_append, Link.stpsOps_append, Block.opTrace_append, ← ht0, hE1]
      simp only [List.map_append]
      rfl
    rw [e] at h
    simpa only [List.append_assoc] using h
  -- the two readings
  have hcE : cRd (headSub cB 1).R W KE = some (rdOut (rsB0 b p) KE, none, []) := by
    have hrd := cRd_rdStps H (headSub cB 1).R W kk off (rsB0 b p) t0 [] (by show 0 + 1 ≤ 1; omega)
      (by
        intro i hi
        have hi0 : i = 0 := by simpa [rsB0] using hi
        subst hi0
        exact ⟨hM0, hl0, rfl⟩)
      hokE
    unfold cRd
    rw [hrd, List.nil_append]
  have hcB1 : cRd (tailR cB.R 1 hmP labP) W (KB ++ Z) = some (rdOut (rsB1 p m2) KB, none, []) := by
    unfold cRd
    rw [List.foldl_append]
    have hrd := cRd_rdStps H (tailR cB.R 1 hmP labP) W kk off (rsB1 p m2) tM [] (by show 0 + 1 ≤ 2 - 1; omega)
      (by
        intro i hi
        have hi0 : i = 0 := by simpa [rsB1] using hi
        subst hi0
        exact ⟨hmP0, hlP, rfl⟩)
      hokB
    rw [hrd, List.nil_append]
    exact foldl_cRdStep_frozen (tailR cB.R 1 hmP labP) W (by
      rw [rdOut_length]
      show 2 - 1 ≤ (rsB1 p m2).length
      simp [rsB1]) Z
  have hR0 : rdOut (rsB0 b p) KE = [(fpB [b.target, p.maskTarget], [((baseT0 H s root b p).squeeze H).1])] := by
    rw [hKE]
    unfold rsB0
    rw [rdOut_trace_cons, hA]
    rfl
  have hR1 : rdOut (rsB1 p m2) KB = [(fpB p.pads, Link.sqDs H (baseT1 H t1 p) m2)] := by
    rw [hKB]
    unfold rsB1
    rw [rdOut_trace_cons]
    rfl
  have hread : rdOut (rsB0 b p) KE ++ (rdOut (rsB1 p m2) KB).map
      (fun r => (extB (pre ++ K0 ++ KE ++ KI) r.1, r.2)) = bRd H s root b p m2 := by
    rw [hR0, hR1, hKI']
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [extB_snoc]
    rfl
  -- assembly
  have hchain : pre ++ ((opTrace H b.tr (Link.stpsOps (bStps s root b p m2))).map (keyE kk off) ++ Z)
      = pre ++ K0 ++ KE ++ KI ++ (KB ++ Z) := by
    rw [htr]
    simp only [List.append_assoc]
  have haP : pre.length + 6 = (pre ++ K0 ++ KE ++ KI).length := by
    rw [List.length_append, List.length_append, List.length_append, hK0l, hKEl, hKI']
    rfl
  rw [hchain, haP]
  refine splitE_alive W cB 1 hmP labP extB (pre ++ K0) KE KI (KB ++ Z)
    (by rw [List.length_append, hK0l]; rfl) ht ht3 hcE (by rw [rdOut_length]; rfl) hcB1 ?_
  show lbaseSt _ HB dat (xOfB (pre ++ K0)) ((rdOut (rsB0 b p) KE ++ (rdOut (rsB1 p m2) KB).map
    (fun r => (extB (pre ++ K0 ++ KE ++ KI) r.1, r.2))).map (fun q => (id q.1, q.2.map halves)))
  rw [hread]
  exact hst

end Alive

end ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd

open ZK60.Exec

/-- The component's non-vacuity (gate convention): `extB` on a header whose last entry is the absorb of `[7]`
prefixes `[7]` to the message `[9]`; failure fixture: on a header ending in a squeeze it does not (the message stays
`[9]`), so BP's header-read message is a real read of the masked-message absorb. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := extB ([(TItem.absorb [] [7], (0 : ℕ))] : List (TItem × ℕ)) [9] = [7, 9]
  honestAccepts _ := extB ([(TItem.squeeze 0, (0 : ℕ))] : List (TItem × ℕ)) [9] = [9]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := ⟨(), rfl, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd
