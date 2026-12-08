/-
D108, the S bundle's window system (the J7 instance lane), FINDING J7-rep1 option (a) (the coordinator's ruling):
**the recording pass extended by the block chains' fresh starts and tower records** (`vOCSE2`), and the bundle's
WHOLE `hrep` at it.

`SWPassE.vOCSE` replays the run chain; the replay listing `repJ` also lists, for every block `k < 26`, the tower chain
`(cT, hT k)`, the anchor chain `(cA, hA k)` and the plan chain `(cP, hP k)`, and `chainOC` always asks its root's start
(also for an empty listing). The pass starts those transcripts only when block `k`'s terminal part runs. The
extension:

* **`repL key nT xs`** (generic): for each `(domain, ops)` in `xs`, a fresh keyed transcript at `domain` and the first
  `nT` of `ops` on it; `repL_bounded`, **`repL_mem`** (each element's replay log lies in `repL`'s);
* **`towRecs dT dA dP out`**: block `k`'s tower record `out.2.getD k []` at the tower domain `dT` for `k < 26`, then the
  anchor and plan starts (`dA`, `dP`, no operation);
* **`vOCSE2`**: `vOCSE`, then `repL (some kO) nT (towRecs ..)`, returning `vOCSE`'s output UNCHANGED;
* THE PREFIX LEMMAS: **`vOCSE2_run`** (the output is `vOCSE`'s: every gated `vOCS` / `vOCSE` output fact carries
  over), **`vOCSE2_log`** (the log is `vOCSE`'s followed by the extension's), **`vOCSE2_logPfx`**, **`adv2_run`**,
  **`vOCSE2_bounded`** (`vOCSE`'s bound plus `(26 + 2)·(1 + nT)`);
* the listings: **`hRSE2`** (the run root's, `= RDHr.hRSE`: `hRSE2_eq`), **`hTSE2`** (block `k`'s tower chain: the
  tower record's run heads under `some kO`, cut at `ℓ` items), the anchor and plan listings empty;
* **`hrep_SE2`**: THE BUNDLE'S `hrep` at `vOCSE2` and `repJ cR cT cA cP (hRSE2 G) (hTSE2 G) [] []`: every listed
  chain's every query is in the adversary's log followed by `vOCSE2`'s (via `RDHr.rootQ_replay`);
* **`hlr_SE2`** (`hℓr`), **`hpfxT_SE2`** (a tower window's heads below the record's run heads within `ℓ` items are
  below `hTSE2 G k`), **`hpfx_SE2`** (`RDHr.hpfx_SE` moved to `vOCSE2`).

Named premises (none carrying a conclusion): the four roots' starts (`hcR`, `hcT`, `hcA`, `hcP`: the forest's root
map), `ℓ ≤ nE`, `ℓ ≤ nT` (public constants). No probability bound; `bV` grows by a public count; the constant does
not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the tower records of an output carry `26 + 2` replays
(`towRecs_length`); failure control: `26 + 2` replays are not `26` (the anchor and plan starts are counted).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RDHr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI trI_pfx trI_items pfx_trI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN jcNewOC_bounded jcOpsN_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS vOCSE vOCSE_bounded)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RDHr (hRSE hrepR_SE hpfx_SE runHd_pfx_items items_len_eq rootQ_replay)

/-! ## 1. A list of fresh-start replays -/

section Rep

variable {L : ℕ} (key : Option Dig) (nT : ℕ)

/-- **Fresh-start replays**: for each `(domain, ops)`, a fresh keyed transcript at `domain` and the first `nT` of
`ops` on it. -/
def repL : List (List UInt8 × List Op) → OC (QB L) Dig Unit
  | [] => .ret ()
  | x :: xs => ((jcNewOC x.1 key).bind fun t => jcOpsN nT t x.2).bind fun _ => repL xs

theorem repL_bounded : ∀ xs : List (List UInt8 × List Op), (repL (L := L) key nT xs).Bounded (xs.length * (1 + nT))
  | [] => trivial
  | x :: xs => by
    have h := OC.Bounded.bind (OC.Bounded.bind (jcNewOC_bounded (L := L) x.1 key) fun t => jcOpsN_bounded nT t x.2)
      fun _ => repL_bounded xs
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact h

/-- **Each element's replay log lies in the list's.** -/
theorem repL_mem (G : QB L → Dig) : ∀ (xs : List (List UInt8 × List Op)) (x : List UInt8 × List Op), x ∈ xs →
    ∀ z, z ∈ ((((jcNewOC (L := L) x.1 key).bind fun t => jcOpsN nT t x.2).runLog G).2).map Prod.fst →
      z ∈ ((repL (L := L) key nT xs).runLog G).2.map Prod.fst
  | [], _, hx, _, _ => absurd hx List.not_mem_nil
  | y :: ys, x, hx, z, hz => by
    show z ∈ (((((jcNewOC (L := L) y.1 key).bind fun t => jcOpsN nT t y.2).bind fun _ => repL key nT ys).runLog
      G).2).map Prod.fst
    rw [OC.runLog_bind, List.map_append, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hz
    · exact Or.inr (repL_mem G ys x hx z hz)

end Rep

/-! ## 2. The extended pass -/

section AtSE

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)

/-- **The block chains' replays**: block `k`'s tower record at `dT` for `k < 26`, then the anchor and plan starts. -/
def towRecs (dT dA dP : List UInt8) (out : OutS) : List (List UInt8 × List Op) :=
  (List.range blocks).map (fun k => (dT, out.2.getD k [])) ++ [(dA, []), (dP, [])]

theorem towRecs_length (dT dA dP : List UInt8) (out : OutS) : (towRecs dT dA dP out).length = blocks + 2 := by
  unfold towRecs
  rw [List.length_append, List.length_map, List.length_range]
  rfl

theorem towRecs_memT (dT dA dP : List UInt8) (out : OutS) {k : ℕ} (hk : k < blocks) :
    (dT, out.2.getD k []) ∈ towRecs dT dA dP out :=
  List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem towRecs_memA (dT dA dP : List UInt8) (out : OutS) : (dA, ([] : List Op)) ∈ towRecs dT dA dP out :=
  List.mem_append_right _ List.mem_cons_self

theorem towRecs_memP (dT dA dP : List UInt8) (out : OutS) : (dP, ([] : List Op)) ∈ towRecs dT dA dP out :=
  List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (Lq : ℕ)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ) (kO : Dig) (nT : ℕ) (dT dA dP : List UInt8)

/-- **THE EXTENDED PASS `vOCSE2`**: `vOCSE`, then the block chains' replays under `some kO`; the output is
`vOCSE`'s. -/
noncomputable def vOCSE2 (b : ClsStmt Hdr × JFrames) : OC (QB Lq) Dig OutS :=
  (vOCSE cfg Lq sJ decOut d0 o0 nE b).bind fun out =>
    (repL (some kO) nT (towRecs dT dA dP out)).bind fun _ => .ret out

/-- **PREFIX LEMMA (output)**: `vOCSE2`'s output is `vOCSE`'s. -/
theorem vOCSE2_run (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).run G = (vOCSE cfg Lq sJ decOut d0 o0 nE b).run G := by
  unfold vOCSE2
  rw [OC.run_bind, OC.run_bind]
  rfl

/-- **PREFIX LEMMA (log)**: `vOCSE2`'s log is `vOCSE`'s followed by the block chains' replays. -/
theorem vOCSE2_log (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).runLog G).2
      = ((vOCSE cfg Lq sJ decOut d0 o0 nE b).runLog G).2
        ++ ((repL (some kO) nT (towRecs dT dA dP ((vOCSE cfg Lq sJ decOut d0 o0 nE b).run G))).runLog G).2 := by
  unfold vOCSE2
  rw [OC.runLog_bind, OC.runLog_bind]
  simp [OC.runLog]

theorem vOCSE2_logPfx (b : ClsStmt Hdr × JFrames) (G : QB Lq → Dig) :
    ((vOCSE cfg Lq sJ decOut d0 o0 nE b).runLog G).2
      <+: ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).runLog G).2 := by
  rw [vOCSE2_log]
  exact List.prefix_append _ _

/-- At the adversary's statement: the composed runs agree. -/
theorem adv2_run (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames)) (G : QB Lq → Dig) :
    (Adv.bind (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)).run G
      = (Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G := by
  rw [OC.run_bind, OC.run_bind, vOCSE2_run]

/-- **`vOCSE2` is bounded** by `vOCSE`'s bound and `(26 + 2)·(1 + nT)`. -/
theorem vOCSE2_bounded (bV : ℕ) (hB : ∀ b, (vOCS Lq cfg sJ decOut d0 o0 b).Bounded bV) (b : ClsStmt Hdr × JFrames) :
    (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP b).Bounded
      ((bV + ((1 + nE) + 0)) + ((blocks + 2) * (1 + nT) + 0)) :=
  OC.Bounded.bind (vOCSE_bounded cfg Lq sJ decOut d0 o0 nE bV hB b) fun out =>
    OC.Bounded.bind (by
      have h := repL_bounded (L := Lq) (some kO) nT (towRecs dT dA dP out)
      rw [towRecs_length] at h
      exact h) fun _ => trivial

variable (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (ℓ : ℕ) (hk : Ks cfg.key) (hkO : Ks (some kO))

/-- **The run root's listing at `vOCSE2`.** -/
noncomputable def hRSE2 (G : QB Lq → Dig) : List (ItF Rm Ks Lq) :=
  trI (stepsF Rm Ks Lq off Wf hWf hW64) ℓ
    (runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
      (ropsS ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G)))

theorem hRSE2_eq (G : QB Lq → Dig) :
    hRSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hk G
      = hRSE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G := by
  unfold hRSE2 hRSE
  rw [vOCSE2_run]

/-- **Block `k`'s tower chain listing**: the tower record's run heads under `some kO`, cut at `ℓ` items. -/
noncomputable def hTSE2 (G : QB Lq → Dig) (k : ℕ) : List (ItF Rm Ks Lq) :=
  trI (stepsF Rm Ks Lq off Wf hWf hW64) ℓ
    (runHd Rm Ks Lq (some kO) hkO (fun c => Wf (c + off (some kO)))
      (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []))

/-- A replay of an element of the block chains' list lies in the adversary's log followed by `vOCSE2`'s. -/
theorem mem_log2 (G : QB Lq → Dig) (x : List UInt8 × List Op)
    (hx : x ∈ towRecs dT dA dP ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)) (z : QB Lq)
    (hz : z ∈ ((((jcNewOC (L := Lq) x.1 (some kO)).bind fun t => jcOpsN nT t x.2).runLog G).2).map Prod.fst) :
    z ∈ ((Adv.runLog G).2
      ++ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).runLog G).2).map Prod.fst := by
  rw [vOCSE2_log, List.map_append, List.map_append, List.mem_append, List.mem_append]
  exact Or.inr (Or.inr (repL_mem (some kO) nT G _ x hx z hz))

/-- **THE BUNDLE'S `hrep` AT `vOCSE2`**: every query of every chain of `repJ cR cT cA cP (hRSE2 G) (hTSE2 G) [] []`
is in the adversary's log followed by `vOCSE2`'s. -/
theorem hrep_SE2 {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st}
    {hst : ∀ c, decodeLink (st c).2.1 = none} (cR cT cA cP : ι)
    (hL : (startMsg cfg.domain).length ≤ Lq) (hcR : st cR = (cfg.key, ⟨startMsg cfg.domain, hL⟩))
    (hLT : (startMsg dT).length ≤ Lq) (hcT : st cT = (some kO, ⟨startMsg dT, hLT⟩))
    (hLA : (startMsg dA).length ≤ Lq) (hcA : st cA = (some kO, ⟨startMsg dA, hLA⟩))
    (hLP : (startMsg dP).length ≤ Lq) (hcP : st cP = (some kO, ⟨startMsg dP, hLP⟩))
    (hℓ : ℓ ≤ nE) (hℓT : ℓ ≤ nT) (G : QB Lq → Dig) :
    ∀ q ∈ repJ cR cT cA cP (hRSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hk G)
      (hTSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hkO G) (fun _ => [])
      (fun _ => []) blocks,
    ∀ z ∈ OC.queries G (((forestJ Rm Ks Lq st hinj hst).toEnc q.1).chainOC
      (q.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items)),
    z ∈ ((Adv.runLog G).2
      ++ ((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).runLog G).2).map Prod.fst := by
  intro q hq z hz
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [hRSE2_eq] at hz
    have h := hrepR_SE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk cR hL hcR hℓ G z hz
    rw [vOCSE2_log, List.map_append, List.map_append, List.mem_append, List.mem_append]
    rw [List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨k, hk', hkq⟩ := List.mem_flatMap.mp hq
    have hkb : k < blocks := List.mem_range.mp hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkq
    set out := (vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G with hout
    rcases hkq with rfl | rfl | rfl
    · -- the tower chain of block `k`
      have hpfx := trI_pfx (stepsF Rm Ks Lq off Wf hWf hW64) ℓ
        (runHd Rm Ks Lq (some kO) hkO (fun c => Wf (c + off (some kO)))
          (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []))
      obtain ⟨pre, hpre, he⟩ := runHd_pfx_items Rm Ks Lq off Wf hWf hW64 (some kO) hkO _ _ hpfx
      have hlen := items_len_eq Rm Ks Lq off Wf hWf hW64 he
      have hn : pre.length ≤ nT := by
        rw [← hlen]
        exact (trI_items _ _ _).trans hℓT
      rw [vOCSE2_run] at hpre
      have h := rootQ_replay (st := st) (hinj := hinj) (hst := hst) (stepsF Rm Ks Lq off Wf hWf hW64) G cT dT
        (some kO) hLT hcT nT (out.2.getD k []) pre _ hpre hn he z hz
      exact mem_log2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv G (dT, out.2.getD k [])
        (towRecs_memT dT dA dP out hkb) z h
    · -- the anchor chain's start
      have h := rootQ_replay (st := st) (hinj := hinj) (hst := hst) (stepsF Rm Ks Lq off Wf hWf hW64) G cA dA
        (some kO) hLA hcA nT [] [] [] List.nil_prefix (Nat.zero_le _) rfl z hz
      exact mem_log2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv G (dA, []) (towRecs_memA dT dA dP out) z h
    · -- the plan chain's start
      have h := rootQ_replay (st := st) (hinj := hinj) (hst := hst) (stepsF Rm Ks Lq off Wf hWf hW64) G cP dP
        (some kO) hLP hcP nT [] [] [] List.nil_prefix (Nat.zero_le _) rfl z hz
      exact mem_log2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv G (dP, []) (towRecs_memP dT dA dP out) z h

/-- **`hℓr` at `vOCSE2`'s listing.** -/
theorem hlr_SE2 {ι : Type} (cR cT cA cP : ι) (G : QB Lq → Dig) :
    ∀ q ∈ repJ cR cT cA cP (hRSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hk G)
      (hTSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hkO G) (fun _ => [])
      (fun _ => []) blocks,
    (q.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ :=
  ChsJ.repJ_hℓ (stepsF Rm Ks Lq off Wf hWf hW64) cR cT cA cP _ _ _ _ blocks ℓ (trI_items _ _ _)
    (fun _ => trI_items _ _ _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

/-- **A tower window's heads** below block `k`'s tower record's run heads within `ℓ` items are below `hTSE2 G k`. -/
theorem hpfxT_SE2 (G : QB Lq → Dig) (k : ℕ) (hd : List (ItF Rm Ks Lq))
    (h : hd <+: runHd Rm Ks Lq (some kO) hkO (fun c => Wf (c + off (some kO)))
      (((vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP (Adv.run G)).run G).2.getD k []))
    (hi : (hd.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ) :
    hd <+: hTSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hkO G k :=
  pfx_trI _ _ h hi

/-- **THE BUNDLE'S `hpfx` AT `vOCSE2`** (`RDHr.hpfx_SE` moved through `adv2_run`, `hRSE2_eq`), the tower listing any
`hT`. -/
theorem hpfx_SE2 {ι Q D : Type} (gS : JStW4 → RunFS.Wins Unit ι (ItF Rm Ks Lq) Q D OutS)
    (g : Fin blocks → JBW8 → RunFS.Wins Unit ι (ItF Rm Ks Lq) Q D OutS) (hi : ℕ → ℕ) (cR cT cA cP : ι)
    (hT hA hP : (QB Lq → Dig) → ℕ → List (ItF Rm Ks Lq))
    (hroot : ∀ w, (wdB gS g hi).root w = CBForest.rtJ cR cT w)
    (hS : ∀ G s, (gS s).heads () ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G)
      <+: runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
        (ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)))
    (hSi : ∀ G s, (((gS s).heads () ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G)).flatMap
      (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (hB : ∀ G (k : Fin blocks) j, CBForest.onT j = false →
      (g k j).heads () ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G)
        <+: runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
          (ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)))
    (hBi : ∀ G (k : Fin blocks) j, CBForest.onT j = false →
      (((g k j).heads () ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G)).flatMap
        (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ)
    (hBT : ∀ G (k : Fin blocks) j, CBForest.onT j = true →
      (g k j).heads () ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G) <+: hT G k.1) :
    ∀ G q, q ∈ chsW (wdB gS g hi) ((Adv.bind (vOCSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hRSE2 cfg Lq sJ decOut d0 o0 nE kO nT dT dA dP Adv Rm Ks off Wf hWf hW64 ℓ hk G)
        (hT G) (hA G) (hP G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items <+:
          r.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items := by
  intro G q hq
  rw [adv2_run] at hq
  rw [hRSE2_eq]
  exact hpfx_SE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk gS g hi cR cT cA cP hT hA hP hroot hS hSi hB
    hBi hBT G q hq

end AtSE

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS)

/-- Honest: an output's block chains' list carries `26 + 2` replays (every block's tower and the anchor and plan
starts). Failure control: `26 + 2 ≠ 26` (the anchor and plan starts are counted). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := OutS
  premises _ := blocks + 2 ≠ blocks
  honestAccepts out := (towRecs [] [] [] out).length = blocks + 2

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨((([], none), [], []), []), (show blocks + 2 ≠ blocks by decide), towRecs_length [] [] [] _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDSe2
