/-
D108, the S bundle's window system (the J7 instance lane), ruling J7c-7 (a): **the run root's replay listing at the
extended recording pass `SWPassE.vOCSE`**: `hR_hd`, its `hrep` and the run-root part of `hpfx`.

The extended pass replays the run's operations (`SWPassE.opsE`: the pass's own, then OUT-C's) from a fresh keyed
transcript, capped at `nE`. The run root's listing is the run chain's heads at the pass's output operations
(`SWPassE.ropsS`), read through the longest well-stepped prefix (`CBChs.runHd`, no parse premise) and cut at `ℓ` items
(`ChsJ.trI`). Here:

* **`liftF_pfx_items`** (generic): every prefix of the lifted step heads of a well-stepped step list carries, through
  the forest's steps, exactly the operation items of a step prefix (the lift stops at the first head that does not fit,
  so no fit premise is needed); **`runHd_pfx_items`**: every prefix of `runHd … ops` carries the items of a prefix of
  `ops` (no parse premise: `runHd` reads the longest well-stepped prefix);
* **`rootQ_replay`** (generic): a listed chain whose items are those of a prefix `pre` of `ops` with `|pre| ≤ n` has
  every query in the log of the replay `jcNewOC domain key >>= jcOpsN n · ops`, when the chain's root starts at
  `(key, startMsg domain)` (by `InvR.trp_newP`, `InvR.trp_opsP`, `FourCut.Pfx.jOpsOC_append4`);
* **`hRSE`**: THE RUN ROOT'S LISTING at `vOCSE`: `trI ℓ (runHd … (ropsS ((vOCSE … (Adv.run G)).run G)))`;
* **`hrepR_SE`**: THE BUNDLE'S `hrep` AT `q = (cR, hRSE G)`: every query of the listed run chain is in the adversary's
  log followed by `vOCSE`'s, when `ℓ ≤ nE` and the run root starts at `(cfg.key, startMsg cfg.domain)`;
* **`hlrR_SE`** (`hℓr` at the run root: `trI_items`), **`hpfxR_SE`** (a run-root window's heads within `ℓ` items
  that are a prefix of the run chain's heads at the output's operations are a prefix of `hRSE G`), **`hpfx_SE`**: the
  bundle's `hpfx` at `chsW (wdB gS g hi)` and the replay listing `repJ cR cT cA cP (hRSE G) …`, from the run-root
  windows' heads below the run chain at `ropsS` of the output and the tower windows' below `hT k`.

Named premises (none carrying a conclusion): `hcst` (the run root's start, a property of the forest's root map),
`hℓ : ℓ ≤ nE` (two public constants), and for `hpfx_SE` the windows' head facts (each window's own analysis). No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the unit rule and `L = 64`, every prefix of the run chain's heads at
one squeeze carries at most one item (`runHd_pfx_items` at a concrete fixture); failure control: two items exceed one
operation (the length bound is load-bearing).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWPassE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ChsJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InvR
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunHd
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RDHr

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JHonest
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.B6b.TowerExec (NIt NItB)
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF liftF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunHd (itemsF_ab itemsF_sq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBChs (runHd lpParse lpParse_ok lpParse_ops)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ChsJ (trI trI_pfx trI_items pfx_trI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.InvR (AtP trp_newP trp_opsP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx (jOpsOC_append4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepJ (repJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFor2 (chsW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5 JBW8)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWPassE (ropsS opsE outE vOCSE repE vOCSE_run vOCSE_log ropsS_outE)

/-! ## 1. Prefixes of the run chain's heads carry a prefix's items -/

section Items

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ)
  (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)

/-- **Every prefix of the lifted step heads carries a step prefix's operation items** (the lift stops at the first
head that does not fit; no fit premise). -/
theorem liftF_pfx_items (k : Option Dig) (hk : Ks k) : ∀ (c : UInt64) (Z : List Link.Stp),
    Link.StpOK (fun c => W (c + off k)) c Z → ∀ hd : List (ItF R Ks L),
    hd <+: liftF R Ks L k hk (Link.stpHeads c Z) →
    ∃ Z1 Z2 : List Link.Stp, Z = Z1 ++ Z2 ∧
      (hd.flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1)
        = (opItems c (Link.stpsOps Z1)).map (NIt.std k)
  | c, [], _, hd, hp => by
    have h0 : hd = [] := List.prefix_nil.mp hp
    subst h0
    exact ⟨[], [], rfl, rfl⟩
  | c, .ab l x :: Z, hok, hd, hp => by
    rw [Link.stpHeads, liftF] at hp
    by_cases hF : (NIt.std k (.absorb l x)).Fits R L
    · rw [dite_eq_left_of_eq_true (eq_true hF)] at hp
      cases hd with
      | nil => exact ⟨[], _, rfl, rfl⟩
      | cons y hd' =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        obtain ⟨Z1, Z2, rfl, he⟩ := liftF_pfx_items k hk c Z hok hd' hp'
        refine ⟨.ab l x :: Z1, Z2, rfl, ?_⟩
        rw [List.flatMap_cons, List.map_append, itemsF_ab R Ks L off W hW hW64 k hk l x hF, he, Link.stpsOps_cons]
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false hF)] at hp
      have h0 : hd = [] := List.prefix_nil.mp hp
      subst h0
      exact ⟨[], _, rfl, rfl⟩
  | c, .sq n :: Z, hok, hd, hp => by
    obtain ⟨hn, -, hok'⟩ := hok
    have hn' : W (c + off k) = n := hn
    rw [Link.stpHeads, liftF] at hp
    by_cases hF : (NIt.std k (.squeeze c)).Fits R L
    · rw [dite_eq_left_of_eq_true (eq_true hF)] at hp
      cases hd with
      | nil => exact ⟨[], _, rfl, rfl⟩
      | cons y hd' =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        obtain ⟨Z1, Z2, rfl, he⟩ := liftF_pfx_items k hk _ Z hok' hd' hp'
        refine ⟨.sq n :: Z1, Z2, rfl, ?_⟩
        have hops : Link.stpsOps (.sq n :: Z1) = List.replicate n Op.squeeze ++ Link.stpsOps Z1 := by
          rw [Link.stpsOps_cons]
          rfl
        rw [List.flatMap_cons, List.map_append, itemsF_sq R Ks L off W hW hW64 k hk c hF, he, hops, opItems_append,
          Link.opsCtr_replicate, List.map_append, Link.opItems_replicate, List.map_map, hn']
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false hF)] at hp
      have h0 : hd = [] := List.prefix_nil.mp hp
      subst h0
      exact ⟨[], _, rfl, rfl⟩

/-- **Every prefix of the run chain's heads carries the items of a prefix of the operations** (`runHd` reads the
longest well-stepped prefix; no parse or fit premise). -/
theorem runHd_pfx_items (k : Option Dig) (hk : Ks k) (ops : List Op) (hd : List (ItF R Ks L))
    (h : hd <+: runHd R Ks L k hk (fun c => W (c + off k)) ops) :
    ∃ pre, pre <+: ops ∧ (hd.flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1)
      = (opItems 0 pre).map (NIt.std k) := by
  obtain ⟨Z1, Z2, hZ, he⟩ := liftF_pfx_items R Ks L off W hW hW64 k hk 0 _
    (lpParse_ok (fun c => W (c + off k)) ops) hd h
  refine ⟨Link.stpsOps Z1, ?_, he⟩
  have hp := lpParse_ops (fun c => W (c + off k)) ops
  rw [hZ, Link.stpsOps_append] at hp
  exact (List.prefix_append _ _).trans hp

/-- The item count of such a prefix is its operation count. -/
theorem items_len_eq {k : Option Dig} {pre : List Op} {hd : List (ItF R Ks L)}
    (he : (hd.flatMap (stepsF R Ks L off W hW hW64).items).map (fun y => y.1.1) = (opItems 0 pre).map (NIt.std k)) :
    (hd.flatMap (stepsF R Ks L off W hW hW64).items).length = pre.length := by
  have h := congrArg List.length he
  rw [List.length_map, List.length_map, opItems_length] at h
  exact h

end Items

/-! ## 2. The replay asks every query of such a chain -/

section Replay

variable {R : List UInt8 → Bool} {Ks : Option Dig → Prop} [DecidablePred Ks] {L : ℕ} {ι : Type}
  {st : ι → QB L} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}

/-- **THE REPLAY ASKS THE LISTED CHAIN**: a chain at a root starting at `(key, startMsg domain)` whose items are those
of a prefix `pre` of `ops` with `|pre| ≤ n` has every query in the log of `jcNewOC domain key >>= jcOpsN n · ops`. -/
theorem rootQ_replay (S : Steps (ItF R Ks L)) (H : QB L → Dig) (cR : ι) (domain : List UInt8) (key : Option Dig)
    (hL : (startMsg domain).length ≤ L) (hcst : st cR = (key, ⟨startMsg domain, hL⟩)) (n : ℕ) (ops pre : List Op)
    (hd : List (ItF R Ks L)) (hpre : pre <+: ops) (hn : pre.length ≤ n)
    (he : (hd.flatMap S.items).map (fun y => y.1.1) = (opItems 0 pre).map (NIt.std key)) :
    ∀ z ∈ OC.queries H (((forestJ R Ks L st hinj hst).toEnc cR).chainOC (hd.flatMap S.items)),
      z ∈ (((jcNewOC (L := L) domain key).bind fun t => jcOpsN n t ops).runLog H).2.map Prod.fst := by
  have hc : (cR, hd) ∈ [(cR, hd)] := List.mem_singleton_self _
  obtain ⟨-, h1⟩ := trp_newP (st := st) (hinj := hinj) (hst := hst) S H [(cR, hd)] cR hd hc domain key hL hcst []
  have hl : (opItems 0 ([] ++ pre)).map (NIt.std key) <+: (hd.flatMap S.items).map (fun x => x.1.1) := by
    rw [List.nil_append, ← he]
  obtain ⟨-, h2⟩ := trp_opsP (st := st) (hinj := hinj) (hst := hst) S H [(cR, hd)] cR hd key _ _ [] pre h1 hl
  have hq := h2.2.2.2.2
  have hlen : (hd.flatMap S.items).length = pre.length := by
    have h := congrArg List.length he
    rw [List.length_map, List.length_map, opItems_length] at h
    exact h
  rw [List.nil_append, ← hlen, List.take_length] at hq
  obtain ⟨r, rfl⟩ := hpre
  have htake : (pre ++ r).take n = pre ++ r.take (n - pre.length) := by
    rw [List.take_append, List.take_of_length_le hn]
  intro z hz
  have hz' := hq z hz
  rw [OC.runLog_bind]
  show z ∈ (((jcNewOC (L := L) domain key).runLog H).2
    ++ ((jOpsOC ((jcNewOC (L := L) domain key).run H) ((pre ++ r).take n)).runLog H).2).map Prod.fst
  rw [htake, jOpsOC_append4, OC.runLog_bind]
  simp only [List.nil_append, List.map_append, List.mem_append] at hz' ⊢
  rcases hz' with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end Replay

/-! ## 3. At the extended recording pass -/

section AtSE

open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.InstalledReceiptLaw (JFrames)
open ZK60.B6b.TowerExec (BlockSrc)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (OutS vOCS)

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (Lq : ℕ)
  (sJ : ClsStmt Hdr)
  (decOut : ClsStmt Hdr → List UInt8 → Dig → Dig →
    OC (QB Lq) Dig (Option (StageSeg × OutWire.DecodedOutAttachment × Dig)))
  (d0 : BlockSrc × List Fp2 × List Fp2) (o0 : JOut) (nE : ℕ)
  (Adv : OC (QB Lq) Dig (ClsStmt Hdr × JFrames))
variable (Rm : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks]
  (off : Option Dig → UInt64) (Wf : UInt64 → ℕ) (hWf : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (ℓ : ℕ) (hk : Ks cfg.key)

/-- **THE RUN ROOT'S LISTING AT `vOCSE`**: the run chain's heads at the output's operations, cut at `ℓ` items. -/
noncomputable def hRSE (G : QB Lq → Dig) : List (ItF Rm Ks Lq) :=
  trI (stepsF Rm Ks Lq off Wf hWf hW64) ℓ
    (runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
      (ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)))

/-- **`hℓr` at the run root.** -/
theorem hlrR_SE (G : QB Lq → Dig) :
    ((hRSE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G).flatMap
      (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ :=
  trI_items _ _ _

/-- **THE BUNDLE'S `hrep` AT THE RUN ROOT** `q = (cR, hRSE G)`: every query of the listed run chain is in the
adversary's log followed by `vOCSE`'s. -/
theorem hrepR_SE {ι : Type} {st : ι → QB Lq} {hinj : Function.Injective st} {hst : ∀ c, decodeLink (st c).2.1 = none}
    (cR : ι) (hL : (startMsg cfg.domain).length ≤ Lq) (hcst : st cR = (cfg.key, ⟨startMsg cfg.domain, hL⟩))
    (hℓ : ℓ ≤ nE) (G : QB Lq → Dig) :
    ∀ z ∈ OC.queries G (((forestJ Rm Ks Lq st hinj hst).toEnc cR).chainOC
      ((hRSE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G).flatMap
        (stepsF Rm Ks Lq off Wf hWf hW64).items)),
      z ∈ ((Adv.runLog G).2
        ++ ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).runLog G).2).map Prod.fst := by
  set out := (vOCS Lq cfg sJ decOut d0 o0 (Adv.run G)).run G with hout
  set v := (Adv.run G).1.verdict with hv
  have hro : ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G) = opsE cfg v out := by
    rw [vOCSE_run]
    rfl
  have hpfx := trI_pfx (stepsF Rm Ks Lq off Wf hWf hW64) ℓ
    (runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
      (ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)))
  obtain ⟨pre, hpre, he⟩ := runHd_pfx_items Rm Ks Lq off Wf hWf hW64 cfg.key hk _ _ hpfx
  have hlen := items_len_eq Rm Ks Lq off Wf hWf hW64 he
  have hn : pre.length ≤ nE := by
    rw [← hlen]
    exact (trI_items _ _ _).trans hℓ
  rw [hro] at hpre
  intro z hz
  have h := rootQ_replay (st := st) (hinj := hinj) (hst := hst) (stepsF Rm Ks Lq off Wf hWf hW64) G cR cfg.domain
    cfg.key hL hcst nE (opsE cfg v out) pre _ hpre hn he z hz
  rw [vOCSE_log, List.map_append, List.map_append, List.mem_append, List.mem_append]
  exact Or.inr (Or.inr h)

/-- **A run-root window's heads** that are a prefix of the run chain's heads at the output's operations and within
`ℓ` items are a prefix of `hRSE G`. -/
theorem hpfxR_SE (G : QB Lq → Dig) (hd : List (ItF Rm Ks Lq))
    (h : hd <+: runHd Rm Ks Lq cfg.key hk (fun c => Wf (c + off cfg.key))
      (ropsS ((vOCSE cfg Lq sJ decOut d0 o0 nE (Adv.run G)).run G)))
    (hi : (hd.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items).length ≤ ℓ) :
    hd <+: hRSE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G :=
  pfx_trI _ _ h hi

/-- **THE BUNDLE'S `hpfx` AT `vOCSE`** for the per-window listing `chsW (wdB gS g hi)` and the replay listing with the
run root's listing `hRSE G`: from the run-root windows' heads (a prefix of the run chain's heads at the output's
operations, within `ℓ` items) and the tower windows' heads below `hT k`. -/
theorem hpfx_SE {ι Q D : Type} (gS : JStW4 → RunFS.Wins Unit ι (ItF Rm Ks Lq) Q D OutS)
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
    ∀ G q, q ∈ chsW (wdB gS g hi) ((Adv.bind (vOCSE cfg Lq sJ decOut d0 o0 nE)).run G) →
      ∃ r ∈ repJ cR cT cA cP (hRSE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G) (hT G) (hA G)
        (hP G) blocks,
        r.1 = q.1 ∧ q.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items <+:
          r.2.flatMap (stepsF Rm Ks Lq off Wf hWf hW64).items := fun G =>
  ChsJ.wdB_hpfx gS g hi (stepsF Rm Ks Lq off Wf hWf hW64) cR cT cA cP _ (hT G) (hA G) (hP G) _ hroot
    (fun s => hpfxR_SE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G _ (hS G s) (hSi G s))
    (fun k j hj => hpfxR_SE cfg Lq sJ decOut d0 o0 nE Adv Rm Ks off Wf hWf hW64 ℓ hk G _ (hB G k j hj)
      (hBi G k j hj))
    (fun k j hj => hBT G k j hj)

end AtSE

/-! ## Non-vacuity -/

section NonVac

theorem fxW_pos : ∀ _ : UInt64, 0 < (1 : ℕ) := fun _ => Nat.one_pos

theorem fxW_le : ∀ _ : UInt64, (1 : ℕ) ≤ 2 ^ 64 := fun _ => Nat.one_le_two_pow

/-- Honest: at the unit rule, `L = 64`, every prefix of the run chain's heads at the operations `ops` carries at most
`|ops|` items (`runHd_pfx_items`). Failure control: the two items of two squeezes exceed one operation (the bound is
load-bearing). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List Op
  premises ops := ¬ ((ZK60.Exec.opItems 0 [Op.squeeze, Op.squeeze]).length ≤ ops.length)
  honestAccepts ops := ∀ hd : List (ItF (fun _ => false) (fun x : Option Dig => x = none) 64),
    hd <+: runHd (fun _ => false) (fun x : Option Dig => x = none) 64 none rfl
      (fun c => (fun _ : UInt64 => (1 : ℕ)) (c + (fun _ : Option Dig => (0 : UInt64)) none)) ops →
    (hd.flatMap (stepsF (fun _ => false) (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxW_pos
      fxW_le).items).length ≤ ops.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  refine ⟨([Op.squeeze] : List Op), (show ¬ ((ZK60.Exec.opItems 0 [Op.squeeze, Op.squeeze]).length
    ≤ ([Op.squeeze] : List Op).length) by rw [opItems_length]; decide), fun hd h => ?_⟩
  obtain ⟨pre, hpre, he⟩ := runHd_pfx_items (fun _ => false) (fun x : Option Dig => x = none) 64 (fun _ => 0)
    (fun _ => 1) fxW_pos fxW_le none rfl [Op.squeeze] hd h
  rw [items_len_eq (fun _ => false) (fun x : Option Dig => x = none) 64 (fun _ => 0) (fun _ => 1) fxW_pos fxW_le he]
  exact hpre.length_le

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RDHr
