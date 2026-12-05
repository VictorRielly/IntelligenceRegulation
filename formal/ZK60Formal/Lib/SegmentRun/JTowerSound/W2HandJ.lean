/-
D102 step 7, lane J7 tower soundness, the first rung's window core, part (3): **the W2 hand-off on J's acceptance**.

`BatChainX.batChain_JX` takes J's acceptance `JAccW` at `{ Jp with first := f }` for any first rung `f` and, separately,
the tower verifier's acceptance `hv` at the installed `firstBlock .. src expand` on an outer transcript `outer` with
`houter : outer = runOps .. (vSJ pr o.jo)`. Here both come from `JAccW`, and the W2 rung's `BatchGood` is identified at
the batch the tower verifier's first rung computes, at the decoded rung's W2 root:

* **`t5_vSJ`**: on J's accepting slot loop and `M` check (`hPm`: `M` is W16R2's `maskField`), the transcript after `M`
  is `runOps` of J's run through `M` (`vSJ`) from the block transcript's start (`slotsLoop_tr`, `rt_mask_tr`);
* **`w2Hand_tv`**: an accepting hand-off `w2HandOf` on the claims `hc0 ++ [lg]` is the source evaluation, the tower's
  decode, the bind and the first rung's replay, with the W2 root the replay's rung's;
* **`jAccW_tv`**: on `JAccW` at `{ Jp with first := f }`, with the bridgeH tie `hf : f sc = firstBlock .. src expand`
  at the source evaluation's value `sc` (`hse`), the block's tags and configuration (`htg`, `hcf`), and the output's
  roots and values (`hrA`, `hrH`, `hva`, `hvh`: the wrapper's output tie), the tower verifier accepts on the
  transcript after `M` (`hv` and `houter` of `batChain_JX`, with `outer := runOps .. (vSJ pr out)`);
* **`jAccW_w2`**: under the same ties, `W2GoodB` at `{ Jp with first := f }` gives `BatchGood` of every batch the
  installed first rung's replay computes on that transcript, at its decoded rung's W2 root (`towerStep_w2`, then the
  executable is deterministic).

Premises (none carries the conclusion): `hPm`, the slot degrees (`hd1`, J's geometry), and the ties named above.

No probability bound. Witness `nonVacuity`: `splitLast [1, 2, 3] = some ([1, 2], 3)` (the claims' last entry split
off, `splitLast_concat`); failure fixture: `splitLast [] = none`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.CtrJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatChainX
import ZK60Formal.RunTrParts

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.W2HandJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (Batch LaterTail decodeTower bindBlock context laterChain towerVerify FirstBlock firstBlock
  firstBlockReplay FirstRungP BlockSrc BlockCfg Role)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Circuit (GF)

/-! ## 1. The transcript after `M` -/

/-- **The claims' last entry split off.** -/
theorem splitLast_concat {α : Type} (l : List α) (x : α) : splitLast (l ++ [x]) = some (l, x) := by
  simp [splitLast]

section Tr

variable {L : ℕ}

/-- **The transcript after J's accepting slot loop and `M` check is `runOps` of J's run through `M`.** -/
theorem t5_vSJ {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J) (key : Option Dig) (domain : List UInt8)
    (G : QB L → Dig) (out : JOut) (hPm : J.P.maskVerify = maskField pr.tag pr.S)
    (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape J.P i).2.2) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (t4 t5 : Tr)
    (hWl : slotsLoop (liftH G) J.P bga.1 bga.2.1 bga.2.2 [] 0 out.2.slots {}
      (jHdr (liftH G) J out.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1)) = .ok (rs, acc, t4))
    (hmv : J.P.maskVerify (liftH G) out.2.maskRoot (acc.fs ++ acc.hostFs) out.2.maskOpen t4 = .ok t5) :
    t5 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out)) := by
  have htM : t4 = runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (jAllOps J.P J.srcA J.srcH out) := by
    have := Link.slotsLoop_tr (liftH G) J.P _ _ _ out.2.slots [] 0 {} _ rs acc t4
      (fun i hi => by simpa using hd1 i hi) hWl
    rw [this, jHdr_eq, jAllOps, runOps_append, runOps_append]
  rw [hPm] at hmv
  rw [(ZK60.ProtocolClassify.rt_mask_tr pr.tag pr.S (liftH G) _ _ _ _ _ hmv).1, htM, vSJ, Link.stpsOps_append,
    Link.stpsOps_opsStps, runOps_append]

end Tr

/-! ## 2. The hand-off, step by step -/

section Hand

variable {SrcC FP : Type}

/-- **An accepting hand-off** on the claims `hc0 ++ [lg]` is the source evaluation, the tower's decode, the bind and the
first rung's replay; its W2 root is the replay's rung's. -/
theorem w2Hand_tv (H : HIn → Dig) (J : JParams SrcC FP) (aR hR : Dig) (ac hc0 : List Block.ZClaim) (lg : Block.ZClaim)
    (bytes : List UInt8) (t : Tr) (b2 : Batch) (w2Root : Dig) (tail : LaterTail)
    (h : w2HandOf H J aR hR ac (hc0 ++ [lg]) bytes t = some (b2, w2Root, tail)) :
    ∃ sc, J.srcEval ac hc0 lg = some sc ∧ ∃ fp, decodeTower J.cfg.later ((J.first sc).decode aR hR) bytes
        = some (fp, tail)
      ∧ ∃ trial parent ws, bindBlock H J.cfg.kOpen t aR hR (ac.map Block.ZClaim.value)
          (hc0.map Block.ZClaim.value ++ [Fp2.zero]) J.cfg.allowZero = some (trial, parent, ws)
        ∧ (J.first sc).replay (context H J.cfg.kOpen J.cfg.later parent) ws aR hR fp = some b2
        ∧ w2Root = (J.first sc).w2Root fp := by
  unfold w2HandOf at h
  rw [splitLast_concat] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Option.bind_some] at h
  obtain ⟨u, -, sc, hsc, ⟨fp, tail'⟩, hdec, ⟨trial, parent, ws⟩, hb, b2', hr, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact ⟨sc, hsc, fp, hdec, trial, parent, ws, hb, hr, rfl⟩

end Hand

/-! ## 3. The tower's acceptance and the W2 batch on `JAccW` -/

section Acc

variable {L : ℕ} {SrcC : Type} (key : Option Dig) (domain : List UInt8) (Jp : JParams SrcC FirstRungP)
  (f : SrcC → FirstBlock FirstRungP) (k hdrLen : ℕ) (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2)
  (rs : List SlotRec) (acc : Acc) (pr : JMProf Jp) (hPm : Jp.P.maskVerify = maskField pr.tag pr.S)
  (hd1 : ∀ i, i < out.2.slots.length → 1 ≤ (slotShape Jp.P i).2.2)
  (tags : Role → MTag) (C : BlockCfg) (Gf : ZK60.B6b.TowerExec.FirstGeo) (kOpen : Dig) (nttLog : ℕ) (z : Bool)
  (src : BlockSrc) (sc : SrcC) (expand : Dig → Dig → List UInt8 → Option FirstRungP) (aR hR : Dig) (va vh : List Fp2)
  (hse : Jp.srcEval acc.claims.a acc.claims.h Jp.P.logupSumClaim = some sc)
  (hf : f sc = firstBlock (liftH G) tags Gf kOpen nttLog z src expand) (htg : Jp.tags = tags) (hcf : Jp.cfg = C)
  (hrA : out.2.aRoot = aR) (hrH : out.2.hRoot = hR) (hva : acc.claims.a.map Block.ZClaim.value = va)
  (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = vh)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **On J's acceptance the tower verifier accepts on the transcript after `M`** at the installed first rung (`hv` and
`houter` of `batChain_JX`). -/
theorem jAccW_tv (hWa : JAccW key domain { Jp with first := f } k hdrLen G out bga rs acc) :
    ∃ bytes t', out.1.2 = some bytes
      ∧ towerVerify (liftH G) tags C (firstBlock (liftH G) tags Gf kOpen nttLog z src expand)
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) (Link.stpsOps (vSJ pr out))) aR hR va vh bytes
        = some t' := by
  obtain ⟨-, -, t4, t5, bytes, t', hWl, -, hmv, hb, hts⟩ := hWa
  have h5 := t5_vSJ pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
  refine ⟨bytes, t', hb, ?_⟩
  unfold towerStep at hts
  rw [splitLast_concat] at hts
  simp only [Option.bind_eq_bind, Option.bind_some] at hts
  rw [← h5, ← hrA, ← hrH, ← hva, ← hvh, ← hf, ← htg, ← hcf]
  revert hts
  cases hbal : balanceOk Jp.P.logupSumClaim
  · intro hts
    simp at hts
  · intro hts
    simp only [hse] at hts
    simpa using hts

variable {K : Type} [Field K] [Algebra GF K] {μ ι R : Type} [Fintype ι] (A : OC (QB L) Dig JOut) (U : K)
  (enc : (μ → K) →ₗ[K] (ι → K)) (e : ℕ) (rowOf : ℕ → R) (colOf : ℕ → μ)
  (Vw2 : List (QB L × Dig) → Dig → R → ι → K)

include hPm hd1 hse hf htg hcf hrA hrH hva hvh in
/-- **`W2GoodB` gives `BatchGood` of the installed first rung's batch at its rung's W2 root** (module header): every
decode, bind and replay the tower verifier runs on the transcript after `M` hands on a `BatchGood` batch. -/
theorem jAccW_w2 (hA : A.run G = out) (hWa : JAccW key domain { Jp with first := f } k hdrLen G out bga rs acc)
    (hW2 : W2GoodB key domain { Jp with first := f } A U enc e rowOf colOf Vw2 G)
    (bytes : List UInt8) (hb : out.1.2 = some bytes) (fp : FirstRungP) (tail : LaterTail) (trial : Tr) (parent : Dig)
    (ws : List Fp2) (b2 : Batch)
    (hd : decodeTower C.later (expand aR hR) bytes = some (fp, tail))
    (hbd : bindBlock (liftH G) C.kOpen (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
      (Link.stpsOps (vSJ pr out))) aR hR va vh C.allowZero = some (trial, parent, ws))
    (hr : firstBlockReplay (liftH G) tags Gf kOpen nttLog z src (context (liftH G) C.kOpen C.later parent) ws aR hR fp
      = some b2) :
    BatchGood U enc e rowOf colOf b2 (Vw2 (A.runLog G).2 fp.w2Root) := by
  obtain ⟨-, hbga, t4, t5, bytes', t', hWl, -, hmv, hb', hts⟩ := hWa
  have h5 := t5_vSJ pr key domain G out hPm hd1 bga rs acc t4 t5 hWl hmv
  rw [hb] at hb'
  cases hb'
  obtain ⟨b2', w2Root, tail', hw, -⟩ := towerStep_w2 (liftH G) { Jp with first := f } _ _ _ _ bytes t5 t' hts
  have hgood := hW2 rs acc t4 t5 bytes b2' w2Root tail' (by subst hA hbga; exact hWl) (by subst hA; exact hmv)
    (by subst hA; exact hb) (by subst hA; exact hw)
  obtain ⟨sc', hsc', fp', hd', trial', parent', ws', hbd', hr', hw2⟩ :=
    w2Hand_tv (liftH G) { Jp with first := f } _ _ _ _ _ bytes t5 b2' w2Root tail' hw
  have e1 : sc' = sc := Option.some.inj (hsc'.symm.trans hse)
  subst e1
  have hfs : ({ Jp with first := f } : JParams SrcC FirstRungP).first sc' = firstBlock (liftH G) tags Gf kOpen nttLog z
      src expand := hf
  rw [hfs] at hd' hr' hw2
  have hcf' : ({ Jp with first := f } : JParams SrcC FirstRungP).cfg = C := hcf
  rw [hcf', h5, hrA, hrH, hva, hvh] at hbd'
  rw [hcf'] at hd' hr'
  rw [hrA, hrH] at hd' hr'
  have e2 := hd'.symm.trans hd
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have e3 := hbd'.symm.trans hbd
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, rfl, rfl⟩ := e3
  have e4 : b2' = b2 := Option.some.inj (hr'.symm.trans hr)
  subst e4
  rw [hw2] at hgood
  exact hgood

end Acc

/-! ## Fixtures -/

/-- The component's non-vacuity (gate convention, module header): `splitLast [1, 2, 3] = some ([1, 2], 3)`
(`splitLast_concat`); failure fixture: `splitLast [] = none`, the empty claim list has no last entry. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([1, 2, 3] : List ℕ) = [1, 2] ++ [3]
  honestAccepts _ := splitLast ([1, 2, 3] : List ℕ) = some ([1, 2], 3) ∧ splitLast ([] : List ℕ) = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), rfl, splitLast_concat [1, 2] 3, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.W2HandJ
