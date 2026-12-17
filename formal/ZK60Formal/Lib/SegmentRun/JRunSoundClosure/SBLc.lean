/-
Profile J v2 (D109), lane J7b, ruling (a) on J7b-hd1: **the later chain's facts at the census**
(`SBXk.LaterChainFactsG` on an accepting recording census replay at S's rule, offset `0`).

* **`a3FC`** (the census BAT window: the child's `8` absorbs, the head's steps, `jointT3`'s absorbs), **`hdrC`** (the
  census first-rung statement header: the child's keyed absorbs from the joint opening);
* **`s2C_run`** (the head's steps run as target, mask sum, `ε`, fold rounds, W2 root, position draws);
* **`hgdC`** (the header guard `hgd` at every cut: every census chain entry is a one-key item);
* **`lcfC`**: on hFCen's premises (`SBBp.bridgeC`'s) and the reader fact `hR` at the draws-free statement
  `(hdrC .., 0)`, a `LaterFirstVals` record `fv` at the census reader `SBHrC.jfJC` (`a₁ = 8`, `a₂ = 9`, key `some kJ`,
  rule `WfC`) with a `LaterChainFactsG` record at `xF := SBXn.childXH 8 (WfC ..)`, `a₃F := a3FC`,
  `labF := jfBatLabC (some kJ)`, the offsets `SBZo.a2C ..`, any census window `Wd` whose heads are `SBWs.hdCS`:
  `hτC`/`hτR` from `SBCc.tauC`, `hpre`/`hok2`/`hok3`/`hokB`/lengths from `SBCc.cutC`, `hrd` from
  `SBHrC.fL_readAll_JC` at `SBFv.lfv_fjR`'s values (determinism of the draws), `hcx` from `SBXn.childXH_some`, `hgd`
  from `hgdC`.

No premise carries a conclusion: `hR` is the reader fact (proved outside the guard by the provider), `hhd` holds by
`rfl` at the census window. No probability bound; the constant does not change.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBCc`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBCc
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBFv
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXk
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBXn
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBHrC
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBLc

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Circuit (GF gP)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF RlF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (fL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvW (LaterFirstVals)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXk (LaterChainFactsG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBXn (childXH childXH_some)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRb2 (jVerT JRec PreOut2 RbC2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBRec (fjStpsC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHdC (cenOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBZc (Zc nsCen WfC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBNs (KsC stC stC_inj forestC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBWs (hdCS hWCS hW64CS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBCp (PinR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC (s2C t3StpsC batStpsC foldAbC jfJC jfBatLabC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenAuSJ (OqF AuContract)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule replayR verifyBaseR firstJointR srcColsR)
open ZK60.Lib.SegmentRun.JHonest.InstalledProducer (attachmentCfg)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov (jointChildOps jointChildOps_length R_J
  jointOpening_start_noLink)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJointJ (sJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterJointJ (s2J s3J sBJ)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lStps rsL lt3Stps)
open ZK60.Lib.SegmentRun.JTowerSound.LaterBaseRd (bStps)
open ZK60.Lib.SegmentRun.JHonest.OutWire (shield3bOutJointGeo)

/-! ## 1. Constants and the head's run -/

section Pure

/-- **The census BAT window**: the child's `8` absorbs, the head's `4 + 2·rowVars + m2` steps and `jointT3`'s
`1 + 2·checks` absorbs. -/
def a3FC : ℕ := 13 + 2 * sJ.rowVars + idxCnt sJ.checks sJ.checks + 2 * sJ.checks

variable {L : ℕ} (G : QB L → Dig)

/-- **The census first-rung statement header**: the child's keyed absorbs from the joint opening. -/
noncomputable def hdrC (kJ key root : Dig) (trial : Tr) : List (TItem × Dig) :=
  (opTrace (liftH G) (Tr.newKeyed (liftH G) (ascii jointOpening) (some kJ))
    (jointChildOps kJ key shield3bOutJointGeo root trial)).map (keyE (some kJ) (fun _ => 0))

variable (H : HIn → Dig)

/-- **The head's steps run**: target, mask sum, `ε`'s squeeze, the fold rounds, the W2 root, the position draws. -/
theorem s2C_run (T : Tr) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (x : Fp2) :
    runOps H T (Link.stpsOps (s2C ms rs w2 m2 x))
      = runOps H ((runOps H ((((T.absorb H (ascii "joint-classifier-fold-target") (fpB [x])).absorb H
          (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).2)
          (Link.stpsOps (foldStps (foldAbC rs)))).absorb H (ascii "joint-classifier-w2-root-before-source-columns")
          w2.toList) (List.replicate m2 Op.squeeze) := by
  unfold s2C
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_cons,
    Link.stpsOps_cons, Link.stpsOps_nil]
  simp only [Link.Stp.ops, runOps_append, List.replicate_one, List.append_nil]
  rfl

/-- The head's steps have `4 + 2·|rs| + m2` operations. -/
theorem s2C_len (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (x : Fp2) :
    (Link.stpsOps (s2C ms rs w2 m2 x)).length = 4 + 2 * rs.length + m2 := by
  unfold s2C
  rw [Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_cons, Link.stpsOps_append, Link.stpsOps_cons,
    Link.stpsOps_cons, Link.stpsOps_nil, SBRec.foldAbC_ops]
  simp only [Link.Stp.ops, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    SBZo.foldOpsT_len]
  omega

/-- A keyed trace's first `|stpsOps A|` entries are `A`'s trace (`BatGL.take_tr`'s twin). -/
theorem take_trC (T : Tr) (A B : List Link.Stp) (f : TItem × Dig → TItem × Dig) (n : ℕ)
    (hn : (Link.stpsOps A).length = n) :
    ((opTrace H T (Link.stpsOps (A ++ B))).map f).take n = (opTrace H T (Link.stpsOps A)).map f := by
  rw [Link.stpsOps_append, Block.opTrace_append, List.map_append,
    List.take_left' (by rw [List.length_map, Block.opTrace_length, hn])]

/-- `jointT3`'s absorbs have `1 + 2·|gens|` operations. -/
theorem t3C_len (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) :
    (Link.stpsOps (t3StpsC pt gens)).length = 1 + 2 * gens.length := by
  rw [SBRec.t3C_ops]
  unfold ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.jointT3Ops
  rw [List.length_cons]
  have h : ∀ gs : List (ℕ × Fp2 × Fp2), (gs.flatMap fun g =>
      [Op.absorb (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
       Op.absorb (ascii "joint-classifier-authenticated-source-and-u") ([g.2.1, g.2.2].flatMap Fp2.toBytes)]).length
      = 2 * gs.length := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [h]
  omega

end Pure

/-! ## 2. The header guard -/

section Guard

variable {L : ℕ} (G : QB L → Dig) (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)

/-- Entries each carrying a one-key item relate to a one-key chain (`BatGL.relE_of`'s census twin). -/
theorem relE_ofC : ∀ l : List (ItF R_J (KsC kJ) L × Dig),
    (∀ e ∈ l, ∃ a : ItB L, RlF R_J (KsC kJ) L (some kJ) a e.1) →
      ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R_J (KsC kJ) L (some kJ))) τ1 l
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | e :: l, h => by
    obtain ⟨a, ha⟩ := h e List.mem_cons_self
    obtain ⟨τ1, hτ⟩ := relE_ofC l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    exact ⟨(a, e.2) :: τ1, List.Forall₂.cons ⟨ha, rfl⟩ hτ⟩

/-- **THE CENSUS HEADER GUARD** (`LaterChainFactsG.hgd` at every cut `n`): on an accepting recording census replay
every entry of the census chain carries a one-key item under the joint key. -/
theorem hgdC (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    (au : AuOC L) (tags : Role → MTag) (C : JointCfg) (nL : ℕ) {σ : Type}
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8))
    (x : Tr × Dig × List SiteJ × LaterP) (z : Tr × Tr × List Fp2) (key : Dig) (hk : x.1.key = some key)
    (tl : LaterTail) (t' : Tr)
    (hRb : (RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G
      = (b, some (x, some z), (jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run G))
    (hacc : ((jVerT au tags C nL shield3bOutJointGeo x.2.2.1 z.2.1 z.2.2 x.2.1 x.2.2.2 tl).run G).1 = some t')
    (n : ℕ) :
    ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R_J (KsC kJ) L (some kJ))) τ1
      ((((forestC kJ hLJ).toEnc ()).chainFrom G []
        ((hdCS L kJ ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)).flatMap
          (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS).items)).take n) := by
  have hL16 : 65536 ≤ L := le_trans (by norm_num) hL20
  have hH : hdCS L kJ ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)
      = BatSZ.hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) (fun _ => 0) (some kJ) rfl
        (cenOps kJ shield3bOutJointGeo) ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G) := by
    rw [hRb]
    exact SBGd.hdCen_acc G kJ hWCS hW64CS (fun _ => 0) hL20 hL64 rfl au tags C nL b x z key hk tl t' hacc
  have hit := SBPe.hdC_items kJ (fun _ => 0) hWCS hW64CS hL16 hL64 rfl hfitC au tags C nL P2 b G
  rw [hH]
  apply relE_ofC kJ
  intro e he
  have h1 : e.1 ∈ (BatSZ.hdBHS R_J (KsC kJ) L (WfC (nsCen shield3bOutJointGeo.later)) (fun _ => 0) (some kJ) rfl
      (cenOps kJ shield3bOutJointGeo) ((RbC2 au tags C nL P2 kJ shield3bOutJointGeo b).run G)).flatMap
      (stepsF R_J (KsC kJ) L (fun _ => 0) (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS).items := by
    have h := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_mem_take he)
    rw [ChainEnc.chainFrom_nil_map_fst] at h
    exact h
  have h2 := List.mem_map_of_mem (f := fun y : ItF R_J (KsC kJ) L => y.1.1) h1
  rw [hit] at h2
  obtain ⟨t, -, ht⟩ := List.mem_map.mp h2
  have hf : NIt.Fits R_J L (.std (some kJ) t) := ht ▸ e.1.1.2
  exact ⟨⟨t, hf.1, hf.2.1⟩, ht.symm⟩

end Guard

/-! ## 3. The later chain's facts at the census -/

section Facts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (G : QB L → Dig) (kJ : Dig) (hLJ : (startMsg (ascii jointOpening)).length ≤ L)
  (hn : 0 < sJ.width) (hnQ : sJ.checks ≤ idxCnt sJ.checks sJ.checks * 4) (e B wT : ℕ)
  (datB : List (QB L × Dig) → List (TItem × Dig) →
      ZK60.B6b.BindData K (Fin (2 ^ sJ.codeLog)) (Fin (sJ.width + sJ.pads)) (Fin wT) sJ.rowVars)
  (uB : List (QB L × Dig) → List (TItem × Dig) → Fin (2 ^ sJ.codeLog) → K)
  (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)

/-- **THE LATER CHAIN'S FACTS AT THE CENSUS** (module header). -/
theorem lcfC (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64)
    (hfitC : ∀ (key root : Dig) (t : Tr), ∀ op ∈ jointChildOps kJ key shield3bOutJointGeo root t,
      ∃ l x, op = Op.absorb l x ∧ 48 + l.length + x.length ≤ L)
    {lr : LeafRule} (lo : LeafOC lr L) {oq : OqF L} (ac : AuContract (auLeaf lo.oc) lr oq)
    (tags : Role → MTag) (nttLog nL : ℕ) {σ : Type}
    (P2 : σ × List (List UInt8) → OC (QB L) Dig (Option PreOut2)) (b : σ × List (List UInt8))
    (outer : Tr) (root : Dig) (wc : List SiteJ) (fr : LaterP) (tail : LaterTail)
    (hP : (P2 b).run G = some (outer, root, wc, fr, tail))
    (hwc : wc.length = 54 ∧ ∀ c ∈ wc, c.terms.length ≤ 3)
    (trial child : Tr) (ws : List Fp2) (b2 b3 bB : Batch) (terminal : Tr) (ptarget2 ptarget3 : Fp2)
    (gens2 gens3 : List (ℕ × Fp2 × Fp2))
    (hbind : bindJoint (liftH G) kJ shield3bOutJointGeo ZK60.J.sites outer root wc = some (trial, child, ws))
    (hfirst : firstJointR lr (liftH G) tags (attachmentCfg kJ nttLog) wc child ws root fr = some b2)
    (h2 : replayR lr (liftH G) tags nL ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second = some b3)
    (h3 : replayR lr (liftH G) tags nL ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third = some bB)
    (hB : verifyBaseR lr (liftH G) tags sBJ tail.third.nextRoot bB tail.base = some terminal)
    (hp2 : PinR lr (liftH G) tags ⟨s2J, s3J⟩ fr.nextRoot b2 tail.second ptarget2 gens2)
    (hp3 : PinR lr (liftH G) tags ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third ptarget3 gens3)
    (hau : SBFa.AuK (KsC kJ) (auLeaf lo.oc) tags)
    (tsOf : List (TItem × Dig) × (Fin wT → K) → List WTerm)
    (hR : ∀ key, outer.key = some key → ∀ tgt ts,
      claimBatch sJ.rowVars sJ.width true [(0, wc.map fun c => (c.terms, c.value))] ws = some (tgt, ts) →
        tsOf (hdrC G kJ key root trial, fun _ => 0) = ts)
    {α : Type} (Wd : Wins Unit Unit (ItF R_J (KsC kJ) L) (QB L) Dig α) (a : α)
    (hhd : Wd.heads () a
      = hdCS L kJ ((RbC2 (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 kJ shield3bOutJointGeo b).run G)) :
    ∃ fv : LaterFirstVals (jfJC U hbij sJ hn hnQ sJ.maskWords e sJ.rowVars B wT (WfC (nsCen shield3bOutJointGeo.later))
        8 9 (some kJ) id datB uB gYP) nttLog sJ sJ.maskWords tsOf s2J L b2 G,
      Nonempty (LaterChainFactsG (xF := childXH 8 (WfC (nsCen shield3bOutJointGeo.later)))
        (jfJC U hbij sJ hn hnQ sJ.maskWords e sJ.rowVars B wT (WfC (nsCen shield3bOutJointGeo.later))
          8 9 (some kJ) id datB uB gYP) a3FC (jfBatLabC (some kJ)) nttLog sJ sJ.maskWords tsOf s2J s3J sBJ L
        R_J (KsC kJ) (fun _ => 0) (stC kJ hLJ) (stC_inj kJ hLJ) (fun _ => jointOpening_start_noLink)
        (WfC (nsCen shield3bOutJointGeo.later)) hWCS hW64CS (some kJ) (some kJ)
        SBZo.a2C (SBZo.b2aC shield3bOutJointGeo.later) (SBZo.a3C shield3bOutJointGeo.later)
        (SBZo.b3aC shield3bOutJointGeo.later) (SBZo.aBC shield3bOutJointGeo.later)
        (SBZo.aPC shield3bOutJointGeo.later) Wd () a fr.nextRoot b2 tail b3 bB ptarget2 ptarget3 gens2 gens3 G fv) := by
  obtain ⟨hRb, hacc, key, tgt, ts, r1, r2, r3, gens, hk, hch, hb2, hb3, hb4, hcb, hd1, hfl, hci, hsc, hrl, hgl, l2,
    g2, l3, g3, hops, -⟩ := SBBp.bridgeC G lo ac tags kJ nttLog nL P2 b outer root wc fr tail hP hwc trial child ws b2
    b3 bB terminal ptarget2 ptarget3 gens2 gens3 hbind hfirst h2 h3 hB hp2 hp3 (fun _ => 0) rfl hau
  set J := jfJC U hbij sJ hn hnQ sJ.maskWords e sJ.rowVars B wT (WfC (nsCen shield3bOutJointGeo.later))
    8 9 (some kJ) id datB uB gYP with hJ
  -- the first rung's values
  obtain ⟨tgt', fv, hcb', eT, er, ex0, etw, -, esc, et5, hlab, -, exθ, em0, ew2, emb⟩ :=
    SBFv.lfv_fjR J rfl rfl rfl G lr tags kJ nttLog wc child ws root fr b2 hfirst tsOf
      (hdrC G kJ key root trial, fun _ => 0) (hR key hk)
  refine ⟨fv, ?_⟩
  -- determinism of the draws
  have htg : tgt' = tgt := by
    have h := hcb'.symm.trans hcb
    exact (Prod.mk.inj (Option.some.inj h)).1
  set ms := fr.fold.maskSum with hms
  set rs := fr.fold.rounds with hrs
  set w2 := fr.nextRoot with hw2
  set H := liftH G with hH
  set T' := (child.absorb H (ascii "joint-classifier-fold-target") (fpB [tgt])).absorb H
    (ascii "joint-classifier-fold-mask-sum") (fpB [ms]) with hT'
  have eT' : fv.T = T' := by rw [eT, htg]; rfl
  have hr1 : r1 = (fv.eps, fv.t1) := by
    have h : drawField H T' true = some r1 := hd1
    rw [← eT'] at h
    have e : drawField H fv.T true = some (fv.T.challengeFp2 H) := rfl
    rw [e, fv.heps] at h
    exact (Option.some.inj h).symm
  have et1 : fv.t1 = (T'.squeeze H).2 := by
    have h := congrArg Prod.snd fv.heps
    rw [eT'] at h
    exact h.symm
  have hr2 : r2 = (fv.point, fv.ptarget, fv.t2, fv.c') := by
    have h := fv.hfr
    rw [er, ex0, htg] at h
    rw [hr1] at hfl
    exact Option.some.inj (hfl.symm.trans h)
  have hr3 : r3 = (fv.pos, fv.t3) := by
    have h := fv.hpos
    rw [etw] at h
    rw [hr2] at hci
    exact Option.some.inj (hci.symm.trans h)
  have hgs : gens = fv.gens := by
    rw [hr2, hr3] at hsc
    exact Option.some.inj (hsc.symm.trans esc)
  have et2 : fv.t2 = runOps H fv.t1 (Link.stpsOps (foldStps (foldAbC rs))) := by
    have h := ZK60.Lib.SegmentRun.JTower.foldRounds_tr H fv.rounds [] fv.x0 fv.t1 [] _ fv.hfr
    rw [er] at h
    exact h
  have et3 : fv.t3 = runOps H fv.tw (List.replicate (idxCnt sJ.checks sJ.checks) Op.squeeze) :=
    ZK60.Lib.SegmentRun.JTower.challengeIndices_tr H fv.tw sJ.checks (2 ^ sJ.codeLog) fv.pos fv.t3 fv.hpos
  -- the head's run ends at fv.t3
  have ht4 : runOps H child (Link.stpsOps (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt)) = fv.t3 := by
    rw [s2C_run, et3, etw, et2, et1]
  have et5' : fv.t5 = runOps H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens)) := by
    rw [et5, ZK60.Lib.SegmentRun.JTowerSound.FirstJointJCov.jointT3_ops, SBRec.t3C_ops, hr2, hgs]
  -- the steps' whole-step facts
  have hok0 := SBZc.stpOK_Zc kJ key shield3bOutJointGeo root trial ms rs w2 tgt r2.2.1 gens b2 b3 bB tail ptarget2
    ptarget3 gens2 gens3 hrl hgl l2 l3 SBZc.geoS SBZc.sumS
  rw [← SBCc.wfC0 kJ] at hok0
  unfold Zc at hok0
  have hokC := stpOK_left _ _ _ _ hok0
  have hR1 := stpOK_right _ _ _ _ hok0
  have hsq0 : (0 : UInt64) + UInt64.ofNat (Link.stpsSq (Link.opsStps (jointChildOps kJ key shield3bOutJointGeo root
      trial))) = 0 := by
    unfold jointChildOps
    rfl
  rw [hsq0] at hR1
  unfold fjStpsC at hR1
  rw [List.append_assoc] at hR1
  have hokS := stpOK_left _ _ _ _ hR1
  have hR2 := stpOK_right _ _ _ _ hR1
  have hok3' := stpOK_left _ _ _ _ hR2
  rw [hgl] at hok3'
  have hc0 : child.counter = 0 := by
    rw [hch, runOps_counter]
    unfold jointChildOps
    rfl
  have hc3 : fv.t3.counter = 0 + UInt64.ofNat (Link.stpsSq (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt)) := by
    rw [← ht4, runOps_counter, Link.opsCtr_stpsOps, hc0]
  rw [← hc3] at hok3'
  -- the cut and the offsets
  have hb2' : b2.tr = runOps H (Tr.newKeyed H (ascii jointOpening) (some kJ))
      (jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt r2.2.1 gens)) := by
    rw [runOps_append, ← hch]
    exact hb2
  obtain ⟨hpre, hk2, hk3, hkB, ha2l, hl2, hl3, hb2l, hb3l⟩ := SBCc.cutC G kJ key root trial ms rs w2 tgt r2.2.1 gens
    b2 b3 bB tail ptarget2 ptarget3 gens2 gens3 hrl hgl l2 g2 l3 g3 hb2' hb3 hb4
  have hτ := SBCc.tauC G kJ hLJ hL20 hL64 hfitC (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 b
    (outer, root, wc, fr) (trial, child, ws) key hk tail terminal hRb hacc ms rs w2 tgt r2.2.1 gens b2 b3 bB ptarget2
    ptarget3 gens2 gens3 hops hch hb2 hb3 hb4
  obtain ⟨pre, hpreD⟩ : ∃ p, p = (opTrace H (Tr.newKeyed H (ascii jointOpening) (some kJ))
      (jointChildOps kJ key shield3bOutJointGeo root trial ++ Link.stpsOps (fjStpsC ms rs w2 tgt r2.2.1 gens))).map
      (keyE (some kJ) (fun _ => 0)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2D⟩ : ∃ p, p = (opTrace H b2.tr (Link.stpsOps (lStps ⟨s2J, s3J⟩ w2 b2 tail.second
      (idxCnt s2J.checks s2J.checks) ptarget2 gens2 (1 + 2 * s2J.checks)))).map (keyE (some kJ) (fun _ => 0)) :=
    ⟨_, rfl⟩
  obtain ⟨K3, hK3D⟩ : ∃ p, p = (opTrace H b3.tr (Link.stpsOps (lStps ⟨s3J, sBJ⟩ tail.second.nextRoot b3 tail.third
      (idxCnt s3J.checks s3J.checks) ptarget3 gens3 (1 + 2 * s3J.checks)))).map (keyE (some kJ) (fun _ => 0)) :=
    ⟨_, rfl⟩
  obtain ⟨KB, hKBD⟩ : ∃ p, p = (opTrace H bB.tr (Link.stpsOps (bStps sBJ tail.third.nextRoot bB tail.base
      (idxCnt sBJ.checks sBJ.checks)))).map (keyE (some kJ) (fun _ => 0)) := ⟨_, rfl⟩
  rw [← hpreD, ← hK2D, ← hK3D, ← hKBD] at hτ
  rw [← hpreD] at hpre
  have hpl : pre.length = (jointChildOps kJ key shield3bOutJointGeo root trial
      ++ Link.stpsOps (fjStpsC ms rs w2 tgt r2.2.1 gens)).length := by
    rw [hpreD, List.length_map, Block.opTrace_length]
  have hK2l : K2.length = SBZo.lN shield3bOutJointGeo.later.w2 := by
    rw [hK2D, List.length_map, Block.opTrace_length, hl2]
  have hK3l : K3.length = SBZo.lN shield3bOutJointGeo.later.w3 := by
    rw [hK3D, List.length_map, Block.opTrace_length, hl3]
  have hcl : (hdrC G kJ key root trial).length = 8 := by
    unfold hdrC
    rw [List.length_map, Block.opTrace_length, jointChildOps_length]
  -- the first rung's trace pieces
  have hpS : pre = hdrC G kJ key root trial
      ++ ((opTrace H child (Link.stpsOps (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt))).map
          (keyE (some kJ) (fun _ => 0))
        ++ (opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens ++ batStpsC (1 + 2 * sJ.checks)))).map
          (keyE (some kJ) (fun _ => 0))) := by
    rw [hpreD, Block.opTrace_append, ← hch]
    unfold fjStpsC
    rw [Link.stpsOps_append, Block.opTrace_append, ht4, hgl, List.map_append, List.map_append]
    rfl
  have hlen1 : (Link.stpsOps (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt)).length
      = 4 + 2 * rs.length + idxCnt sJ.checks sJ.checks := s2C_len ms rs w2 _ tgt
  have hlenT : (Link.stpsOps (t3StpsC r2.2.1 gens)).length = 1 + 2 * sJ.checks := by
    rw [t3C_len, hgl]
  have hs2t : ((opTrace H child (Link.stpsOps (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt))).map
      (keyE (some kJ) (fun _ => 0))).take 1
      = (opTrace H child (Link.stpsOps [Link.Stp.ab (ascii "joint-classifier-fold-target") (fpB [tgt])])).map
        (keyE (some kJ) (fun _ => 0)) :=
    take_trC H child [Link.Stp.ab (ascii "joint-classifier-fold-target") (fpB [tgt])] _ _ 1 rfl
  have htbt : ((opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens ++ batStpsC (1 + 2 * sJ.checks)))).map
      (keyE (some kJ) (fun _ => 0))).take (1 + 2 * sJ.checks)
      = (opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens))).map (keyE (some kJ) (fun _ => 0)) :=
    take_trC H fv.t3 _ _ _ _ hlenT
  have hcR : tRem (WfC (nsCen shield3bOutJointGeo.later)) (hdrC G kJ key root trial) = some 0 := by
    have h := ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H (WfC (nsCen shield3bOutJointGeo.later))
      (some kJ) (fun _ => 0) [] (Tr.newKeyed H (ascii jointOpening) (some kJ)) _ rfl hokC
    rw [List.nil_append, Link.stpsOps_opsStps] at h
    exact h
  have hτ8 : (pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take 8 = hdrC G kJ key root trial := by
    rw [hpS, List.append_assoc]
    exact List.take_left' hcl
  refine ⟨⟨fun _ => 0, pre, [], K2, K3, KB, pre ++ (K2 ++ (K3 ++ (KB ++ []))), hK2D, hK3D, hKBD, rfl, hpre,
    hk2, hk3, hkB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hpl]; exact ha2l.symm
  · rw [hpl, ha2l, Nat.add_assoc, hb2l]; rfl
  · rw [List.length_append, hpl, hK2l]; unfold SBZo.a3C; omega
  · rw [List.length_append, hpl, hK2l]
    unfold SBZo.b3aC SBZo.a3C
    have e3 : (Link.stpsOps (rdStps (rsL tail.third (idxCnt s3J.checks s3J.checks)))).length
        = (Link.stpsOps (rdStps (rsL tail.third (idxCnt shield3bOutJointGeo.later.w3.checks
          shield3bOutJointGeo.later.w3.checks)))).length := rfl
    rw [← ha2l]
    omega
  · rw [List.length_append, List.length_append, hpl, hK2l, hK3l]; unfold SBZo.aBC SBZo.a3C; omega
  · rw [List.length_append, List.length_append, hpl, hK2l, hK3l]; unfold SBZo.aPC SBZo.aBC SBZo.a3C; omega
  · show 9 ≤ pre.length + 4
    rw [hpl, List.length_append, jointChildOps_length]
    omega
  · -- hrd
    obtain ⟨S2, hS2⟩ : ∃ x, x = (opTrace H child (Link.stpsOps (s2C ms rs w2 (idxCnt sJ.checks sJ.checks) tgt))).map
        (keyE (some kJ) (fun _ => 0)) := ⟨_, rfl⟩
    obtain ⟨TB, hTB⟩ : ∃ x, x = (opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens
        ++ batStpsC (1 + 2 * sJ.checks)))).map (keyE (some kJ) (fun _ => 0)) := ⟨_, rfl⟩
    rw [← hS2, ← hTB] at hpS
    rw [← hS2] at hs2t
    rw [← hTB] at htbt
    have hsplit : hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * sJ.checks)
        ++ TB.drop (1 + 2 * sJ.checks) = pre := by
      rw [hpS]
      simp only [List.append_assoc]
      rw [List.take_append_drop, ← List.append_assoc (List.take 1 S2), List.take_append_drop]
    have htake : (pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take (pre.length + 4)
        = hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * sJ.checks)
          ++ TB.drop (1 + 2 * sJ.checks) ++ (K2 ++ (K3 ++ (KB ++ []))).take 4 := by
      rw [List.take_length_add_append, hsplit]
    have hhe : hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1 = hdrC G kJ key root trial ++ S2 := by
      rw [List.append_assoc, List.take_append_drop]
    have hE : (hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1).drop (9 - 1) = S2 := by
      rw [hhe]
      exact List.drop_left' hcl
    have hhd9 : (hdrC G kJ key root trial ++ S2.take 1).length = 9 := by
      rw [List.length_append, hcl, List.length_take, hS2, List.length_map, Block.opTrace_length, hlen1]
      omega
    have hπ2 : tRem (WfC (nsCen shield3bOutJointGeo.later)) (hdrC G kJ key root trial ++ S2) = some 0 := by
      rw [hS2]
      exact ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H _ (some kJ) (fun _ => 0) _ child _ hcR
        (by rw [hc0]; exact hokS)
    have ht1 : tRem (WfC (nsCen shield3bOutJointGeo.later)) (hdrC G kJ key root trial ++ S2.take 1) = some 0 := by
      rw [hs2t]
      exact ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H _ (some kJ) (fun _ => 0) _ child _ hcR
        (by rw [hc0]; exact stpOK_left _ 0 [Link.Stp.ab (ascii "joint-classifier-fold-target") (fpB [tgt])] _ hokS)
    have he3 : hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * sJ.checks)
        = (hdrC G kJ key root trial ++ S2) ++ (opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens))).map
          (keyE (some kJ) (fun _ => 0)) := by
      rw [hhe, htbt]
    have ht3 : tRem (WfC (nsCen shield3bOutJointGeo.later)) (hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1
        ++ TB.take (1 + 2 * sJ.checks)) = some 0 := by
      rw [he3]
      exact ZK60.Lib.SegmentRun.JTowerSound.LaterRd.tRem_keyed H _ (some kJ) (fun _ => 0) _ fv.t3 _ hπ2
        (stpOK_left _ _ _ _ hok3')
    have hins : (TB.take (1 + 2 * sJ.checks)).length = 1 + 2 * sJ.checks := by
      rw [List.length_take, hTB, List.length_map, Block.opTrace_length, Link.stpsOps_append, List.length_append,
        hlenT]
      omega
    have hF3 : TB.take (1 + 2 * sJ.checks) ++ TB.drop (1 + 2 * sJ.checks)
        = (opTrace H fv.t3 (Link.stpsOps (t3StpsC r2.2.1 gens ++ batStpsC (1 + 2 * sJ.checks)))).map
          (keyE (some kJ) (fun _ => 0)) := by
      rw [List.take_append_drop, hTB]
    have hlen3 : (hdrC G kJ key root trial ++ S2.take 1 ++ S2.drop 1 ++ TB.take (1 + 2 * sJ.checks)).length
        = a3FC := by
      rw [he3, List.length_append, List.length_append, hcl, hS2, List.length_map, List.length_map,
        Block.opTrace_length, Block.opTrace_length, hlen1, hlenT, hrl]
      unfold a3FC
      omega
    have hX := SBHrC.fL_readAll_JC (U := U) (hbij := hbij) (s := sJ) (hn := hn) (hnQ := hnQ) (mw := sJ.maskWords)
      (e := e) (kr := sJ.rowVars) (B := B) (wT := wT) (W := WfC (nsCen shield3bOutJointGeo.later)) (a₁ := 8)
      (a₂ := 9) (kk := some kJ) (xOf := id) (datB := datB) (uB := uB) (gYP := gYP) (H := H) (fun _ => 0) ms rs w2 hrl
      (hdrC G kJ key root trial ++ S2.take 1) (S2.drop 1) (TB.take (1 + 2 * sJ.checks))
      (TB.drop (1 + 2 * sJ.checks)) ((K2 ++ (K3 ++ (KB ++ []))).take 4) hhd9 (by norm_num) ht1 ht3 child hc0 tgt
      (hE.trans hS2) hokS fv.t3 fv.t3.counter rfl r2.2.1 gens hF3 hok3' hins hgl
    rw [htake, ← hlen3, hX]
    rw [et5', ← hgs, hlab, emb, etw, et2, et1, eT', er, em0, ew2]
    rfl
  · -- hcx
    show childXH 8 (WfC (nsCen shield3bOutJointGeo.later)) ((pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take 9) = some fv.xθ
    have h8 : ((pre ++ (K2 ++ (K3 ++ (KB ++ [])))).take 9).take 8 = hdrC G kJ key root trial := by
      rw [List.take_take, Nat.min_eq_left (by norm_num), hτ8]
    rw [childXH_some 8 _ _ (by rw [h8]; exact hcR), h8, exθ]
  · -- hτC
    rw [hhd, List.append_nil]
    exact hτ
  · -- hgd
    rw [hhd]
    exact hgdC G kJ hLJ hL20 hL64 hfitC (auLeaf lo.oc) tags (attachmentCfg kJ nttLog) nL P2 b (outer, root, wc, fr)
      (trial, child, ws) key hk tail terminal hRb hacc _

end Facts

/-! ## Non-vacuity -/

/-- The component's non-vacuity: `SBCc`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBCc.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBCc.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBLc
