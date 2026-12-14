/-
Profile J (`w16b6j-dev-v1`), the extraction term's zero-padding event (finding 14, J-native route; finding 15): **the
zero event is charged to the run's own IN-C windows, at no extra cost.**

`ZeroCovJ.jzInSCover` puts the zero event in the SAME three events as the J7 lane's IN-C slots + define cover
(`StgClJ.cbInSd_coverC`): IN-C's slots + define window event `EvStSDJ`, its LogUp window event `EvStLkJ`, or IN-C's
opening failure. So no window instance of its own is needed: strengthening the stage relation the bundle is built at
(`d.InSat`) by the zero condition keeps every window, event and side event of the 187-window chain, and the zero event's
cost is `0`.

* **`ZeroInJ`**: the decoded input data row vanishes off the token positions, read from a transcript LOG `lg` at the
  statement's input root (`JEpLinkU.jZero` at `jOps … lg s`, written at `epxOps (N := 2^11)` as `jzInSCover`'s word);
* `zeroInJ_ret`: at the window prover `Ap.bind (ret ∘ f)` it is the run prover's;
* **`cbInSd_coverZ`**: the J7 lane's cover shape (`cbInSd_coverC`'s premises, conclusion and window), with the refused
  stage relation replaced by `¬ ZeroInJ` at the window log; the census (finding 15) and the closeness `CloseInJ` are the
  cover's own premises, the opening failure lands in the same side event `CBOpen.CbInX`;
* **`hcInSd_clZ`**: two such covers (refused stage relation; refused zero condition) are the bundle's `hcInSd` at
  `InSatZ G := (InSat G ∧ Z G) ∨ ¬ Cl G` (`StgClJ.hcInSd_cl`'s form, one more conjunct);
* **`relZ_cl`**: the weakened relation and closeness give the stage relation AND the zero condition; with
  `StgClJ.prH_split_cl` the whole extraction term is the closed chain's bound plus the far case.

Named premises of `cbInSd_coverZ`: `cbInSd_coverC`'s, the refused stage relation replaced by the refused zero condition.
None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the zero condition's word premise holds at `(0, 128)` and fails at `(0, 0)`
(`ZeroDoomJ.jz_word_off`, `jz_word_on`); failure fixture `fx_z_fail`: the zero conjunct is load-bearing (at `Z = False`,
`Cl = True` the weakened relation fails while `InSat ∨ ¬ Cl` holds). No probability bound here (the split is
`StgClJ.prH_split_cl`'s, whose fixtures are there).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.StgClJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.ZeroCovJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroClJ

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins runF ChainEncF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt (stepsF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStSDWin EvStLkJ EvStSDJ stSDPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stDef_ws stDef_wk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (CbInX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (cbIn_hok cbX_ret)
open ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ (CloseInJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroCovJ (jzInSCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroDoomJ (jz_word_off jz_word_on)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open scoped ENNReal

/-! ## 1. The zero condition on a log -/

section Term

variable (Hdr : Type) (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (s : ClsStmt Hdr)

/-- **IN-C'S ZERO PADDING ON A LOG**: the input data row decoded (radius `768`) from the openings the checked extractor
finds in `lg` at `s.inRoot` is `0` at every word that is not a token position. `JEpLinkU.jZero` at `jOps … lg s`. -/
def ZeroInJ (lg : List (QB L × Dig)) : Prop :=
  ∀ (k : Fin 1) (i : Fin (2 ^ 8)), (¬ ∃ t, shdP_epPos t = (k, i)) →
    ((shdP_cin Hdr tag).decodeIn
      (epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s) 768).1
        ((shdP_cin Hdr tag).place k) i = 0

/-- **At the window prover `Ap.bind (ret ∘ f)` the zero condition is the run prover's** (equal logs). -/
theorem zeroInJ_ret {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (G : QB L → Dig) :
    ZeroInJ Hdr tag L h64 key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G)
      ↔ ZeroInJ Hdr tag L h64 key domain hs hL s (Ap.runLog G).2 := by
  have h : wLog (Ap.bind (fun a => OC.ret (f a))) G = (Ap.runLog G).2 := cbRet_log Ap f G
  rw [h]

/-- A refused zero condition names a non-zero word past the tokens. -/
theorem zeroInJ_word {lg : List (QB L × Dig)} (h : ¬ ZeroInJ Hdr tag L h64 key domain hs hL s lg) :
    ∃ (k : Fin 1) (i : Fin (2 ^ 8)), (¬ ∃ t, shdP_epPos t = (k, i)) ∧
      ((shdP_cin Hdr tag).decodeIn
        (epxOps (Hdr := Hdr) tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s) 768).1
          ((shdP_cin Hdr tag).place k) i ≠ 0 := by
  by_contra hn
  apply h
  intro k i hk
  by_contra hz
  exact hn ⟨k, i, hk, hz⟩

end Term

/-! ## 2. The zero cover in the bundle's shape -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

/-- **THE ZERO COVER, CLOSENESS PER ORACLE** (`StgClJ.cbInSd_coverC`'s shape with the refused stage relation replaced by
the refused zero condition): on an accepted run with a true census and IN-C's input close at the window log, a non-zero
decoded word past the tokens and no IN-C LogUp event give IN-C's slots + define window event or the side event
`CbInX`. -/
theorem cbInSd_coverZ (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L) (hL64 : L < 2 ^ 64) (U : K)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (tag : MTag) (h64 : 64 ≤ L)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPV : Rp.inp.Valid) (P0 : Block.BlockParams) (Vi : IncV)
    (p : RtPart) (cx0 : IncCtx) (epRoot : Dig) (Vo : OutcV)
    (Epad : Fin Rp.inp.V → (Fin 12 → Bool) → GF)
    (hE : ∀ (j : Fin Rp.inp.V) (i : shieldS0.Wid), Epad j (msbBits 12 i.val) = (Rp.inp.emb j i : GF))
    (n0 rA rH S : ℕ) (hrA : rA = 41)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K)
    (E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (l : ℕ) (segs : (QB L → Dig) → List (List UInt8))
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo))
    (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (hhdr : Rt.hdr = clsHdrOf hw s)
    (hin : ∀ seg : JInSeg Vi p, Rt.inOps seg
      = stpsOps (ZK60.ProtocolClassify.rtPartStps (jIncPart p) (jIncData Vi cx0 seg.1)))
    (hm : incHeadDraws Vi.pub = 15)
    (hP : ∀ ch, StgSame P0 (Vi.bp (incCtx Vi.pub ch)))
    (hgt : ∀ ch, (Vi.bp (incCtx Vi.pub ch)).geom.slots.length = (Vi.bp (incCtx Vi.pub ch)).geom.terms.length)
    (hgeomS : ∀ ch k, k < (Vi.bp (incCtx Vi.pub ch)).geom.slots.length →
      1 ≤ (Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2
      ∧ 56 + 16 * ((Block.slotShape (Vi.bp (incCtx Vi.pub ch)) k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms (Vi.bp (incCtx Vi.pub ch)) k ≤ L)
    (hhost : ∀ ch k hist dr df, (Vi.bp (incCtx Vi.pub ch)).define k hist dr = .ok df →
      df.hosted = (stgHostIn k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (h3 : 3 < P0.geom.slots.length) (hd0 : 0 < P0.draws 0) (hd1 : 0 < P0.draws 1) (hd2 : 0 < P0.draws 2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hti : Vi.pub.tiLog = 12) (hvoc : Vi.pub.vocLog = 17) (htB : Vi.pub.tBits = 7) (hbIn : Vi.pub.bInLog = 19)
    (hGb : Vi.geo.bLogN = 14) (hlt : Vi.pub.lt ≤ ogStage.lc) (hlt12 : Vi.pub.lt = 12)
    (hlc : ∀ cx, 0 < (Vi.bp cx).logCols)
    (hbos : Vi.pub.bos < 2 ^ 63) (hkap : ∀ t, Vi.pub.kappa t < 2 ^ 63)
    (hns : Vi.pub.numSpecial = Rp.inp.ns) (hVV : Rp.inp.V = 131072)
    (hEmb : ∀ rEmb : List Fp2, rEmb.length = 12 → (∀ a ∈ rEmb, a.Canon) → ∀ v : Fin Rp.inp.V,
      ((Vi.pub.embFold rEmb).getD v Fp2.zero).toK U
        = mleAt (fun c => algebraMap GF K (Epad v c)) (fun c : Fin 12 => (rEmb.getD c Fp2.zero).toK U))
    (hvP : Vi.pub.v = Rp.inp.V) (hV : Rp.inp.V ≤ 2 ^ 17) (htok : Vi.pub.tokens = 128)
    (hcq : ∀ t : shieldS0.Tok, Vi.pub.ctlQ t.val = decide (ctlPos Rp.inp t = 1))
    (hbosP : Vi.pub.bos = Rp.inp.bos) (hTP : ∀ t : shieldS0.Tok, Vi.pub.isTemplate t.val = Rp.inp.isT t)
    (hkP : ∀ t : shieldS0.Tok, Vi.pub.kappa t.val = Rp.inp.kap t)
    (hep : Vi.pub.epLogN = 8) (hpow : 2 ^ clog2 Vi.pub.inEpWords = Vi.pub.inEpWords)
    (hlw8 : clog2 Vi.pub.inEpWords = 8)
    (hn0 : n0 ≤ Rt.hdr.length + 4 + 20) (eI : ℕ)
    (Rk : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {ι : Type} (st : ι → QB L)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none) (hk : Ks key)
    (off : Option Dig → UInt64) (hoff : off key = 0) (cIn : ℕ) (tl : List ℕ) (h64c : cIn + 1091 < 2 ^ 64)
    (hW : ∀ k, 0 < wRunJ cIn tl k) (hW64 : ∀ k, wRunJ cIn tl k ≤ 2 ^ 64)
    (s1 s2 emax : ℕ) (hs1 : s1 < Rt.hdr.length + 4 + (7 + 15)) (h2 : s2 ≤ Rt.hdr.length + 4 + (7 + 15))
    {W α β : Type} {Wd : Wins W ι (ItF Rk Ks L) (QB L) Dig α} (Ap : OC (QB L) Dig α) (f : α → β)
    (ops : β → List Op) (w : W) (mS : ℕ → ℕ)
    (hwd : IsStSDWin U Rk Ks st key hk domain hs hL off 0 (wRunJ cIn tl) P0 15 (Rt.hdr.length + 4) stgHostIn
      (sshΦIC U hbij tag h64 P0 Vi n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U)))
      sshDgI
      (stgFstIC U hbij tag h64 P0 (vdWin Vi) n0 (Rt.hdr.length + 4) 15 ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH
        S (jCsIOI U jcsEv xJ Rt.rootPos (endpointClaim tag L h64 key domain hs hL U))) s1 emax Wd Ap f ops w)
    (chs : α → List (ι × List (ItF Rk Ks L)))
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), Block.CoreCanon T.inSeg.1.core)
    (hopsA : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      segs G), ∃ rest : List Op, (∀ op ∈ rest, op.len ≤ L)
        ∧ ops ((Ap.bind (fun a => OC.ret (f a))).run G) = Rt.preOps mS T 0 ++ rest)
    (hsqA : ∀ G, sqN (ops ((Ap.bind (fun a => OC.ret (f a))).run G)) ≤ cIn + 822)
    (hlabA : ∀ G lb x, Op.absorb lb x ∈ ops ((Ap.bind (fun a => OC.ret (f a))).run G) → Rk lb = false) :
    ∀ G, CloseInJ Hdr tag L h64 key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G) →
      RunAcc E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs G →
      CensusOK E R (fun G => jBlockSteps (liftH G) J) (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)
        (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l segs U jcsEv
        (jcXW xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap E R segs) G →
      ¬ ZeroInJ Hdr tag L h64 key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G) →
      ¬ EvStLkJ U Rk key domain hs hL 0 (wRunJ cIn tl) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
        (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2
        (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ Rk Ks L st hinj hst) (stepsF Rk Ks L off (wRunJ cIn tl) hW hW64) Wd Ap chs w G
        ∨ CbInX U tag h64 key domain hs hL s Vi p epRoot Vo n0 rA rH S xJ E R JT J tags cfg fH l segs Rt
          (Ap.bind (fun a => OC.ret (f a))) ops G := by
  intro G hcl hacc hcen hz hnl
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  have hok : StpOK (fun c => wRunJ cIn tl (c + 0)) 0
      (opsStps (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := cbIn_hok cIn tl _ (hsqA G) h64c
  have hX := cbX_ret xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap f E R segs
  obtain ⟨k, i, hnt, hnz⟩ := zeroInJ_word Hdr tag L h64 key domain hs hL s hz
  rcases jzInSCover key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH S hrA xJ
    Rt hw s hhdr hin hm hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb
    hlt hlt12 hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk 0 (wRunJ cIn tl) 0 s1
    s2 (Nat.le_of_lt hs1) h2 (Ap.bind (fun a => OC.ret (f a))) ops mS T (hcanT G T) rest hrest hops hok (hlabA G)
    (Nat.zero_le _) k i hnt hnz with h | h | h
  · left
    unfold evWin
    exact stSDPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hU hL64 (by omega) hoff hP hgt hgeomS
      hhost (stDef_ws P0 15 (Rt.hdr.length + 4) _ _ _ s1 hs1) (stDef_wk P0 15 (Rt.hdr.length + 4) s1 hs1) hwd chs G h
  · exact absurd h hnl
  · right
    refine ⟨hacc, ?_, hcl, h⟩
    rw [hX]
    exact hcen

end InC

/-! ## 3. The bundle's `hcInSd` at the zero-strengthened stage relation, and the split -/

section Split

variable {Q D : Type}

/-- **TWO PER-ORACLE-CLOSENESS COVERS ARE THE BUNDLE'S `hcInSd` AT `InSatZ := (InSat ∧ Z) ∨ ¬ Cl`**: a refused
`InSatZ` carries the closeness and refuses the stage relation or the zero condition. -/
theorem hcInSd_clZ (Acc Cen InSat Z Lk Cl Ev Xw : (Q → D) → Prop)
    (h : ∀ G, Cl G → Acc G → Cen G → ¬ InSat G → ¬ Lk G → Ev G ∨ Xw G)
    (hz : ∀ G, Cl G → Acc G → Cen G → ¬ Z G → ¬ Lk G → Ev G ∨ Xw G) :
    ∀ G, Acc G → Cen G → ¬ ((InSat G ∧ Z G) ∨ ¬ Cl G) → ¬ Lk G → Ev G ∨ Xw G := by
  intro G ha hc hn hl
  have hcl : Cl G := not_not.mp (fun hcl => hn (Or.inr hcl))
  by_cases hi : InSat G
  · exact hz G hcl ha hc (fun hzG => hn (Or.inl ⟨hi, hzG⟩)) hl
  · exact h G hcl ha hc hi hl

/-- **THE WEAKENED RELATION AND CLOSENESS GIVE THE STAGE RELATION AND THE ZERO CONDITION.** -/
theorem relZ_cl (InSat Z Cl : (Q → D) → Prop) (G : Q → D) (h : (InSat G ∧ Z G) ∨ ¬ Cl G) (hc : Cl G) :
    InSat G ∧ Z G :=
  h.resolve_right (not_not.mpr hc)

end Split

section Rel

open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`JRelD` AT THE ZERO-STRENGTHENED WEAKENED RELATION AND CLOSENESS GIVE `JRelD` AND THE ZERO CONDITION.** -/
theorem jrelD_clZ {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat Z OutSat Cl : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (G : QB L → Dig)
    (h : JRelD U key domain hs hL E R B I BT JT l segs ev X bi (fun G => (InSat G ∧ Z G) ∨ ¬ Cl G) OutSat π ix G)
    (hc : Cl G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G ∧ Z G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hi, hz⟩ := relZ_cl InSat Z Cl G h2 hc
  exact ⟨⟨h1, hi, h3, h4, h5⟩, hz⟩

end Rel

/-! ## Non-vacuity -/

/-- **Failure fixture**: the zero conjunct is load-bearing: at `InSat = True`, `Z = False`, `Cl = True` the weakened
relation fails while `StgClJ`'s `InSat ∨ ¬ Cl` holds. -/
theorem fx_z_fail : ¬ ((True ∧ False) ∨ ¬ True) ∧ (True ∨ ¬ True) :=
  ⟨fun h => h.elim (fun h => h.2) (fun h => h trivial), Or.inl trivial⟩

/-- The component's non-vacuity (gate convention): the zero condition's word premise holds at `(0, 128)` and fails at
`(0, 0)`; the zero conjunct's failure fixture. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Fin 1 × Fin (2 ^ 8)
  premises w := ¬ ∃ t, shdP_epPos t = w
  honestAccepts _ := (∃ t, shdP_epPos t = ((⟨0, by omega⟩ : Fin 1), (⟨0, by norm_num⟩ : Fin (2 ^ 8))))
    ∧ (¬ ((True ∧ False) ∨ ¬ True) ∧ (True ∨ ¬ True))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(⟨0, by omega⟩, ⟨128, by norm_num⟩), jz_word_off, jz_word_on, fx_z_fail⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.ZeroClJ
