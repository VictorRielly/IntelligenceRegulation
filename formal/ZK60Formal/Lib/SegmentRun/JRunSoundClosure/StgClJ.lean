/-
J7 instance (D108): **IN-C's input closeness as a per-oracle premise.** `CBStg.cbInSd_cover` takes
`hcl : ∀ G, CloseIn …` at the window prover's log; no adversary meets it for every oracle, so the premise is
unsatisfiable as stated. Here it is restated per oracle, and the mass of `Pr[accept ∧ ¬ CloseIn]` is moved out of the
run bound into one separate term (the reduction lane's extraction term).

* **`CloseInJ`**: IN-C's input commitment is close (radius `768`) inside the columns the checked extractor opens,
  read from a transcript LOG `lg` at the statement's input root: the exact term of `cbInSd_cover`'s `hcl` and of
  `CBOpen.CbInX`'s third conjunct.
* **`closeInJ_ret`**: at the window prover `Ap.bind (ret ∘ f)` it is the same as at the run prover `Ap`.
* **`cbInSd_coverC`**: `cbInSd_cover` with `CloseInJ … (wLog (Ap.bind (ret ∘ f)) G) →` per oracle in place of `hcl`.
* **`hcInSd_cl`**: a cover of that form is the bundle's `hcInSd` at the weakened stage relation
  `InSat' G := InSat G ∨ ¬ Cl G` (no twin of the closure chain needed).
* **`jrelD_cl`**: `JRelD` at `InSat'` and `Cl` give `JRelD` at `InSat`; **`prH_split_cl`**:
  `Pr[acc ∧ ¬ Rel] ≤ Pr[acc ∧ ¬ Rel'] + Pr[acc ∧ ¬ Cl]` whenever `Rel' ∧ Cl → Rel`.

Named premises: those of `cbInSd_cover`, minus `hcl`. None carries a conclusion.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `prH_split_cl` at `RelInst`'s fixture (`Rel = Rel' = fxRelR`,
`Cl = True`): the bad event has a member at `RunFS.tfH` (`RelInst.fxRel_member`) and the evaluated bound is
`19/64 + 0 < 1`. Failure fixture `fx_cl_fail`: `jrelD_cl`'s closeness premise is load-bearing (at `Cl = False` the
weakened stage relation holds while the original is `False`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.CBStg
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStL (IsStLkWin IsStSDWin EvStLkJ EvStSDJ stLkPlug_ev stSDPlug_ev)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStJ (stDef_ws stDef_wk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (stInSDCover)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (wRunJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBIO (jcXW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBKind (cbRet_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBOpen (CbInX)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStg (cbIn_hok cbX_ret)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open scoped ENNReal

/-! ## 1. The closeness term -/

section Term

variable (Hdr : Type) (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (s : ClsStmt Hdr)

/-- **IN-C'S INPUT CLOSENESS ON A LOG**: on all but at most `768` columns, all of them columns whose opening the
checked extractor `epxOps` finds in `lg` at `s.inRoot`, every row of the extracted matrix `exU` agrees with a word of
IN-C's input code. The term of `CBStg.cbInSd_cover`'s `hcl` and `CBOpen.CbInX`'s third conjunct. -/
def CloseInJ (lg : List (QB L × Dig)) : Prop :=
  let C := shdP_cin Hdr tag
  let eo := epxOps tag L h64 key domain hs hL abRdIn 11 6 (N := 2 ^ 11) lg s
  CloseIn (LinearMap.range (encLin (Q := C.Q) C.pts C.form)) 768 (exX eo) (exU eo)

/-- **At the window prover `Ap.bind (ret ∘ f)` the closeness is the run prover's** (equal logs). -/
theorem closeInJ_ret {α β : Type} (Ap : OC (QB L) Dig α) (f : α → β) (G : QB L → Dig) :
    CloseInJ Hdr tag L h64 key domain hs hL s (wLog (Ap.bind (fun a => OC.ret (f a))) G)
      ↔ CloseInJ Hdr tag L h64 key domain hs hL s (Ap.runLog G).2 := by
  have h : wLog (Ap.bind (fun a => OC.ret (f a))) G = (Ap.runLog G).2 := cbRet_log Ap f G
  rw [h]

end Term

/-! ## 2. IN-C's slots + define window's cover with closeness per oracle -/

section InC

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type} {Hdr : Type}

local notation "CinJu" tag => epTokenCommit (St := ClsStmt Hdr) 6 1 shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag

/-- **`hcInSd` UNDER THE RUN RULE, CLOSENESS PER ORACLE**: `CBStg.cbInSd_cover` with its unsatisfiable
`hcl : ∀ G, CloseIn …` replaced by the premise `CloseInJ … (wLog (Ap.bind (ret ∘ f)) G)` at each oracle `G`. -/
theorem cbInSd_coverC (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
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
      ¬ jcsInRel Rp (Exec.Block.Join.W16.piB K) jcsPix0
        (fun G t => ((CinJu tag).decodeIn
          (fun j => epxAt tag L h64 key domain hs hL abRdIn 11 6 s.inRoot
            (wLog (Ap.bind (fun a => OC.ret (f a))) G) j.val) 768).1
          ((CinJu tag).place (shdP_epPos t).1) (shdP_epPos t).2)
        (jcXr xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) (wLog (Ap.bind (fun a => OC.ret (f a)))) E R
          segs) G →
      ¬ EvStLkJ U Rk key domain hs hL 0 (wRunJ cIn tl) (fun ch => Vi.bp (incCtx Vi.pub ch)) 15 (Rt.hdr.length + 4)
        (fun _ => (Fp2.zero, Fp2.zero, Fp2.zero)) eI
        (jcsi_ΛI U tag h64 Rp.inp Vi.pub Epad (Rt.hdr.length + 4) xJ Rt.rootPos) s2
        (Ap.bind (fun a => OC.ret (f a))) ops G →
      evWin (forestJ Rk Ks L st hinj hst) (stepsF Rk Ks L off (wRunJ cIn tl) hW hW64) Wd Ap chs w G
        ∨ CbInX U tag h64 key domain hs hL s Vi p epRoot Vo n0 rA rH S xJ E R JT J tags cfg fH l segs Rt
          (Ap.bind (fun a => OC.ret (f a))) ops G := by
  intro G hcl hacc hcen hnot hnl
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨rest, hrest, hops⟩ := hopsA G T
  have hok : StpOK (fun c => wRunJ cIn tl (c + 0)) 0
      (opsStps (ops ((Ap.bind (fun a => OC.ret (f a))).run G))) := cbIn_hok cIn tl _ (hsqA G) h64c
  have hX := cbX_ret xJ (Exec.Block.absOfC (chainEncB key domain hs L hL)) Ap f E R segs
  rcases stInSDCover key domain hs hL hL20 U hbij hU tag h64 Rp hPV P0 Vi p cx0 epRoot Vo Epad hE n0 rA rH S hrA xJ
    Rt hw s hhdr hin hm hP hgt (fun ch k hk' => (hgeomS ch k hk').1) h3 hd0 hd1 hd2 hN hN64 hti hvoc htB hbIn hGb
    hlt hlt12 hlc hbos hkap hns hVV hEmb hvP hV htok hcq hbosP hTP hkP hep hpow hlw8 hn0 eI Rk 0 (wRunJ cIn tl) s1
    s2 (Nat.le_of_lt hs1) h2 (Ap.bind (fun a => OC.ret (f a))) ops mS T (hcanT G T) rest hrest hops hok (hlabA G)
    hcl hnot hnl with h | h
  · left
    unfold evWin
    exact stSDPlug_ev (hinj := hinj) (hst := hst) (hW := hW) (hW64 := hW64) hU hL64 (by omega) hoff hP hgt hgeomS
      hhost (stDef_ws P0 15 (Rt.hdr.length + 4) _ _ _ s1 hs1) (stDef_wk P0 15 (Rt.hdr.length + 4) s1 hs1) hwd chs G h
  · right
    refine ⟨hacc, ?_, hcl, h⟩
    rw [hX]
    exact hcen

end InC

/-! ## 3. The bundle's `hcInSd` at the weakened stage relation, and the split -/

section Split

variable {Q D : Type}

/-- **A PER-ORACLE-CLOSENESS COVER IS THE BUNDLE'S `hcInSd` AT `InSat' := InSat ∨ ¬ Cl`**: a refused `InSat'` carries
the closeness. -/
theorem hcInSd_cl (Acc Cen InSat Lk Cl Ev Xw : (Q → D) → Prop)
    (h : ∀ G, Cl G → Acc G → Cen G → ¬ InSat G → ¬ Lk G → Ev G ∨ Xw G) :
    ∀ G, Acc G → Cen G → ¬ (InSat G ∨ ¬ Cl G) → ¬ Lk G → Ev G ∨ Xw G := by
  intro G ha hc hn hl
  exact h G (not_not.mp (fun hcl => hn (Or.inr hcl))) ha hc (fun hi => hn (Or.inl hi)) hl

variable [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **THE SPLIT**: if `Rel'` and `Cl` give `Rel`, then `Pr[acc ∧ ¬ Rel] ≤ Pr[acc ∧ ¬ Rel'] + Pr[acc ∧ ¬ Cl]`, at any
bounds of the two parts. -/
theorem prH_split_cl (Acc Rel Rel' Cl : (Q → D) → Prop) (hR : ∀ G, Rel' G → Cl G → Rel G) (a b : ℝ≥0∞)
    (ha : prH (fun G => Acc G ∧ ¬ Rel' G) ≤ a) (hb : prH (fun G => Acc G ∧ ¬ Cl G) ≤ b) :
    prH (fun G => Acc G ∧ ¬ Rel G) ≤ a + b := by
  refine le_trans (prH_mono (B := fun G => (Acc G ∧ ¬ Rel' G) ∨ (Acc G ∧ ¬ Cl G)) ?_)
    ((prH_or_le _ _).trans (add_le_add ha hb))
  intro G ⟨hA, hn⟩
  by_cases hc : Cl G
  · exact Or.inl ⟨hA, fun hr => hn (hR G hr hc)⟩
  · exact Or.inr ⟨hA, hc⟩

end Split

section Rel

open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JRelD)

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`JRelD` AT THE WEAKENED STAGE RELATION AND CLOSENESS GIVE `JRelD`** (the relation reads `InSat` only as its
second conjunct). -/
theorem jrelD_cl {Sg : Sig} (U : K) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
    (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
    (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (InSat OutSat Cl : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (G : QB L → Dig)
    (h : JRelD U key domain hs hL E R B I BT JT l segs ev X bi (fun G => InSat G ∨ ¬ Cl G) OutSat π ix G)
    (hc : Cl G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2.resolve_right (not_not.mpr hc), h3, h4, h5⟩

end Rel

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (tfH tfE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (fxRelR fxRel fxRel_member)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (fx_bound_lt_one)

private theorem prH_true_not_true :
    prH (fun _ : Bool ⊕ (Fin 64 × Bool) → Fin 64 => True ∧ ¬ True) ≤ 0 := by
  refine le_of_eq ?_
  unfold prH
  simp

/-- **`prH_split_cl` at `RelInst`'s fixture** (`Rel = Rel' = fxRelR`, `Cl = True`): bounded by the evaluated
`19/64 + 0`. -/
theorem fxSplit :
    prH (fun H => True ∧ ¬ fxRelR H)
      ≤ (((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64)) + 0 :=
  prH_split_cl (fun _ => True) fxRelR fxRelR (fun _ => True) (fun _ h _ => h) _ _ fxRel prH_true_not_true

theorem fx_split_lt_one :
    (((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64)) + 0 < 1 := by
  rw [add_zero]
  exact fx_bound_lt_one

/-- **Failure fixture**: the closeness premise of `jrelD_cl` / `prH_split_cl` is load-bearing: at `Cl = False` the
weakened relation `False ∨ ¬ False` holds while `False` does not. -/
theorem fx_cl_fail : ((False ∨ ¬ False) ∧ ¬ False) ∧ ¬ (False : Prop) :=
  ⟨⟨Or.inr not_false, not_false⟩, not_false⟩

/-- The component's non-vacuity (gate convention): the split at `RelInst`'s fixture, whose bad event has a member at
`RunFS.tfH` with evaluated bound `19/64 + 0 < 1`; and the weakened relation's failure fixture. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := prH (fun H => True ∧ ¬ fxRelR H)
      ≤ (((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64)) + 0
  honestAccepts H := (True ∧ ¬ fxRelR H)
    ∧ (((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64)) + 0 < 1
    ∧ (((False ∨ ¬ False) ∧ ¬ False) ∧ ¬ (False : Prop))

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, fxSplit, fxRel_member, fx_split_lt_one, fx_cl_fail⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.StgClJ
