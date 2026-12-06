/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (4), piece (g): **discharging `hbat`
of `FirstCtAsm.hcFirst_jB`** via `FirstCtCarry.batCt_carry` on `LaterChainA.batChain_JVA` (at the unified `Vw2A` W2
table).

What is proved:
* **`hu_run`**, **`hru_cov`**: the `J.uB` twin of `FirstCtDat.hdat_run` / `FirstCtMsg.hrd_cov` (from the second
  projection of the same `JFamEq` stability premise `FirstCtPl.hfam_jB`);
* **`bindPre_forest`**: when the bind window's forest heads start with the block+bind run
  `nHeads key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))` (at a root matching `(P.key, startMsg domain)`), the first
  `i0J pr o + P.wT` entries of the forest reading equal the keyed executable trace (`FirstCtHp.cChain_forest`,
  `runSteps_nest`);
* **`childX_bind_eq_nest`**: because both the forest bind reading `τB` and the nest chain prefix
  `(jXC).take (n1J pr P o + 1)` share the prefix of length `i0J pr o + P.wT` on which the bind reader `cRd J.R₁ W`
  already completes its one round (`BindRdJ.cRd_sqOnly`), `FirstCtCx.childX_prefix` gives
  `J.childX τB = J.childX ((jXC).take (n1J pr P o + 1))` and `τB.take (i0J pr o) = (jXC).take (i0J pr o)` (for ANY
  trailing heads `rB` on the bind window);
* **`hbat_jB`**: instantiates `FirstCtCarry.batCt_carry` at J's first rung `jJW` (`LaterChainA.batChain_JVA` at
  `Rl := R0` from `FirstCtSt.runF_log_proj`, so `P' = P` and `hy` is `rfl`!), discharging `hbat` off `EvFirstAH` and
  `XwF`'s guess/collision events.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtAsm
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtCx
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterChainA

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtBat

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.Exec.Link (merkleEncV)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockCfg NIt NItB nestEncB firstBlock decodeTower
  firstOpeningProfile)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JHonest.BlockSources (mapShieldClaims shieldA)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJ jfJL layX)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (firstVJ)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ chains_in_cut)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtDat (cutL_cutAt cutL_prefix)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCarry (batCt_carry)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtCx (childX_prefix)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtHp (cChain_forest)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSt (runF_log_proj)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtPl (hqr_chs hfam_jB hrd_jB)
open ZK60.Lib.SegmentRun.JTowerSound.BindRdJ (cRd_sqOnly blkPre_J)
open ZK60.Lib.SegmentRun.JTowerSound.LaterChainA (batChain_JVA)

/-! ## 1. `J.uB` agreement on the cut (second projection of `FirstCtDat.hdat_run`) -/

section UCut

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable {F μ ν Qc M₁ M₂ Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]
variable (J : JFirst F μ ν Qc M₁ M₂ Sx (QB L))

/-- **The U-row on the cut agrees with the U-row on the run's log** (`Prod.snd` companion of `FirstCtDat.hdat_run`). -/
theorem hu_run {γ : Type} (A : OC (QB L) Dig γ) (iP iA : ℕ) (lbl : List UInt8) (H : QB L → Dig)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (A.runLog H).2) (m : List UInt8)
    (cp ca cr : ι) {τp τa τr : List (ItF R Ks L × Dig)} {qsp qsa qsr : List (QB L)}
    (hp : ((forestJ R Ks L st hinj hst).toEnc cp).Chain H τp qsp)
    (ha : ((forestJ R Ks L st hinj hst).toEnc ca).Chain H τa qsa)
    (hr : ((forestJ R Ks L st hinj hst).toEnc cr).Chain H τr qsr)
    (hqp : ∀ y ∈ qsp, y ∈ (A.runLog H).2.map Prod.fst) (hqa : ∀ y ∈ qsa, y ∈ (A.runLog H).2.map Prod.fst)
    (hqr : ∀ y ∈ qsr, y ∈ (A.runLog H).2.map Prod.fst)
    (hiP : absAtR (τp.map (toTE (toTFK R Ks L off))) iP
      = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD H τa))
    (hiA : absAtR (τa.map (toTE (toTFK R Ks L off))) iA
      = some (((forestJ R Ks L st hinj hst).toEnc cr).lastD H τr))
    (hm : digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD H τp))
    (S : Steps (ItF R Ks L)) (s : ℕ)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc cr) (toTFK R Ks L off) S s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))))
    (hl : s ≤ τr.length) :
    J.uB (cutL A lbl (A.runLog H).2 m) (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁))
      = J.uB (A.runLog H).2 (J.xOf₁ ((τr.map (toTE (toTFK R Ks L off))).take J.a₁)) := by
  have hL := OC.runLog_answer H A
  obtain ⟨-, -, h3⟩ := chains_in_cut R Ks off st hinj hst H hL hng lbl iP iA cp ca cr hp ha hr hqp hqa hqr hiP hiA
  rw [← cutL_cutAt A lbl H m _ hm] at h3
  have hfr : JFam (toTFK R Ks L off) S τr (τr.map (toTE (toTFK R Ks L off))) :=
    Or.inl ⟨τr.length, by rw [← List.length_map (f := toTE (toTFK R Ks L off)), List.take_length]⟩
  exact congrArg Prod.snd (hfam H _ _ τr qsr hr hl h3 (cutL_prefix A lbl H m _ hm) hL _ hfr)

variable (W' : UInt64 → ℕ) (hW : ∀ k, 0 < W' k) (hW64 : ∀ k, W' k ≤ 2 ^ 64)

/-- **Run-log cover form of `hu_run`** (companion of `FirstCtMsg.hrd_cov`). -/
theorem hru_cov {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT : ℕ) (lbl : List UInt8)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst)
      ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2)
    (hqr : ∀ y ∈ ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).start
        :: OC.queries G (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainOCFrom
          (G ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).start) []
          ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)),
      y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map Prod.fst)
    (S : Steps (ItF R Ks L)) (s : ℕ)
    (hfam : JFamEq ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)) (toTFK R Ks L off) S s
      (fun P Lr => (J.datB P (J.xOf₁ (Lr.take J.a₁)), J.uB P (J.xOf₁ (Lr.take J.a₁)))))
    (hl : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items).length)
    (hpl : ∀ m, ctMsg lbl (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
        = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        ((forestJ R Ks L st hinj hst).toEnc cp).Chain G τp qsp
        ∧ ((forestJ R Ks L st hinj hst).toEnc ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map
            Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2.map
            Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some (((forestJ R Ks L st hinj hst).toEnc ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA
          = some (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).lastD G
            (((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
              ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)))
        ∧ digOf? m = some (((forestJ R Ks L st hinj hst).toEnc cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f) :
    ∀ m, ctMsg lbl (((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map (toTE (toTFK R Ks L off))).take aT)
        = some m →
      J.uB (cutL (runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs) lbl
          ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2 m)
          (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map
              (toTE (toTFK R Ks L off))).take J.a₁))
        = J.uB ((runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W' hW hW64) Ar chs).runLog G).2
          (J.xOf₁ (((((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)).map
              (toTE (toTFK R Ks L off))).take J.a₁)) := by
  intro m hm0
  obtain ⟨cp, ca, τp, τa, qsp, qsa, hp, ha, hqp, hqa, hiP, hiA, hm, -, -⟩ := hpl m hm0
  have hr := ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chain_chainFrom G
    ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items) [] _ ChainEnc.Chain.nil
  have hlen := ((forestJ R Ks L st hinj hst).toEnc (Wd.root wB)).chainFrom_length G []
    ((Wd.heads wB (Ar.run G)).flatMap (stepsF R Ks L off W' hW hW64).items)
  rw [List.length_nil, zero_add] at hlen
  exact hu_run R Ks off st hinj hst J _ iP iA lbl G hng m cp ca (Wd.root wB) hp ha hr hqp hqa hqr hiP hiA hm S s hfam
    (by rw [hlen]; exact hl)

end UCut

/-! ## 2. Bind-reading vs nest-chain agreement through `i0J + wT` -/

section BindNest

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (L : ℕ) (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd) (n : ℕ)

local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

include hs in
/-- **The forest bind reading starts with the keyed block+bind trace** whenever the bind window's forest heads begin
with `nHeads P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))` at the block root. -/
theorem bindPre_forest (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩))
    (hF : List (ItF R Ks L)) (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    ((((forestJ R Ks L st hinj hst).toEnc c).chainFrom G [] (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map
        (toTE (toTFK R Ks L off))).take (i0J pr o + P.wT)
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) := by
  have hblen : ((nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).flatMap
      (stepsK R L off W hW hW64).items).length = i0J pr o + P.wT := by
    rw [len_nHeads R L off W hW hW64 _ 0 _ h1ok h1fit, len_ops_bind]
  obtain ⟨-, hb2⟩ := runSteps_nest R L off W hW hW64 P.key domain hs hL G
    (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) (Tr.newKeyed (liftH G) domain P.key) P.key 0 [] rfl rfl
    h1ok h1fit (newKeyed_nest R L P.key domain hs hL G)
  rw [List.length_nil, List.drop_zero] at hb2
  rw [cChain_forest R Ks L off st hinj hst P.key domain hL W hW hW64 hs c hc G hF, hFv]
  unfold cChain
  rw [← List.map_take, chainTake_pre (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G _ rB _
    (le_of_eq hblen.symm), List.take_of_length_le (by rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add,
      hblen])]
  exact hb2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (mw e kr B : ℕ)
  (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)

/-- **THE BIND WINDOW AND NEST CHAIN AGREE ON `childX` AND ON THE FIRST `i0J` ENTRIES** (via `FirstCtCx.childX_prefix`
and `BindRdJ.cRd_sqOnly`), regardless of any trailing heads `rB` on the bind window. -/
theorem childX_bind_eq_nest
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ P.G.a.codeLog)) (Fin (P.G.a.width + P.G.a.pads)) (Fin P.wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ P.G.a.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (c : ι) (hc : st c = (P.key, ⟨startMsg domain, hL⟩))
    (hF : List (ItF R Ks L)) (rB : List (NItB R L))
    (hFv : hF.map Subtype.val = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    let J := jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) (n1J pr P o + 1) kk xOf datB uB gYP
    let τB := (((forestJ R Ks L st hinj hst).toEnc c).chainFrom G []
      (hF.flatMap (stepsF R Ks L off W hW hW64).items)).map (toTE (toTFK R Ks L off))
    J.childX τB = J.childX ((jXC).take (n1J pr P o + 1))
      ∧ τB.take (i0J pr o) = (jXC).take (i0J pr o) := by
  intro J τB
  have hpreB : τB.take (i0J pr o + P.wT)
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) :=
    bindPre_forest R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o c hc hF rB hFv h1ok h1fit
  have hpreN : (jXC).take (i0J pr o + P.wT)
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) :=
    blkPre_J R L off W hW hW64 domain hs hL G pr P o n hl hok h1ok h1fit
  have hpreEq : τB.take (i0J pr o + P.wT) = (jXC).take (i0J pr o + P.wT) := hpreB.trans hpreN.symm
  have htkEq : τB.take (i0J pr o) = (jXC).take (i0J pr o) := by
    calc τB.take (i0J pr o) = (τB.take (i0J pr o + P.wT)).take (i0J pr o) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
      _ = ((jXC).take (i0J pr o + P.wT)).take (i0J pr o) := by rw [hpreEq]
      _ = (jXC).take (i0J pr o) := by rw [List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨?_, htkEq⟩
  -- prove `cRd J.R₁ W ((τB.take (i0J + wT)).drop i0J)` completes its 1 round
  set T1 := runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) with hT1
  set ds := (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map Prod.snd with hds
  have eA : ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])
      = (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  obtain ⟨hWw, hw0, -⟩ := stpOK_right _ 0 _ _ h1ok'
  have hc1 : T1.counter = 0 + UInt64.ofNat (Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
    rw [hT1, runOps_counter]
    exact Link.opsCtr_stpsOps 0 _
  have hWT : W (T1.counter + off P.key) = P.wT := by rw [hc1]; exact hWw
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, opTrace_length, len_ops_bind1]
  have hpreSplit : τB.take (i0J pr o + P.wT)
      = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
          (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)
        ++ (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off) := by
    rw [hpreB, ops_bind_split, opTrace_append, List.map_append]
  have hlenPre : (τB.take (i0J pr o + P.wT)).length = i0J pr o + P.wT := by
    rw [hpreSplit, List.length_append, hA, List.length_map, opTrace_length, List.length_replicate]
  have hdropPre : (τB.take (i0J pr o + P.wT)).drop (i0J pr o)
      = (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off) ++ [] := by
    rw [hpreSplit, List.drop_left' hA, List.append_nil]
  have hcrd : cRd J.R₁ W ((τB.take (i0J pr o + P.wT)).drop (i0J pr o)) = some ([([], ds)], none, []) := by
    rw [hdropPre]
    exact cRd_sqOnly (liftH G) J.R₁ W P.key off T1 P.wT [] rfl rfl rfl hw0 hWT
  have hle : i0J pr o + P.wT ≤ n1J pr P o + 1 := by unfold n1J; omega
  have hcxB : J.childX τB = J.childX (τB.take (i0J pr o + P.wT)) :=
    childX_prefix J (List.take_prefix _ τB) (by show i0J pr o ≤ _; omega) hcrd (by show 1 ≤ 1; omega)
  have hpreSubN : (jXC).take (i0J pr o + P.wT) <+: (jXC).take (n1J pr P o + 1) := by
    rw [show (jXC).take (i0J pr o + P.wT) = ((jXC).take (n1J pr P o + 1)).take (i0J pr o + P.wT) by
      rw [List.take_take, Nat.min_eq_left hle]]
    exact List.take_prefix _ _
  have hcxN : J.childX ((jXC).take (n1J pr P o + 1)) = J.childX ((jXC).take (i0J pr o + P.wT)) := by
    have hcrdN : cRd J.R₁ W (((jXC).take (i0J pr o + P.wT)).drop (i0J pr o)) = some ([([], ds)], none, []) := by
      rw [← hpreEq]
      exact hcrd
    exact childX_prefix J hpreSubN (by rw [← hpreEq]; show i0J pr o ≤ _; omega) hcrdN (by show 1 ≤ 1; omega)
  rw [hcxB, hcxN, hpreEq]

end BindNest

/-! ## 3. Piece `(g)`: discharging `FirstCtAsm.hcFirst_jB`'s `hbat` -/

section BatG

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
  (bi : BlkInst4 K L SrcC FirstRungP S Lay) (pr : JMProf bi.jp) (P : JSegP) (o : JHd) (n : ℕ)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 : ℕ) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (k : ℕ)

local notation "jJW" => jfI U hbij P.G.a hn hnQ P.G.uWords e P.G.k B P.wT W (i0J pr o) (n1J pr P o + 1)
  (some P.kOpen) (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen)) tag
  ioIn ioOut checkOpening Rp tags h64L bi.A (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.a.codeLog
  P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
  (xW2D enc eW rowOf colOf P.G.w2.width (Vw2A tags L h64L U ro dep kv rw2)) rA rH Q hle k

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off W hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off W hW hW64
local notation "Tk" => toTE (toTFK R Ks L off)

include hU in
/-- **PIECE `(g)` — `hbat` FOR `FirstCtAsm.hcFirst_jB`**: at J's first rung `jJW` (`= jB` when `bi.jp.P = jPk .. k`
and `xW2 := xW2D .. (Vw2A ..)`), `FirstCtCarry.batCt_carry` on `LaterChainA.batChain_JVA` at `Rl := R0`
(`FirstCtSt.runF_log_proj`, so `P' = P` and `hy = rfl`) establishes `rdAlive W (batCt jJW ..) τT` off `EvFirstAH`,
guess, and collision. -/
theorem hbat_jB {WdT α : Type} (Wd : Wins WdT ι (ItF R Ks L) (QB L) Dig α) (w wB : WdT) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT a₃ d : ℕ) (lbl : List UInt8)
    (fk : α → JOut) (hbiA : bi.A = Ar.bind (fun a => OC.ret (fk a)))
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2)
    (hnc : NoCollL (((Rn) Ar chs).runLog G).2)
    (hwinB : ∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    (hrootB : st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩))
    (rB : List (NItB R L))
    (hFvB : (Wd.heads wB (Ar.run G)).map Subtype.val
      = nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    (s : ℕ) (hsa : s ≤ i0J pr o) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s)
    (hlS : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length)
    (hfr : ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f)
    (hpl : ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (Tk)) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (Tk)) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f)
    -- shift between the nest chain `jXC` and the `c_T` window reading `τT`
    (hdrop : (cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
        (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
          (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).drop d
      = ((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk))
    (hdl : d ≤ (cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
        (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
          (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).length)
    (hd0 : tRem W ((cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
        (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
          (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])).take d) = some 0)
    (ha₂ : n1J pr P o + 1 = d + aT) (ha₃ : n1J pr P o + n2J P o + P.wB = d + a₃) (haT : aT ≤ a₃)
    (m0 : List UInt8)
    (hm0 : ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m0)
    -- `LaterChainA.batChain_JVA` premises
    (hsw : P.G.a.width = shieldA.width)
    (fR : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hA : bi.A.run G = o.jo)
    (hWa : ZK60.J.Blk.JAccW P.key domain { bi.jp with first := fR } k bi.hdrLen G o.jo bga rs acc)
    (hP : bi.jp.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k)
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some o.src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ P.G.k)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ P.wT)
    (hrows : P.G.a.rows = 36) (hmw : P.G.uWords ≤ P.G.a.width) (hu2 : 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads)
    (h64 : P.G.a.width < 2 ^ 64) (hfit : P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width)
    (hPm : bi.jp.P.maskVerify = ZK60.Exec.maskField pr.tag pr.S)
    (hd1 : ∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape bi.jp.P i).2.2)
    (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC)
    (hse : bi.jp.srcEval acc.claims.a acc.claims.h bi.jp.P.logupSumClaim = some scJ)
    (hf : fR scJ = firstBlock (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G)))
    (htg : bi.jp.tags = tags) (hcf : bi.jp.cfg = C) (hoA : o.jo.2.aRoot = o.aRoot) (hoH : o.jo.2.hRoot = o.hRoot)
    (hva : acc.claims.a.map Block.ZClaim.value = o.va)
    (hvh : acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh)
    (hkO : C.kOpen = P.kOpen) (hGg : C.later = P.Gg) (hzB : C.allowZero = P.zB)
    (hwT : P.wT = o.va.length + o.vh.length) (pk : Dig) (hpk : P.key = some pk)
    (hsq : (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt)
    (hpA : (anchorPre (liftH G) P.kOpen pk).state = o.prevA)
    (hpC : (Tr.newTagged (liftH G) (ascii "b6b-native-tower-plan") P.kOpen).state = o.prevC)
    (hpF : (Tr.newTagged (liftH G) (ascii firstOpeningProfile) P.kOpen).state = o.prevF)
    (hdec : ∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
      decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
    (hm2 : P.m2 = idxCnt P.G.a.checks P.G.a.checks) (hwB : P.wB = 1 + 2 * o.rung.cols.length)
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (hfA : NIt.Fits R L (.rekey (some P.kOpen) o.prevA (ascii "b6b-outer-state")))
    (hfC : NIt.Fits R L (.rekey (some P.kOpen) o.prevC (ascii "b6b-tower-parent")))
    (hfF : NIt.Fits R L (.rekey (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")))
    (hcnt : ∀ it ∈ opItems 0 (Link.stpsOps [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))]),
      NIt.Fits R L (.std (some P.kOpen) it))
    (hctx : ∀ it ∈ opItems 0 (Link.stpsOps (ctxAb P.Gg)), NIt.Fits R L (.std (some P.kOpen) it))
    (hgeo : ∀ it ∈ opItems 0 (Link.stpsOps (geoAb P.G ++ startAb P.G o)), NIt.Fits R L (.std (some P.kOpen) it))
    (h2ok : ∀ x, Link.StpOK (fun c => W (c + off (some P.kOpen))) 0 (s2 P o x))
    (h2fit : ∀ x, ∀ it ∈ opItems 0 (Link.stpsOps (s2 P o x)), NIt.Fits R L (.std (some P.kOpen) it))
    (h3ok : ∀ pt gens, Link.StpOK (fun c => W (c + off (some P.kOpen)))
      (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2)) (t3Stps pt gens ++ batStps P.wB))
    (h3fit : ∀ pt gens, ∀ it ∈ opItems (UInt64.ofNat (o.rung.fold.rounds.length + 1 + P.m2))
      (Link.stpsOps (t3Stps pt gens ++ batStps P.wB)), NIt.Fits R L (.std (some P.kOpen) it))
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hW2 : W2GoodA tags h64L P.key domain { bi.jp with first := fR } bi.A U ro dep kv rw2 enc eW rowOf colOf G)
    (hra : P.G.a.role = .a) (hrh : P.G.h.role = .h) (hLa : 8 * P.G.a.lanes ≤ L) (hLh : 8 * P.G.h.lanes ≤ L)
    (hrowsK : P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k)
    (hXAH : ¬ EvFirstAH (merkleEncV (tags .a) L h64L) (merkleEncV (tags .h) L h64L)
      (absDigC (chainEncB P.key domain hs L hL)) bi.A (fun o => o.2.aRoot) (fun o => o.2.hRoot)
      (firstVJ tags L h64L C.later E P.G.a.checks P.G.a.codeLog P.G.h.codeLog) G) :
    rdAlive W (batCt (jJW) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ (jfBatLab (some P.kOpen))
        (((Rn) Ar chs).runLog G).2)
      (((Ef (Wd.root w)).chainFrom G [] ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (Tk)) := by
  -- 1. Extract `R0` so `(bi.A.runLog G).2 ++ R0 = ((Rn) Ar chs).runLog G |>.2` (`P' = P`, making `hy = rfl`)
  obtain ⟨R0, hR0⟩ := runF_log_proj (forestJ R Ks L st hinj hst) (Sj) Ar chs fk G
  rw [← hbiA] at hR0
  -- 2. Nest BAT alive on `jXC` at log `((Rn) Ar chs).runLog G |>.2` from `LaterChainA.batChain_JVA`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hall⟩ :=
    batChain_JVA U hU hbij domain pr R L off W hW hW64 hs hL G P o n hn hnQ e B bi.hdrLen tag ioIn ioOut checkOpening
      Rp tags h64L bi.A ro dep kv rw2 enc eW rowOf colOf rA rH Q hle k hsw fR bga rs acc hA hWa hP hsrc hrA hrH hkr
      hnw hrows hmw hu2 h64 hfit hPm hd1 C nttLog E scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT pk hpk hsq hpA
      hpC hpF hdec hm2 hwB h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit h3ok h3fit hl hW2 hra hrh hLa hLh hrowsK
  have hN := hall R0 hXAH
  rw [← hR0] at hN
  -- 3. `stM`, `datB`, `uB` on the forest bind reading `τB`
  have hokSeg := segOK_J R L pr off W hW hW64 P.key domain hs hL G P o h1ok h1fit hfA hfC hfF hcnt hctx hgeo h2ok h2fit
  obtain ⟨hcxEq, htkEq⟩ := childX_bind_eq_nest R Ks L off st hinj hst W hW hW64 domain hs hL G pr P o n U hbij hn hnQ
    P.G.uWords e P.G.k B (some P.kOpen)
    (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen))
    (jJW).datB (jJW).uB (jJW).gYP (Wd.root wB) hrootB (Wd.heads wB (Ar.run G)) rB hFvB hl hokSeg h1ok h1fit
  have hfamB : JFamEq (Ef (Wd.root wB)) (toTFK R Ks L off) (Sj) s
      (fun Pl Lr => ((jJW).datB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)), (jJW).uB Pl ((jJW).xOf₁ (Lr.take (jJW).a₁)))) :=
    ZK60.Lib.SegmentRun.JTowerSound.BindWin.hdat_forest R Ks L st hinj hst off P.key domain hs hL tags h64L bi.A U
      P.G.a.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
      (CfJ (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) P.wT)
      (vfJ U (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) P.wT) aRJ hRJ (Sj) s (i0J pr o) hsa (Wd.root wB)
      (xOfJP P.key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr P.key domain off bi.hdrLen)) labA labH
      (haR_xOfJP P.key labA labH _ _ s _ hiA) (hhR_xOfJP P.key labA labH _ _ s _ hiH)
  obtain ⟨hdB, hmemB, hpreB⟩ := hwinB
  have hqrB := hqr_chs (forestJ R Ks L st hinj hst) (Sj) Ar chs G (Wd.root wB) _ hdB hmemB hpreB
  obtain ⟨hstB, hdatB⟩ := FirstCtMsg.hrd_cov R Ks off st hinj hst (jJW) W hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng
    hnc hqrB (Sj) s hfamB hlS hfr hpl m0 hm0
  have huB := hru_cov R Ks off st hinj hst (jJW) W hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng hqrB (Sj) s hfamB hlS
    hpl m0 hm0
  -- 4. Carry the BAT member from `jXC` to `τT` (`hy = rfl` since `P' = P`!)
  refine batCt_carry (jJW) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl aT a₃ (jfBatLab (some P.kOpen))
    (by show i0J pr o ≤ n1J pr P o + 1; unfold n1J; omega)
    (((Rn) Ar chs).runLog G).2 (((Rn) Ar chs).runLog G).2
    _ _ d (n1J pr P o + n2J P o + P.wB) hdrop hdl hd0 ha₂ ha₃ haT m0 hm0
    (hstB.trans hcxEq) ?_ ?_ rfl hN
  · rw [show (jJW).a₁ = i0J pr o from rfl, ← htkEq]
    exact hdatB
  · rw [show (jJW).a₁ = i0J pr o from rfl, ← htkEq]
    exact huB

end BatG

/-! ## Fixtures and non-vacuity -/

section NonVac

/-- **Witness**: `take` of two lists sharing a prefix of length `a₁ + w` agree on their first `a₁` entries. -/
theorem fxTake_eq {α : Type} (l₁ l₂ : List α) (a₁ w : ℕ) (h : l₁.take (a₁ + w) = l₂.take (a₁ + w)) :
    l₁.take a₁ = l₂.take a₁ := by
  calc l₁.take a₁ = (l₁.take (a₁ + w)).take a₁ := by rw [List.take_take, Nat.min_eq_left (by omega)]
    _ = (l₂.take (a₁ + w)).take a₁ := by rw [h]
    _ = l₂.take a₁ := by rw [List.take_take, Nat.min_eq_left (by omega)]

/-- **Failure fixture**: lists differing before `a₁` do not share `take a₁`. -/
theorem fxTake_ne : ([0, 1] : List ℕ).take 1 ≠ ([2, 1] : List ℕ).take 1 := by decide

/-- The component's non-vacuity (gate convention): shared prefix through `a₁ + w` implies `take a₁` agreement
(`fxTake_eq`); failure fixture `fxTake_ne`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([0, 1] : List ℕ).take 1 ≠ ([2, 1] : List ℕ).take 1
  honestAccepts _ := ([0, 1, 2] : List ℕ).take 1 = ([0, 1, 3] : List ℕ).take 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxTake_ne, fxTake_eq [0, 1, 2] [0, 1, 3] 1 1 rfl⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtBat
