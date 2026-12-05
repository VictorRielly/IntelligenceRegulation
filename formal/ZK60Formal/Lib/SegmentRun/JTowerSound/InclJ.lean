/-
D102 step 7, lane J7 tower soundness, record item 6, second part (session 15): **the statement conjunct of
`first_fs_adapt3`'s event on the bridgeH interface's event, for the adaptive chain prover of J's head program.**

* **`evFirst_atG_src`**: the endpoint's first-rung event at block `k` (`evFirst` at `(jcAt4H bi fH G).atG .. G`, the
  instance whose first rung is `fH (liftH G)` and whose claim semantics read the fourth cut off `G`), under the
  per-role tie `CsTieR` of `bi.csX4` at EVERY fourth cut and root bytes, gives J's acceptance at
  `{ bi.jp with first := fH (liftH G) }`, the W2 event, and the source statement FALSE of the run's joint table
  `VxJ (cutsOf ..) (rootsOf ..)` (`evFirst_sub_srcR` pointwise).
* **`heads_seg1`**: the adaptive heads of J's head program start with segment 1's block-run heads (the run through
  `M`, the bind's four absorbs and its `wT` draws), from `adaptHeads_J` and `segHeads_ext`.
* **`stmt_adapt`**: for the adaptive prover of `A.bind kk` (J's wrapper `wrapJ A ..` is of this form) whose output
  `o` carries the block prover's output (`o.jo = A.run G`), on J's acceptance at any first rung, a false source
  statement is a false bind statement at `xOfJP key labA labH hdrLen (hdrLen + 10) (clJC ..)` read on the chain's
  first `a₁` entries, with the table read from the step run's log: the statement conjunct of `first_fs_adapt3`'s
  event (`stmt_J`, `rdJ_cChain_take`, `log_pre`).

Premises left NAMED (not discharged here): `SegOK` and the head count (`adaptHeads_J`'s, from the fit facts of
`segOK_J`), segment 1's block-run widths and fits (`h1ok`, `h1fit`), `a₁` covering J's operations through `M`, the
tower's claim count fitting the draw count `wT`, and `P.key = key`. The chain conjuncts of the event (`tRem` at
`a₁`, `a₂`, `a₃`, the length, the BAT's `rdAlive`) are NOT here.

No probability bound. Witness `nonVacuity`: `heads_seg1`'s decomposition of segment 1 at `SegJ`'s fixture (`seg1` is
its block-run heads followed by the three hand-off parts).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.StmtJ
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J.Run
open ZK60.B6b.TowerExec (Role NIt NItB nestEncB FirstBlock)
open ZK60.Circuit (GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4 cut4 jr4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Blk4 (jcAt4H)

/-! ## 1. The endpoint's event at the oracle-indexed first rung -/

section AtG

variable (tags : Role → MTag) (L : ℕ) (h64 : 64 ≤ L)
variable {K : Type} [Field K] [Algebra GF K]
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable {ι μ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]

/-- **The endpoint's first-rung event, pointwise, is J's acceptance at the oracle's first rung with a false source
statement of the run's table**, under the per-role tie of `bi.csX4` at every fourth cut and root bytes. -/
theorem evFirst_atG_src (U : K) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (nA dA dH : ℕ) (pos : ι → ℕ) (kr rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (encK : (μ → K) →ₗ[K] (ι → K))
    (encG : (μ → GF) →ₗ[GF] (ι → GF)) (e : ℕ) (hcode : ExtCode encK encG e) (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (htie : ∀ c4 jr, CsTieR coef (isAJ kr nA) encG e (VxAJ tags L h64 nA dA dH pos kr rows)
      (VxHJ tags L h64 nA dA dH pos kr rows) (fun cu rt => bi.csX4 cu c4 jr rt))
    (G : QB L → Dig) (h : evFirst U key domain hs hL k ((jcAt4H bi fH G).atG key domain hs hL G) G) :
    ∃ bga rs acc, JAccW key domain { bi.jp with first := fH (liftH G) } k bi.hdrLen G (bi.A.run G) bga rs acc
      ∧ bi.W2Good G
      ∧ ¬ ZK60.B6b.FirstSrcGood encK e (towerC coef bi.jp.P acc) (towerV U bi.jp.P acc)
        (VxJ tags L h64 (K := K) nA dA dH pos kr rows (cutsOf key domain hs hL bi.A G) (rootsOf (bi.A.run G).2)) :=
  evFirst_sub_srcR U key domain hs hL coef encK encG e hcode (isAJ kr nA)
    (VxJ tags L h64 (K := GF) nA dA dH pos kr rows) (VxAJ tags L h64 nA dA dH pos kr rows)
    (VxHJ tags L h64 nA dA dH pos kr rows) (VxJ tags L h64 (K := K) nA dA dH pos kr rows)
    (vxJ_lift tags L h64 nA dA dH pos kr rows) (vxJ_roleSplit tags L h64 nA dA dH pos kr rows) k _
    (htie (cut4 key domain hs hL bi.jpos bi.A G) (jr4 bi.jpos bi.A G)) G h

end AtG

/-! ## 2. The adaptive heads start with the block run -/

section Heads

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (key0 : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- Segment 1 is its block-run heads followed by the three hand-off parts. -/
theorem seg1_split (P : JSegP) (o : JHd) :
    seg1 R L pr P o = nHeads R L P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))
      ++ ((rkH R L (some P.kOpen) o.prevA (ascii "b6b-outer-state")
          ++ nHeads R L (some P.kOpen) 0 [.ab (ascii "b6b-outer-counter") (le64 (UInt64.ofNat P.cnt))])
        ++ (rkH R L (some P.kOpen) o.prevC (ascii "b6b-tower-parent") ++ nHeads R L (some P.kOpen) 0 (ctxAb P.Gg))
        ++ (rkH R L (some P.kOpen) o.prevF (ascii "b6b-native-rung-parent")
          ++ nHeads R L (some P.kOpen) 0 (geoAb P.G ++ startAb P.G o))) := by
  unfold seg1
  simp only [List.append_assoc]

/-- **The adaptive heads of J's head program start with segment 1's block-run heads.** -/
theorem heads_seg1 (G : QB L → Dig) (P : JSegP) (o : JHd) (n : ℕ)
    (hl : (segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []) :
    ∃ r, adaptHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
        (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n []
      = nHeads R L P.key 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) ++ r := by
  obtain ⟨r, hr⟩ := segHeads_ext (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G
    (segsJ R L pr P o).tail ([] ++ seg1 R L pr P o)
  have e : segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []
      = segHeads (nestEncB R key0 domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o).tail
        ([] ++ seg1 R L pr P o) := rfl
  rw [adaptHeads_J R L pr off W hW hW64 key0 domain hs hL G P o n hl hok, e, hr, List.nil_append,
    seg1_split R L pr P o, List.append_assoc]
  exact ⟨_, rfl⟩

end Heads

/-! ## 3. The statement conjunct for the adaptive prover -/

section Adapt

variable {K : Type} [Field K] [Algebra GF K] {μ : Type} [Fintype μ] {kr : ℕ}
variable (tags : Role → MTag) (R : List UInt8 → Bool) (L : ℕ) (h64 : 64 ≤ L) (off : Option Dig → UInt64)
  (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k) (hW64 : ∀ k, W k ≤ 2 ^ 64)
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **The statement conjunct of `first_fs_adapt3`'s event for the adaptive prover of `A.bind kk`**: on J's
acceptance (at any first rung `f`) of the block prover's output, with the adaptive prover's output `o` carrying it
(`o.jo = A.run G`), a false source statement of the run's table is a false bind statement at J's reader on the first
`a₁` entries of the chain of the adaptive heads, the table read from the step run's log (any head reader `hd`). -/
theorem stmt_adapt {h : ℕ} (A : OC (QB L) Dig JOut) (kk : JOut → OC (QB L) Dig JHd) (nA dA dH : ℕ)
    (pos : Fin (2 ^ h) → ℕ) (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → μ → K) (U : K) (wT : ℕ)
    (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (k hdrLen : ℕ) (f : SrcC → FirstBlock FP) (G : QB L → Dig)
    (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (hacc : JAccW key domain { J with first := f } k hdrLen G (A.run G) bga rs acc)
    (P : JSegP) (hkey : P.key = key) (n a₁ : ℕ) (hd : JHd × List (NItB R L) → List (NItB R L))
    (o : JHd) (ho : (A.bind kk).run G = o) (hjo : o.jo = A.run G)
    (hl : (segHeads (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (ha : (Link.stpsOps (vSJ pr (A.run G))).length ≤ a₁)
    (enc : (μ → K) →ₗ[K] (Fin (2 ^ h) → K)) (e : ℕ) (hn : (towerClaims J.P acc).length ≤ wT)
    (hsrc : ¬ ZK60.B6b.FirstSrcGood enc e (towerC coef J.P acc) (towerV U J.P acc)
      (VxJ tags L h64 nA dA dH pos kr rows (cutsOf key domain hs hL A G) (rootsOf (A.run G).2))) :
    ¬ ZK60.B6b.FirstSrcGood enc e
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ
        (((nestEncB R key domain hs L hL).stepRun (stepsK R L off W hW hW64) hd
          (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) (A.bind kk)
            (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) n)).runLog G).2
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen)
          ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
            (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) G
              (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) ((A.bind kk).run G) n
              [])).take a₁))).C
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ
        (((nestEncB R key domain hs L hL).stepRun (stepsK R L off W hW hW64) hd
          (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) (A.bind kk)
            (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) n)).runLog G).2
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen)
          ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
            (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) G
              (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) ((A.bind kk).run G) n
              [])).take a₁))).v
      (datLog tags L h64 A (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows (CfJ coef J.P wT)
        (vfJ U J.P wT) aRJ hRJ
        (((nestEncB R key domain hs L hL).stepRun (stepsK R L off W hW hW64) hd
          (adaptOC (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) (A.bind kk)
            (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) n)).runLog G).2
        (xOfJP key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr key domain off hdrLen)
          ((cChain (nestEncB R key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
            (adaptHeads (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) G
              (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) ((A.bind kk).run G) n
              [])).take a₁))).V := by
  obtain ⟨R0, hR⟩ := log_pre (nestEncB R key domain hs L hL) (stepsK R L off W hW hW64) hd A kk
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) n G
  obtain ⟨r, hr⟩ := heads_seg1 R L off key domain hs hL W hW hW64 pr G P o n hl hok
  rw [hkey, hjo] at hr h1ok h1fit
  have hp := rdJ_cChain_take R L off key domain hs hL pr G W hW hW64 (A.run G) (bindAb o ++ [.sq P.wT]) r h1ok
    h1fit a₁ ha
  rw [← hr, ← ho] at hp
  exact stmt_J tags L h64 pr A nA dA dH pos rows coef U wT key domain hs hL off k hdrLen f G bga rs acc hacc _ a₁ hp
    _ R0 hR enc e hn hsrc

end Adapt

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.InclJ

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): at `SegJ`'s fixture (`nvP`, `nvO`, `L = 256`, every label
accepted) segment 1 IS its block-run heads followed by the three hand-off parts (`seg1_split`, the decomposition
`heads_seg1` uses), and that block-run part is a prefix of segment 1. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∃ t, seg1 (fun _ => true) 256 ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd.crPr
      ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO
    = nHeads (fun _ => true) 256 ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP.key 0
        (ZK60.J.Blk.vSJ ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd.crPr ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO.jo
          ++ (bindAb ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO
            ++ [.sq ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP.wT])) ++ t
  honestAccepts _ := nHeads (fun _ => true) 256 ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP.key 0
        (ZK60.J.Blk.vSJ ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd.crPr ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO.jo
          ++ (bindAb ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO
            ++ [.sq ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP.wT]))
      <+: seg1 (fun _ => true) 256 ZK60.Lib.SegmentRun.JTowerSound.ClaimsRd.crPr
        ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvP ZK60.Lib.SegmentRun.JTowerSound.SegJ.nvO

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨_, seg1_split _ _ _ _ _⟩, ⟨_, (seg1_split _ _ _ _ _).symm⟩⟩

end ZK60.Lib.SegmentRun.JTowerSound.InclJ
