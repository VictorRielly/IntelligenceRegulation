/-
D102 step 7, census later chain (J7b, item 1; D63, profile J `w16b6j-dev-v1`): **the census first rung `J0` and its
complete reading `hrd`**, the label-substitution twin of the block's readers (`FirstJ.jfJ`, `ReadJ.readH`/`readB`,
`RdExec.rdH_exec`/`rdB_exec`, `LaterHrd.fL_readAll_J`).

The census first rung (`B6bFirstExec.firstJoint`) runs the block's head and BAT shape under the joint labels: the fold
target and mask sum (`joint-classifier-fold-target`, `joint-classifier-fold-mask-sum`), `ε` (one squeeze,
`drawField` is `challengeFp2`), the fold rounds (`advance`: `b6b-source-fold-round`, one squeeze each), the W2 root
(`joint-classifier-w2-root-before-source-columns`) with the position squeezes, `jointT3`'s absorbs
(`joint-classifier-scalar-target`, then per generator `joint-classifier-sampled-source-index` (u64) and
`joint-classifier-authenticated-source-and-u`), the BAT (`joint-classifier-w2-bat-weights`, message
`scalar,ordered-source-and-u`, `1 + 2·|gens|` draws).

**What is proved.**
* `foldAbC`, `s2C`, `t3StpsC`, `batStpsC` (the census head's, `jointT3`'s and the BAT's steps), `rsHC`, `rsBC` (their
  message rounds), `s2C_rsHC`, `batStpsC_rsBC`, `rsHC_length`, `t3StpsC_length`, `abOnly_t3C`;
* **`readHC`**, **`readBC`** (the head's and the BAT's readers on the census keyed trace), **`rdHC_exec`**,
  **`rdBC_exec`** (their readings on the executable's run);
* `jfLabC`, `jfBatLabC` (the census keyed labels), **`jfJC`** (the census first rung: `jfJ`'s fields at a generic
  statement type `SxF` and the census labels), `jfJC_rdH`, `jfJC_rdB` (the reader premises);
* **`fL_readAll_JC`** (`hrd` at the census): on the census accepting chain cut as `hd ++ es ++ ins ++ bat ++ Z`, the
  first rung read as a later-shaped record reads exactly the executable's head and BAT digests.
None carries a conclusion: the premises are the census chain's cut and step-fit facts, the same forms as the block's.

Witness (`nonVacuity`): `batStpsC 3 = rdStps (rsBC 3)`; the BAT round's reading off a concrete trace is its label
message with the three digests, and the width-`2` reading differs (failure control). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterHrd

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm keyBytes ptsK)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (fL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHrd (cRd_frz)
open ZK60.Circuit (GF gP)

/-! ## 1. The census head's, `jointT3`'s and the BAT's steps and rounds -/

section Steps

/-- The census fold rounds' absorbs (`advance`'s label, the two coefficients). -/
def foldAbC (rs : List (Fp2 × Fp2)) : List (List UInt8 × List UInt8) :=
  rs.map (fun m => (ascii "b6b-source-fold-round", fpB [m.1, m.2]))

/-- **The census head's steps** at the target `x`: the target, the mask sum, `ε`, the fold rounds, the W2 root, the
`m2` position squeezes. -/
def s2C (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (x : Fp2) : List Link.Stp :=
  .ab (ascii "joint-classifier-fold-target") (fpB [x]) :: .ab (ascii "joint-classifier-fold-mask-sum") (fpB [ms])
    :: .sq 1 :: (foldStps (foldAbC rs) ++ [.ab (ascii "joint-classifier-w2-root-before-source-columns") w2.toList,
      .sq m2])

/-- `jointT3`'s absorbs. -/
def t3StpsC (ptarget : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : List Link.Stp :=
  .ab (ascii "joint-classifier-scalar-target") (fpB [ptarget]) :: gens.flatMap (fun g =>
    [.ab (ascii "joint-classifier-sampled-source-index") (le64 (UInt64.ofNat g.1)),
      .ab (ascii "joint-classifier-authenticated-source-and-u") (fpB [g.2.1, g.2.2])])

/-- The census BAT label absorb and the BAT's draws. -/
def batStpsC (wB : ℕ) : List Link.Stp :=
  [.ab (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"), .sq wB]

/-- **The census head's rounds**: the mask sum with `ε`'s squeeze, each fold round with one squeeze, the W2 root with
the `m2` position squeezes. -/
def rsHC (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  (ascii "joint-classifier-fold-mask-sum", fpB [ms], 1)
    :: ((foldAbC rs).map (fun f => (f.1, f.2, 1)) ++ [(ascii "joint-classifier-w2-root-before-source-columns",
      w2.toList, m2)])

/-- **The census BAT round**: its label message with the `wB` draws. -/
def rsBC (wB : ℕ) : List (List UInt8 × List UInt8 × ℕ) :=
  [(ascii "joint-classifier-w2-bat-weights", ascii "scalar,ordered-source-and-u", wB)]

/-- The census head's steps are the target absorb, then the head's rounds. -/
theorem s2C_rsHC (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (x : Fp2) :
    s2C ms rs w2 m2 x = .ab (ascii "joint-classifier-fold-target") (fpB [x]) :: rdStps (rsHC ms rs w2 m2) := by
  unfold s2C rsHC
  rw [rdStps_cons]
  unfold rdStps
  rw [List.flatMap_append, ← rdStps, rdStps_map1]
  simp

theorem batStpsC_rsBC (wB : ℕ) : batStpsC wB = rdStps (rsBC wB) := by
  simp [batStpsC, rsBC, rdStps]

theorem rsHC_length (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) :
    (rsHC ms rs w2 m2).length = rs.length + 2 := by
  simp [rsHC, foldAbC]

theorem t3StpsC_length (pt : Fp2) : ∀ gens : List (ℕ × Fp2 × Fp2), (t3StpsC pt gens).length = 1 + 2 * gens.length
  | [] => rfl
  | g :: gens => by
    have ih := t3StpsC_length pt gens
    simp only [t3StpsC, List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢
    omega

theorem abOnly_t3C (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) : AbOnly (t3StpsC pt gens) := by
  intro s hs
  simp only [t3StpsC, List.mem_cons, List.mem_flatMap, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | ⟨g, -, rfl | rfl⟩ <;> exact ⟨_, _, rfl⟩

end Steps

/-! ## 2. The census readers -/

section Readers

variable (H : HIn → Dig)

/-- **The census head's reader from `a₂ = n1 + 1`** (`ReadJ.readH`'s twin): on entries `E ++ Z` whose part from `n1`
is the census head's keyed trace (from a transcript at counter `0`), the reader of rounds `R` (`kr + 2` rounds, every
round a message, the census labels, widths those of `rsHC`) reads exactly the head's rounds off `E`, then is frozen. -/
theorem readHC (R : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (T1 : Tr)
    (h0 : T1.counter = 0) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (x : Fp2) (kr : ℕ)
    (hkr : rs.length = kr)
    (E Z : List (TItem × Dig)) (n1 : ℕ)
    (hE : E.drop n1 = (opTrace H T1 (Link.stpsOps (s2C ms rs w2 m2 x))).map (keyE k off))
    (hok : Link.StpOK (fun c => W (c + off k)) 0 (s2C ms rs w2 m2 x))
    (hRn : R.n = kr + 2) (hRm : ∀ i, i < kr + 2 → R.hasMsg i = true)
    (hRl0 : R.lab 0 = keyBytes k ++ ascii "joint-classifier-fold-mask-sum")
    (hRlf : ∀ i, 1 ≤ i → i ≤ kr → R.lab i = keyBytes k ++ ascii "b6b-source-fold-round")
    (hRlW : R.lab (kr + 1) = keyBytes k ++ ascii "joint-classifier-w2-root-before-source-columns")
    (hRw : ∀ i, i ≤ kr → R.w i = 1) (hRwJ : R.w (kr + 1) = m2) :
    cRd R W ((E ++ Z).drop (n1 + 1)) = some (rdOut (rsHC ms rs w2 m2) (E.drop (n1 + 1)), none, []) := by
  set T1' := T1.absorb H (ascii "joint-classifier-fold-target") (fpB [x]) with hT1'
  have he1 : E.drop (n1 + 1) = (opTrace H T1' (Link.stpsOps (rdStps (rsHC ms rs w2 m2)))).map (keyE k off) := by
    rw [← List.drop_drop, hE, s2C_rsHC, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "joint-classifier-fold-target") (fpB [x])
      :: Link.stpsOps (rdStps (rsHC ms rs w2 m2)))).map (keyE k off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  have hlen : n1 + 1 ≤ E.length := by
    have h1 : (E.drop n1).length ≠ 0 := by
      rw [hE, s2C_rsHC, Link.stpsOps_cons, List.length_map, Block.opTrace_length]
      simp [Link.Stp.ops]
    rw [List.length_drop] at h1
    omega
  rw [List.drop_append_of_le_length hlen]
  unfold cRd
  rw [List.foldl_append, he1]
  have hok' : Link.StpOK (fun c => W (c + off k)) T1'.counter (rdStps (rsHC ms rs w2 m2)) := by
    rw [hT1', absorb_counter, h0]
    rw [s2C_rsHC] at hok
    exact hok
  have hrd := cRd_rdStps H R W k off (rsHC ms rs w2 m2) T1' []
    (by rw [List.length_nil, rsHC_length, hkr, hRn]; omega)
    (by
      intro i hi
      rw [List.length_nil, Nat.zero_add]
      rw [rsHC_length, hkr] at hi
      refine ⟨hRm i hi, ?_, ?_⟩
      · rcases i with _ | j
        · simpa [rsHC] using hRl0
        · by_cases hj : j < kr
          · have hj' : j < (foldAbC rs).length := by simp [foldAbC, hkr, hj]
            rw [hRlf (j + 1) (by omega) (by omega)]
            simp [rsHC, foldAbC, hkr, hj]
          · have hjk : j = kr := by omega
            subst hjk
            rw [hRlW]
            have hj' : ((foldAbC rs).map (fun f => (f.1, f.2, (1 : ℕ)))).length = j := by simp [foldAbC, hkr]
            simp [rsHC, foldAbC, hkr]
      · rcases i with _ | j
        · rw [hRw 0 (Nat.zero_le _)]
          rfl
        · by_cases hj : j < kr
          · have hj' : j < (foldAbC rs).length := by simp [foldAbC, hkr, hj]
            rw [hRw (j + 1) (by omega)]
            simp [rsHC, foldAbC, hkr, hj]
          · have hjk : j = kr := by omega
            subst hjk
            rw [hRwJ]
            have hj' : ((foldAbC rs).map (fun f => (f.1, f.2, (1 : ℕ)))).length = j := by simp [foldAbC, hkr]
            simp [rsHC, foldAbC, hkr])
    hok'
  rw [hrd, List.nil_append]
  exact foldl_cRdStep_frozen R W (by rw [rdOut_length, rsHC_length, hkr, hRn]) Z

/-- **The census BAT tail's reader from `a₃ = n2 + wB`** (`ReadJ.readB`'s twin): on entries `F` whose part from `n2`
is `jointT3`'s `1 + 2·|gens|` absorbs then the census BAT label absorb and `wB` squeezes, the reader of rounds `Rb`
(one round, a message under the census BAT label, width `wB`) reads exactly the BAT round. -/
theorem readBC (Rb : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (t4 : Tr) (c3 : UInt64)
    (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2)) (wB : ℕ) (hwB : wB = 1 + 2 * gens.length)
    (F : List (TItem × Dig)) (n2 : ℕ)
    (hF : F.drop n2 = (opTrace H t4 (Link.stpsOps (t3StpsC pt gens ++ batStpsC wB))).map (keyE k off))
    (hok : Link.StpOK (fun c => W (c + off k)) c3 (t3StpsC pt gens ++ batStpsC wB))
    (hRn : 1 ≤ Rb.n) (hRm : Rb.hasMsg 0 = true)
    (hRl : Rb.lab 0 = keyBytes k ++ ascii "joint-classifier-w2-bat-weights")
    (hRw : Rb.w 0 = wB) :
    cRd Rb W (F.drop (n2 + wB)) = some (rdOut (rsBC wB) (F.drop (n2 + wB)), none, []) := by
  have hab : AbOnly (t3StpsC pt gens) := abOnly_t3C pt gens
  have hl3 : (opTrace H t4 (Link.stpsOps (t3StpsC pt gens))).length = wB := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3StpsC_length, hwB]
  set t4' := runOps H t4 (Link.stpsOps (t3StpsC pt gens)) with ht4'
  have hF' : F.drop (n2 + wB) = (opTrace H t4' (Link.stpsOps (rdStps (rsBC wB)))).map (keyE k off) := by
    rw [← List.drop_drop, hF, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStpsC_rsBC]
  have hok' : Link.StpOK (fun c => W (c + off k)) t4'.counter (rdStps (rsBC wB)) := by
    have h := stpOK_right _ c3 _ _ hok
    rw [stpsSq_ab _ hab, Link.u64_add_ofNat_zero, batStpsC_rsBC] at h
    rw [ht4', runOps_counter, Link.opsCtr_stpsOps, stpsSq_ab _ hab, Link.u64_add_ofNat_zero, hc4]
    exact h
  rw [hF']
  have hrd := cRd_rdStps H Rb W k off (rsBC wB) t4' [] (by simp [rsBC]; omega)
    (by
      intro i hi
      have hi0 : i = 0 := by simpa [rsBC] using hi
      subst hi0
      exact ⟨hRm, by simpa [rsBC] using hRl, by simpa [rsBC] using hRw⟩)
    hok'
  unfold cRd
  rw [hrd, List.nil_append]

variable (k : Option Dig) (off : Option Dig → UInt64)

/-- **The census head's reading on the executable's run** (`RdExec.rdH_exec`'s twin). -/
theorem rdHC_exec (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig) (m2 : ℕ) (T1' : Tr) :
    rdOut (rsHC ms rs w2 m2) ((opTrace H T1' (Link.stpsOps (rdStps (rsHC ms rs w2 m2)))).map (keyE k off))
      = hdRd (fpB [ms])
          ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).1
          rs
          (foldDigs H rs ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).2)
          w2.toList
          (Link.sqDs H ((runOps H ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum")
              (fpB [ms])).squeeze H).2 (Link.stpsOps (foldStps (foldAbC rs)))).absorb H
            (ascii "joint-classifier-w2-root-before-source-columns") w2.toList) m2) := by
  have hf : (foldAbC rs).map (fun f => (f.1, f.2, (1 : ℕ))) = fRs rs := by
    simp [foldAbC, fRs, List.map_map, Function.comp_def]
  unfold rsHC
  rw [rdOut_trace_cons, rdOut_trace_append, hf, rdOut_folds, rdOut_trace_cons, ← hf, rdStps_map1]
  rfl

/-- **The census BAT's reading on the executable's run** (`RdExec.rdB_exec`'s twin). -/
theorem rdBC_exec (wB : ℕ) (t : Tr) :
    rdOut (rsBC wB) ((opTrace H t (Link.stpsOps (rdStps (rsBC wB)))).map (keyE k off))
      = [(ascii "scalar,ordered-source-and-u",
          Link.sqDs H (t.absorb H (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u"))
            wB)] := by
  unfold rsBC
  rw [rdOut_trace_cons]
  rfl

end Readers

/-! ## 3. The census first rung `J0` -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The census keyed labels of the first rung's rounds**: the mask sum, the `kr` fold rounds, the W2 root, the
BAT. -/
def jfLabC (kk : Option Dig) (kr i : ℕ) : List UInt8 :=
  keyBytes kk ++ (if i = 0 then ascii "joint-classifier-fold-mask-sum" else if i ≤ kr then
    ascii "b6b-source-fold-round" else if i = kr + 1 then ascii "joint-classifier-w2-root-before-source-columns"
    else ascii "joint-classifier-w2-bat-weights")

/-- The census keyed BAT label. -/
def jfBatLabC (kk : Option Dig) : List UInt8 := keyBytes kk ++ ascii "joint-classifier-w2-bat-weights"

/-- **The census first rung on source shape `s`**: `FirstJ.jfJ`'s fields at a generic statement type `SxF` (the
census statement is the header, `xOf := id`), with the census keyed labels `jfLabC`. -/
noncomputable def jfJC {SxF : Type} {L : ℕ} (s : Shp) (hn : 0 < s.width)
    (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxF)
    (datB : List (QB L × Dig) → SxF →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
    (uB : List (QB L × Dig) → SxF → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K) :
    JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxF (QB L) where
  p := gP
  eF := Equiv.ofBijective _ hbij
  h := s.codeLog
  enc := encLin (ptsK s.codeLog) (coefForm hn)
  e := e
  kr := kr
  uw := jfUw s.width s.pads mw
  src := ljSrc s.width s.pads
  upart := ljUp s.width s.pads mw
  wT := wT
  eQ := Equiv.refl _
  W := W
  a₁ := a₁
  hasMsg₁ := fun _ => false
  lab₁ := fun _ => []
  xOf₁ := xOf
  dec₁ := id
  rel₁ := fun _ => True
  t := s.checks
  m2 := idxCnt s.checks s.checks
  hnQ := hnQ
  gM := gMJ U
  gR := gRJ U
  B := B
  a₂ := a₂
  hasMsg₂ := fun _ => true
  lab₂ := jfLabC kk kr
  dec₂ := id
  rel₂ := fun _ => True
  datB := datB
  uB := uB
  gYP := gYP

variable {SxF : Type} {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxF)
  (datB : List (QB L × Dig) → SxF →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
  (uB : List (QB L × Dig) → SxF → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)

/-- **`readHC`'s reader premises at `jfJC`** (`FirstJ.jfJ_rdH`'s twin). -/
theorem jfJC_rdH :
    (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.n = kr + 2
    ∧ (∀ i, i < kr + 2 → (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.hasMsg i = true)
    ∧ (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab 0
        = keyBytes kk ++ ascii "joint-classifier-fold-mask-sum"
    ∧ (∀ i, 1 ≤ i → i ≤ kr → (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab i
        = keyBytes kk ++ ascii "b6b-source-fold-round")
    ∧ (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab (kr + 1)
        = keyBytes kk ++ ascii "joint-classifier-w2-root-before-source-columns"
    ∧ (∀ i, i ≤ kr → (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w i = 1)
    ∧ (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w (kr + 1)
        = idxCnt s.checks s.checks := by
  refine ⟨rfl, fun _ _ => rfl, rfl, fun i h1 h2 => ?_, ?_, fun i hi => ?_, ?_⟩
  · show jfLabC kk kr i = _
    unfold jfLabC
    simp only [show ¬ (i = 0) by omega, h2, ↓reduceIte]
  · show jfLabC kk kr (kr + 1) = _
    unfold jfLabC
    simp only [show ¬ (kr + 1 = 0) by omega, show ¬ (kr + 1 ≤ kr) by omega, ↓reduceIte]
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w i = 1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [ZK60.B6b.RungRd.w_zero]
      rfl
    · rw [ZK60.B6b.RungRd.w_fold _ hi0 hi]
      rfl
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 1) = _
    exact ZK60.B6b.RungRd.w_cols _

/-- **`readBC`'s reader premises at `jfJC`** (`FirstJ.jfJ_rdB`'s twin). -/
theorem jfJC_rdB (labB : List UInt8) :
    1 ≤ ((jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).n
    ∧ ((jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).hasMsg 0 = true
    ∧ ((jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).lab 0 = labB
    ∧ ((jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).w 0 = 1 + 2 * s.checks := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · show 1 ≤ kr + 3 - (kr + 2)
    omega
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 2 + 0) = _
    exact ZK60.B6b.RungRd.w_bat _

/-- The census first rung's head window, BAT window and statement reader (single-sided `rfl` lemmas). -/
theorem jfJC_a₂ : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).a₂ = a₂ := rfl

theorem jfJC_a₁ : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).a₁ = a₁ := rfl

theorem jfJC_kr : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).kr = kr := rfl

theorem jfJC_m2 : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).m2 = idxCnt s.checks s.checks :=
  rfl

theorem jfJC_t : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).t = s.checks := rfl

theorem jfJC_h : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).h = s.codeLog := rfl

theorem jfJC_W : (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).W = W := rfl

/-! ## 4. `hrd` at the census -/

variable (H : HIn → Dig)

/-- **`hrd` at `jfJC`** (`LaterHrd.fL_readAll_J`'s twin): on the census accepting chain cut as
`hd ++ es ++ ins ++ bat ++ Z` (`hd` the header up to the head's window `a₂`, `es` the head's rounds, `ins` `jointT3`'s
absorbs, `bat` the BAT round, `Z` anything), the first rung read as a later-shaped record (BAT window
`|hd ++ es ++ ins|`, label `jfBatLabC kk`) reads exactly the executable's head and BAT digests. -/
theorem fL_readAll_JC (off : Option Dig → UInt64) (ms : Fp2) (rs : List (Fp2 × Fp2)) (w2 : Dig)
    (hkrr : rs.length = kr)
    (hd es ins bat Z : List (TItem × Dig)) (hhd : hd.length = a₂) (ha2 : 1 ≤ a₂) (ht : tRem W hd = some 0)
    (ht₃ : tRem W (hd ++ es ++ ins) = some 0)
    (T1 : Tr) (h0 : T1.counter = 0) (xT : Fp2)
    (hE : (hd ++ es).drop (a₂ - 1)
      = (opTrace H T1 (Link.stpsOps (s2C ms rs w2 (idxCnt s.checks s.checks) xT))).map (keyE kk off))
    (hokS : Link.StpOK (fun c => W (c + off kk)) 0 (s2C ms rs w2 (idxCnt s.checks s.checks) xT))
    (t4 : Tr) (c3 : UInt64) (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hF3 : ins ++ bat = (opTrace H t4 (Link.stpsOps (t3StpsC pt gens ++ batStpsC (1 + 2 * s.checks)))).map
      (keyE kk off))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) c3 (t3StpsC pt gens ++ batStpsC (1 + 2 * s.checks)))
    (hins : ins.length = 1 + 2 * s.checks) (hgl : gens.length = s.checks) :
    (fL (jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP) (hd ++ es ++ ins).length
        (jfBatLabC kk)).readAll (hd ++ es ++ ins ++ bat ++ Z)
      = some (hdRd (fpB [ms])
          (((T1.absorb H (ascii "joint-classifier-fold-target") (fpB [xT])).absorb H
            (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).1
          rs
          (foldDigs H rs
            (((T1.absorb H (ascii "joint-classifier-fold-target") (fpB [xT])).absorb H
              (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).2)
          w2.toList
          (Link.sqDs H ((runOps H (((T1.absorb H (ascii "joint-classifier-fold-target") (fpB [xT])).absorb H
              (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).2
              (Link.stpsOps (foldStps (foldAbC rs)))).absorb H
            (ascii "joint-classifier-w2-root-before-source-columns") w2.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H ((runOps H t4 (Link.stpsOps (t3StpsC pt gens))).absorb H
            (ascii "joint-classifier-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))])
    := by
  set Jf := jfJC U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP with hJf
  obtain ⟨hRn, hRm, hRl0, hRlf, hRlW, hRw, hRwJ⟩ := jfJC_rdH U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP
  obtain ⟨-, hBm, hBl, hBw⟩ := jfJC_rdB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP (jfBatLabC kk)
  -- the head's reading
  have hcH := readHC H Jf.R₂h W kk off T1 h0 ms rs w2 (idxCnt s.checks s.checks) xT kr hkrr (hd ++ es) ins (a₂ - 1)
    hE hokS hRn hRm hRl0 hRlf hRlW hRw hRwJ
  have ha21 : a₂ - 1 + 1 = a₂ := by omega
  rw [ha21, List.drop_left' hhd, show hd ++ es ++ ins = hd ++ (es ++ ins) from List.append_assoc _ _ _,
    List.drop_left' hhd] at hcH
  -- the BAT's reading
  have hcB := readBC H (Jf.R₃ (jfBatLabC kk)) W kk off t4 c3 hc4 pt gens (1 + 2 * s.checks) (by rw [hgl])
    (ins ++ bat) 0 (by rw [List.drop_zero]; exact hF3) hok3 (by show 1 ≤ kr + 3 - (kr + 2); omega) hBm hBl hBw
  rw [Nat.zero_add, show (ins ++ bat).drop (1 + 2 * s.checks) = bat by rw [List.drop_left' hins]] at hcB
  have hcBZ := cRd_frz (Jf.R₃ (jfBatLabC kk)) W bat Z hcB (by
    rw [rdOut_length]
    show kr + 3 - (kr + 2) ≤ _
    simp [rsBC])
  -- the executable's digests
  set T1' := T1.absorb H (ascii "joint-classifier-fold-target") (fpB [xT]) with hT1'
  have he1 : es = (opTrace H T1' (Link.stpsOps (rdStps (rsHC ms rs w2 (idxCnt s.checks s.checks))))).map
      (keyE kk off) := by
    have h1 : es = ((hd ++ es).drop (a₂ - 1)).drop 1 := by
      rw [List.drop_drop, show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]
    rw [h1, hE, s2C_rsHC, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "joint-classifier-fold-target") (fpB [xT])
      :: Link.stpsOps (rdStps (rsHC ms rs w2 (idxCnt s.checks s.checks))))).map (keyE kk off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  have hab : AbOnly (t3StpsC pt gens) := abOnly_t3C pt gens
  have hl3 : (opTrace H t4 (Link.stpsOps (t3StpsC pt gens))).length = 1 + 2 * s.checks := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3StpsC_length, hgl]
  set t4' := runOps H t4 (Link.stpsOps (t3StpsC pt gens)) with ht4'
  have hbat : bat = (opTrace H t4' (Link.stpsOps (rdStps (rsBC (1 + 2 * s.checks))))).map (keyE kk off) := by
    have h1 : bat = (ins ++ bat).drop (1 + 2 * s.checks) := by rw [List.drop_left' hins]
    rw [h1, hF3, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStpsC_rsBC]
  have hrd : rdOut (rsHC ms rs w2 (idxCnt s.checks s.checks)) es ++ rdOut (rsBC (1 + 2 * s.checks)) bat
      = hdRd (fpB [ms])
          ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).1
          rs
          (foldDigs H rs ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum") (fpB [ms])).squeeze H).2)
          w2.toList
          (Link.sqDs H ((runOps H ((T1'.absorb H (ascii "joint-classifier-fold-mask-sum")
              (fpB [ms])).squeeze H).2 (Link.stpsOps (foldStps (foldAbC rs)))).absorb H
            (ascii "joint-classifier-w2-root-before-source-columns") w2.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H (t4'.absorb H (ascii "joint-classifier-w2-bat-weights")
            (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))] := by
    conv_lhs => rw [he1, hbat]
    rw [rdHC_exec H kk off ms rs w2 (idxCnt s.checks s.checks) T1', rdBC_exec H kk off (1 + 2 * s.checks) t4', hgl]
  rw [← hrd]
  -- the record's reading
  have hta : (hd ++ es ++ ins ++ bat ++ Z).take a₂ = hd := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = hd ++ (es ++ ins ++ bat ++ Z) by simp only [List.append_assoc]]
    exact List.take_left' hhd
  have ht3 : (hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length = hd ++ es ++ ins := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = (hd ++ es ++ ins) ++ (bat ++ Z) by simp only [List.append_assoc]]
    exact List.take_left' rfl
  have hd3 : (hd ++ es ++ ins ++ bat ++ Z).drop (hd ++ es ++ ins).length = bat ++ Z := by
    rw [show hd ++ es ++ ins ++ bat ++ Z = (hd ++ es ++ ins) ++ (bat ++ Z) by simp only [List.append_assoc]]
    exact List.drop_left' rfl
  have hes : (hd ++ es ++ ins).drop a₂ = es ++ ins := by
    rw [List.append_assoc, List.drop_left' hhd]
  have hlH : (rdOut (rsHC ms rs w2 (idxCnt s.checks s.checks)) es).length = kr + 2 := by
    rw [rdOut_length, rsHC_length, hkrr]
  have hlB : (rdOut (rsBC (1 + 2 * s.checks)) bat).length = 1 := by rw [rdOut_length]; rfl
  unfold LRungP.readAll
  show (if tRem W ((hd ++ es ++ ins ++ bat ++ Z).take a₂) = some 0
      ∧ tRem W ((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length) = some 0 then
    (rdDone (kr + 2) (cRd Jf.R₂h W (((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length).drop a₂))).bind
      (fun ptr => (rdDone 1 (cRd (Jf.R₃ (jfBatLabC kk)) W
        ((hd ++ es ++ ins ++ bat ++ Z).drop (hd ++ es ++ ins).length))).map (fun ρ => ptr ++ ρ))
    else none) = _
  rw [hta, ht3, hd3, hes, hcH, hcBZ]
  simp only [ht, ht₃, and_self, ↓reduceIte, rdDone, hlH, hlB, Option.bind_some, Option.map_some]

end Inst

/-- The component's non-vacuity (gate convention): `rsBC` at width `3` is one round whose steps are the census BAT
label absorb and the three-squeeze run (`batStpsC_rsBC`), and that round's reading off "absorb, three squeezes (digests
1, 2, 3)" is the label message with the three digests; with width `2` the reading differs (failure control). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := batStpsC 3 = rdStps (rsBC 3)
  honestAccepts _ := rdOut (rsBC 3) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 1), (TItem.squeeze 1, 2),
      (TItem.squeeze 2, 3)] = [(ascii "scalar,ordered-source-and-u", [1, 2, 3])]
    ∧ rdOut (rsBC 2) [(TItem.absorb [1] [5], (0 : ℕ)), (TItem.squeeze 0, 1), (TItem.squeeze 1, 2),
      (TItem.squeeze 2, 3)] ≠ [(ascii "scalar,ordered-source-and-u", [1, 2, 3])]

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), batStpsC_rsBC 3, by simp [rdOut, rsBC], by simp [rdOut, rsBC]⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBHrC
