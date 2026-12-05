/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L11 (record item 2): **J's
later-rung instance `ljRung`**, built (not assumed), with the switch's read-outs and the encoder proved.

`LaterHw.hW_out` / `hWB_out` (the outgoing weights ARE the next claim) and `LaterRd.readAll_exec`,
`LaterTgt.nextT_exec` take the rung's reader and switch as premises: the switch read-outs (`hsrc`, `huw`), the encoder
at each position the code's coefficient form (`hencS`, `hencU`), the code's reader (`hk`, `hm2`, `ht`, `hM`, `hl0`,
`hlf`, `hlN`, `hlB`; `hp`, `heF`, `hgM`, `hgR`, `hdec`). Here `ljRung` is ONE `LRungP` for a later rung of J on its
source shape `s` (W2 → W3 on `G.w2`, W3 → BASE on `G.w3`): coordinates `μ := Fin (width + pads)` (message words,
then pads), the next message read by cell number (`ν := ℕ`), the encoder `encLin (ptsK codeLog) (coefForm hn)` (the
RS coefficient form at `evalPt`), the source read-out `ljSrc` (coordinate `i` is cell `i`), the U part `ljUp` (U's
`maskWords` words at cells `width + pads + i`, zeros up to `width`, U's pads at cells `width + pads + maskWords + l`),
`ljUw` (U's word `j` is coordinate `j`), J's decoders (`gMJ`, `gRJ`, `dec = id`), the code's derivations (`p = gP`,
`eF` the reading of pairs, `t = checks` positions from `idxCnt` squeezes) and the keyed labels `ljLab`. The chain data
(`W`, `a`, `a₃`, `e`, `B`, the key, the statement reader `xOf`) are parameters.

**What is proved.**
* `encCo_congr`; `ljSrc_col`, `ljUw_up`, `ljEnc_src`, `ljEnc_up` (the read-outs and the coefficient form, for EVERY
  next message `Y`);
* `ljRung_src`, `ljRung_uw`, `ljRung_encS`, `ljRung_encU`: `hsrc`, `huw`, `hencS`, `hencU` at `ljRung` for every `Y`
  (premises: `maskWords ≤ width`, `width < 2^64`);
* `ljRung_rd`: the code's reader premises of `readAll_exec` (`hm2`, `ht`, `hM`, `hl0`, `hlf`, `hlN`, `hlB`) and of
  `nextT_exec` (`hp`, `heF`, `hgM`, `hgR`, `hdec`) hold at `ljRung` by construction;
* **`ljRung_hW`** (`hW_out` at `ljRung`, the next message the next rung's cells `cellY nxt colOf' X`) and
  **`ljRung_hWB`** (`hWB_out` at `ljRung`, the next message BASE's cells `v ∘ colB`): the outgoing weights' claim is
  the model's `nextVal`, with no switch or encoder premise left.

Witness (`nonVacuity`): J's installed W2 and W3 shapes (`laterV2`) meet `ljRung`'s shape premises (`0 < width`,
`maskWords ≤ width`, `width < 2^64`, `0 < checks`), and the U part of a three-cell message at `n = 2`, `Q = 1`,
`mw = 1` reads U's word at coordinate `0`, a zero at `1` and U's pad at `2`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBaseX
import ZK60Formal.JBlockInst

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterJ

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterNext
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. The switch's read-outs -/

section Sw

variable {K : Type} [Field K]

/-- **The coordinate of data cell `i`** (`i < width`: coordinate `i`). -/
def ljCol (n Q : ℕ) (hn : 0 < n) (i : ℕ) : Fin (n + Q) := ⟨i % (n + Q), Nat.mod_lt _ (by omega)⟩

/-- **The source read-out**: coordinate `i` (message words, then pads) is cell `i` of the next message. -/
def ljSrc (n Q : ℕ) (Y : ℕ → K) : Fin (n + Q) → K := fun i => Y i

/-- **The U part**: U's `mw` words at cells `n + Q + i`, zeros up to `n`, U's pads at cells `n + Q + mw + l`. -/
def ljUp (n Q mw : ℕ) (Y : ℕ → K) : Fin (n + Q) → K := fun i =>
  if (i : ℕ) < mw then Y (n + Q + i) else if (i : ℕ) < n then 0 else Y (n + Q + mw + ((i : ℕ) - n))

/-- **U's words**: word `j` is coordinate `j`. -/
def ljUw (n Q : ℕ) (v : Fin (n + Q) → K) (j : ℕ) : K := if h : j < n + Q then v ⟨j, h⟩ else 0

theorem ljSrc_col (n Q : ℕ) (hn : 0 < n) (Y : ℕ → K) (i : ℕ) (hi : i < n) : ljSrc n Q Y (ljCol n Q hn i) = Y i := by
  unfold ljSrc ljCol
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega)]

theorem ljUw_up (n Q mw : ℕ) (hmw : mw ≤ n) (Y : ℕ → K) (j : ℕ) (hj : j < mw) :
    ljUw n Q (ljUp n Q mw Y) j = Y (n + Q + j) := by
  unfold ljUw ljUp
  simp only [show j < n + Q by omega, hj, ↓reduceDIte, ↓reduceIte]

/-- `encCo` reads only its first `m` message coefficients and first `P` pads. -/
theorem encCo_congr (z dz : K) (m P : ℕ) (c c' pd pd' : ℕ → K) (hc : ∀ i < m, c i = c' i)
    (hp : ∀ l < P, pd l = pd' l) : encCo z dz m P c pd = encCo z dz m P c' pd' := by
  unfold encCo
  have h1 : ∑ i ∈ range m, z ^ i * c i = ∑ i ∈ range m, z ^ i * c' i :=
    sum_congr rfl fun i hi => by rw [hc i (mem_range.mp hi)]
  have h2 : ∑ l ∈ range P, z ^ l * pd l = ∑ l ∈ range P, z ^ l * pd' l :=
    sum_congr rfl fun l hl => by rw [hp l (mem_range.mp hl)]
  rw [h1, h2]

variable [Algebra GF K]

/-- **The encoder on the source read-out is the code's coefficient form** at `evalPt`: message cells `Y 0 … Y (n−1)`,
pads `Y n …`. -/
theorem ljEnc_src (c n Q : ℕ) (hn : 0 < n) (hn64 : n < 2 ^ 64) (Y : ℕ → K) (j : Fin (2 ^ c)) :
    encLin (Q := Q) (ptsK c) (coefForm (F := K) hn) (ljSrc n Q Y) j
      = encCo (algebraMap GF K (evalPt c j).toGF) (divK n (evalPt c j)) n Q Y (fun l => Y (n + l)) := by
  rw [encLin_coefForm, divK_eq n _ hn64]
  refine encCo_congr _ _ n Q _ _ _ _ (fun i hi => ?_) (fun l hl => ?_)
  · simp only [hi, ↓reduceDIte]
    rfl
  · simp only [hl, ↓reduceDIte]
    rfl

/-- **The encoder on the U part is the code's coefficient form of U** (`mw` words, `Q` pads) with the vanishing factor
at `n` (`generator_weights` encodes U with the source's `zⁿ − 1`), when `mw ≤ n`. -/
theorem ljEnc_up (c n Q mw : ℕ) (hn : 0 < n) (hn64 : n < 2 ^ 64) (hmw : mw ≤ n) (Y : ℕ → K) (j : Fin (2 ^ c)) :
    encLin (Q := Q) (ptsK c) (coefForm (F := K) hn) (ljUp n Q mw Y) j
      = encCo (algebraMap GF K (evalPt c j).toGF) (divK n (evalPt c j)) mw Q (fun i => Y (n + Q + i))
        (fun l => Y (n + Q + mw + l)) := by
  rw [encLin_coefForm, divK_eq n _ hn64]
  unfold encCo
  congr 1
  · rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le mw) hmw, ← range_eq_Ico]
    have h0 : ∑ i ∈ Ico mw n, ptsK c j ^ i
        * (if h : i < n then ljUp n Q mw Y (Fin.castAdd Q ⟨i, h⟩) else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      simp only [h2, ↓reduceDIte, ljUp, Fin.val_castAdd, show ¬ (i < mw) by omega, ↓reduceIte, mul_zero]
    rw [h0, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [show i < n by omega, ↓reduceDIte, ljUp, Fin.val_castAdd, hi', ↓reduceIte]
    try rfl
  · congr 1
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    simp only [hl', ↓reduceDIte, ljUp, Fin.val_natAdd, show ¬ (n + l < mw) by omega, show ¬ (n + l < n) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    try rfl

end Sw

/-! ## 2. The instance -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The keyed labels of a later rung's head rounds**: the U sum, the `k` fold rounds, the next root. -/
def ljLab (kk : Option Dig) (k i : ℕ) : List UInt8 :=
  keyBytes kk ++ (if i = 0 then ascii "b6b-later-fold-u-sum" else if i ≤ k then ascii "b6b-source-fold-round"
    else ascii "b6b-later-bind-next-before-old-positions")

/-- **J's later rung on source shape `s`** (built): the code's derivations, the binary rung with the RS
coefficient-form encoder at `evalPt`, the switch's read-outs `ljSrc`/`ljUp`/`ljUw`, J's decoders, every head round a
message with the keyed labels `ljLab`; the chain data are parameters. -/
noncomputable def ljRung {Sx : Type} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (e B : ℕ) (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx) :
    LRungP K (Fin (s.width + s.pads)) ℕ (List UInt8) Sx where
  p := gP
  eF := Equiv.ofBijective _ hbij
  h := s.codeLog
  k := s.rowVars
  t := s.checks
  m2 := idxCnt s.checks s.checks
  hnQ := hnQ
  gM := gMJ U
  gR := gRJ U
  enc := encLin (ptsK s.codeLog) (coefForm hn)
  e := e
  uw := ljUw s.width s.pads
  src := ljSrc s.width s.pads
  upart := ljUp s.width s.pads s.maskWords
  B := B
  W := W
  a := a
  a₃ := a₃
  hasMsg := fun _ => true
  lab := ljLab kk s.rowVars
  labB := keyBytes kk ++ ascii "b6b-later-bat-weights"
  dec := id
  xOf := xOf

variable {Sx : Type} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4) (e B : ℕ)
  (W : UInt64 → ℕ) (a a₃ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → Sx)

/-- `hsrc` at `ljRung`, for every next message. -/
theorem ljRung_src (Y : ℕ → K) :
    ∀ i < s.width, (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).src Y (ljCol s.width s.pads hn i) = Y i :=
  fun i hi => ljSrc_col s.width s.pads hn Y i hi

/-- `huw` at `ljRung`, for every next message (U's words fit in the width). -/
theorem ljRung_uw (hmw : s.maskWords ≤ s.width) (Y : ℕ → K) :
    ∀ j < 1 + 2 * (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).k,
      (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).uw ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).upart Y) j
        = Y (s.width + s.pads + j) :=
  fun j hj => ljUw_up s.width s.pads s.maskWords hmw Y j hj

/-- `hencS` at `ljRung`, for every next message. -/
theorem ljRung_encS (h64 : s.width < 2 ^ 64) (Y : ℕ → K) (j : Fin (2 ^ (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).h)) :
    (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).enc ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).src Y) j
      = encCo (algebraMap GF K (evalPt s.codeLog j).toGF) (divK s.width (evalPt s.codeLog j)) s.width s.pads Y
        (fun l => Y (s.width + l)) :=
  ljEnc_src s.codeLog s.width s.pads hn h64 Y j

/-- `hencU` at `ljRung`, for every next message. -/
theorem ljRung_encU (h64 : s.width < 2 ^ 64) (hmw : s.maskWords ≤ s.width) (Y : ℕ → K)
    (j : Fin (2 ^ (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).h)) :
    (ljRung U hbij s hn hnQ e B W a a₃ kk xOf).enc ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).upart Y) j
      = encCo (algebraMap GF K (evalPt s.codeLog j).toGF) (divK s.width (evalPt s.codeLog j)) s.maskWords s.pads
        (fun i => Y (s.width + s.pads + i)) (fun l => Y (s.width + s.pads + s.maskWords + l)) :=
  ljEnc_up s.codeLog s.width s.pads s.maskWords hn h64 hmw Y j

/-- **The code's reader premises hold at `ljRung` by construction**: those of `LaterRd.readAll_exec` (`hm2`, `ht`,
`hM`, `hl0`, `hlf`, `hlN`, `hlB`) and of `LaterTgt.nextT_exec` (`hp`, `heF`, `hgM`, `hgR`, `hdec`). -/
theorem ljRung_rd :
    let L := ljRung U hbij s hn hnQ e B W a a₃ kk xOf
    L.m2 = idxCnt s.checks s.checks ∧ L.t = s.checks ∧ L.k = s.rowVars ∧ L.h = s.codeLog
      ∧ (∀ i, i < L.k + 2 → L.hasMsg i = true)
      ∧ L.lab 0 = keyBytes kk ++ ascii "b6b-later-fold-u-sum"
      ∧ (∀ i, 1 ≤ i → i ≤ L.k → L.lab i = keyBytes kk ++ ascii "b6b-source-fold-round")
      ∧ L.lab (L.k + 1) = keyBytes kk ++ ascii "b6b-later-bind-next-before-old-positions"
      ∧ L.labB = keyBytes kk ++ ascii "b6b-later-bat-weights"
      ∧ L.p = gP ∧ HEq L.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij) ∧ L.gM = gMJ U ∧ L.gR = gRJ U
      ∧ L.dec = id := by
  intro L
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun i h1 h2 => ?_, ?_, rfl, rfl, HEq.rfl, rfl, rfl, rfl⟩
  · show ljLab kk s.rowVars 0 = _
    simp [ljLab]
  · show ljLab kk s.rowVars i = _
    have h2' : i ≤ s.rowVars := h2
    simp [ljLab, show i ≠ 0 by omega, h2']
  · show ljLab kk s.rowVars (s.rowVars + 1) = _
    simp [ljLab]

variable (hU : U ^ 2 = algebraMap GF K 7)
include hU

/-- **`hW` of `rung_hand` at `ljRung`** (`hW_out` with every switch and encoder premise discharged): the next rung's
message is the next rung's cells `cellY nxt colOf' X`; for every statement, reading and next table, the outgoing
weights' claim is the model's `nextVal`. Premises: the shape (`hgeo`, `hrows`, `hmw`, `h64`) and the incoming batch
(`hin`). -/
theorem ljRung_hW (gY : List UInt8 → ℕ → K) (nttLog : ℕ) (nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hrows : s.rows ≤ 2 ^ s.rowVars)
    (hmw : s.maskWords ≤ s.width) (h64 : s.width < 2 ^ 64) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {k' : ℕ} {μ' : Type} [Fintype μ'] [DecidableEq μ'] (colOf' : ℕ → μ') :
    ∀ x r (X : (Fin k' → Bool) → μ' → K),
      (∑ b, ∑ c, batchWt U (outB U hbij (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) gY nttLog s nxt (bIn x) r)
          (rowBits k') colOf' b c * X b c)
        = ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).lG
            (fun x => batchWt U (bIn x) (rowBits s.rowVars) (ljCol s.width s.pads hn)) x).nextVal
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).eps ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).rho ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (cellY nxt colOf' X)
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).pos ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).beta
            ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r)) :=
  hW_out U hU hbij (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) gY nttLog s nxt hgeo rfl rfl hrows
    (ljCol s.width s.pads hn) bIn hin colOf' (cellY nxt colOf')
    (fun _ => ljRung_src U hbij s hn hnQ e B W a a₃ kk xOf _)
    (fun _ => ljRung_uw U hbij s hn hnQ e B W a a₃ kk xOf hmw _)
    (fun _ => ljRung_encS U hbij s hn hnQ e B W a a₃ kk xOf h64 _)
    (fun _ => ljRung_encU U hbij s hn hnQ e B W a a₃ kk xOf h64 hmw _)

/-- **`hW` of `base_hand` at `ljRung`** (`hWB_out` with every switch and encoder premise discharged): BASE's message
is BASE's cells `v ∘ colB`; for every statement, reading and BASE message, BASE's claim `claimOut` is the model's
`nextVal`. -/
theorem ljRung_hWB (gY : List UInt8 → ℕ → K) (nttLog : ℕ) (nxt : Shp) (hgeo : s.codeLog ≤ nttLog
      ∧ s.width + s.pads + s.maskWords + s.pads ≤ nxt.rows * nxt.width) (hrows : s.rows ≤ 2 ^ s.rowVars)
    (hmw : s.maskWords ≤ s.width) (h64 : s.width < 2 ^ 64) (bIn : Sx → Batch)
    (hin : ∀ x, (bIn x).rows = s.rows ∧ (bIn x).width = s.width ∧ (bIn x).weights.length = s.rows * s.width
      ∧ ∀ a ∈ (bIn x).weights, a.Canon)
    {μB : Type} (colB : ℕ → μB) :
    ∀ x r (v : μB → K), claimOut U hbij (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) gY nttLog s nxt bIn colB (x, r) v
      = ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).lG
            (fun x => batchWt U (bIn x) (rowBits s.rowVars) (ljCol s.width s.pads hn)) x).nextVal
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).eps ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).rho ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (fun n => v (colB n))
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).pos ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r))
          (((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).rd gY).beta
            ((ljRung U hbij s hn hnQ e B W a a₃ kk xOf).ldr r)) :=
  hWB_out U hU hbij (ljRung U hbij s hn hnQ e B W a a₃ kk xOf) gY nttLog s nxt hgeo rfl rfl hrows
    (ljCol s.width s.pads hn) bIn hin colB (fun v n => v (colB n))
    (fun _ => ljRung_src U hbij s hn hnQ e B W a a₃ kk xOf _)
    (fun _ => ljRung_uw U hbij s hn hnQ e B W a a₃ kk xOf hmw _)
    (fun _ => ljRung_encS U hbij s hn hnQ e B W a a₃ kk xOf h64 _)
    (fun _ => ljRung_encU U hbij s hn hnQ e B W a a₃ kk xOf h64 hmw _)

end Inst

end ZK60.Lib.SegmentRun.JTowerSound.LaterJ

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterJ

open ZK60.Exec ZK60.B6b ZK60.B6b.TowerExec ZK60.Circuit ZK60.J.Blk

/-- The component's non-vacuity (gate convention): J's installed W2 and W3 shapes (`laterV2`) meet `ljRung`'s shape
premises (`0 < width`, `maskWords ≤ width`, `width < 2^64`, `0 < checks`), and the U part of the message
`Y n = n + 1` over `GF` at `n = 2`, `Q = 1`, `mw = 1` reads U's word `Y 3 = 4` at coordinate `0`, a zero at `1` and
U's pad `Y 4 = 5` at `2`. No probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (0 < laterV2.w2.width ∧ laterV2.w2.maskWords ≤ laterV2.w2.width ∧ laterV2.w2.width < 2 ^ 64
      ∧ 0 < laterV2.w2.checks)
    ∧ (0 < laterV2.w3.width ∧ laterV2.w3.maskWords ≤ laterV2.w3.width ∧ laterV2.w3.width < 2 ^ 64
      ∧ 0 < laterV2.w3.checks)
  honestAccepts _ := ljUp 2 1 1 (fun n => ((n + 1 : ℕ) : GF)) 0 = 4 ∧ ljUp 2 1 1 (fun n => ((n + 1 : ℕ) : GF)) 1 = 0
    ∧ ljUp 2 1 1 (fun n => ((n + 1 : ℕ) : GF)) 2 = 5

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩, ?_, ?_, ?_⟩
  · simp [ljUp]
  · simp [ljUp]
  · simp [ljUp]

end ZK60.Lib.SegmentRun.JTowerSound.LaterJ
