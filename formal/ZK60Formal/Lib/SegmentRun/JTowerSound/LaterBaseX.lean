/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L10 (record item 2c): **BASE's
final state at the executable's reading.**

`LaterBase.lbaseSt` is BASE's state on digest transcripts; after its two rounds it is `BaseRung.col_round`'s
acceptance event (the claim check and every column check at the drawn positions). `verifyBase_ok_iff_J2`
(`B6bTowerExecSpec.lean`) reads the program's acceptance as that event for `baseRungOf` (the coefficient-form RS
encoder at `evalPt`, the claim the incoming weights' functional) at the OPENED columns' values. Here BASE's reading of
the executable's run is written out (`bRd`: round 0 the targets absorb `[T, Mt]` with `λ`'s squeeze output, round 1
the masked message and pads, as the tail's extended message, with the position outputs), J's two BASE decoders are
given (`gMtB`: the mask target, the second word of round 0's message; `gRB`: the responses, word `i` of round 1's
message), and BASE's state at the executable's reading is shown to hold on an accepting `verifyBase`, given the two
column links (the extracted data and mask rows at the drawn positions are the opened columns' values: the extraction
facts, outside the extraction-failure events; they name values, not the conclusion). This is the L8 pattern
(`LaterRd`) on `baseT0`/`baseT1`: `λ` and the positions are read by position off the transcript.

**What is proved.**
* `gMtB_fpB`, `gRB_fpB` (J's BASE decoders on the absorbed bytes are the absorbed values, in `K`);
* `bRd` (BASE's reading of the executable's run), `bRdC` (the code's BASE reader with J's decoders),
  `lamB_bRd` (`λ` read by the code is `challenge_fp2` of `λ`'s output), `posB_bRd` (the positions read by the code
  are `idxOf` of the position outputs);
* `bpos_len` (an accepting BASE draws `checks` positions);
* **`lbase_exec`**: on `verifyBase … = some t`, `lbaseSt (bRdC …) HB dat x (dRd id (bRd …))` holds, when BASE's
  rung is `baseRungOf` at BASE's shape and weights (`hH`), the statement's target is the batch's (`hT`) and the
  column links hold (`hD`, `hM`).
Premises: the shape's numbers (`hw`, `hq`: width and pads; `hc`: at least one check; `hnQ`: the code's index
budget), `hU`, `hbij` (the reading of pairs). No probability bound; no premise carrying the conclusion.

Witness (`nonVacuity`): the targets message `fpB [0, 1]` has two 16-byte words and the word `gMtB` reads is the
second value's bytes.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgt
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterBase

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (drawField_eq)
open ZK60.Circuit (GF gP)

/-! ## 1. J's BASE decoders -/

section Dec

variable {K : Type} [Field K] [Algebra GF K] (U : K)

/-- **J's BASE mask-target decoder**: the second `Fp2` of round 0's message (the targets absorb `[T, Mt]`), in `K`. -/
def gMtB (b : List UInt8) : K := (Fp2.fromBytes (b.drop 16)).toK U

/-- **J's BASE response decoder**: value `i` is `Fp2::from_bytes` of the `i`-th 16-byte word of round 1's extended
message (the masked message, then the pads), in `K`. -/
def gRB (n Q : ℕ) (b : List UInt8) : Fin (n + Q) → K := fun i => (Fp2.fromBytes (b.drop (16 * (i : ℕ)))).toK U

theorem gMtB_fpB (a c : Fp2) (hc : c.Canon) : gMtB U (fpB [a, c]) = c.toK U := by
  unfold gMtB fpB
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.drop_left' (Fp2.toBytes_length a), Fp2.fromBytes_toBytes c hc]

theorem gRB_fpB (msg pads : List Fp2) (hc : ∀ a ∈ msg ++ pads, a.Canon) :
    gRB U msg.length pads.length (fpB msg ++ fpB pads) = respVec U msg pads := by
  funext i
  have hi : (i : ℕ) < (msg ++ pads).length := by rw [List.length_append]; exact i.isLt
  unfold gRB respVec fpB
  rw [← List.flatMap_append, drop_flatMap_toBytes, List.drop_eq_getElem_cons hi, List.flatMap_cons,
    Fp2.fromBytes_append _ _ (Fp2.toBytes_length _), Fp2.fromBytes_toBytes _ (hc _ (List.getElem_mem hi)),
    getD_eq_get _ _ _ hi]

end Dec

/-! ## 2. BASE's reading of the executable's run -/

section Rd

variable (H : HIn → Dig)

/-- **BASE's reading of the executable's run**: round 0 the targets message `[T, Mt]` with `λ`'s squeeze output
(after `baseT0`); round 1 the masked message and pads (the tail's message extended by the masked-message absorb) with
`m2` position outputs (after `baseT1`). -/
def bRd (s : Shp) (root : Dig) (b : Batch) (p : BaseP) (m2 : ℕ) : List (List UInt8 × List Dig) :=
  [(fpB [b.target, p.maskTarget], [((baseT0 H s root b p).squeeze H).1]),
    (fpB p.msg ++ fpB p.pads, Link.sqDs H (baseT1 H ((baseT0 H s root b p).squeeze H).2 p) m2)]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The code's BASE reader with J's decoders**: `λ` one `challenge_fp2`, the positions `challenge_indices(checks,
2^codeLog)` from `m2` outputs, the mask target `gMtB`, the responses `gRB` on BASE's width and pads. -/
noncomputable def bRdC (s : Shp) (m2 : ℕ) (hnQ : s.checks ≤ m2 * 4) (n Q : ℕ) :
    LBaseRd K (Fin (2 ^ s.codeLog)) (Fin (n + Q)) (List UInt8) Dg :=
  lbaseRdCode gP (Equiv.ofBijective _ hbij) s.codeLog s.checks m2 hnQ (gMtB U) (gRB U n Q)

/-- **`λ` read by the code is `challenge_fp2` of `λ`'s output**, in `K`. -/
theorem lamB_bRd (s : Shp) (m2 : ℕ) (hnQ : s.checks ≤ m2 * 4) (n Q : ℕ) (m : List UInt8) (d : Dig) :
    (bRdC U hbij s m2 hnQ n Q).lamB [(m, [halves d])] = (challengeFp2Of d).toK U := by
  rw [challengeFp2Of_toK U hbij]
  rfl

/-- **The positions read by the code are `idxOf` of the position outputs** (as numbers). -/
theorem posB_bRd (s : Shp) (m2 : ℕ) (hnQ : s.checks ≤ m2 * 4) (n Q : ℕ) (e₀ : List UInt8 × List Dg)
    (m : List UInt8) (ds : List Dig) (hds : ds.length = m2) (q : Fin s.checks) :
    (((bRdC U hbij s m2 hnQ n Q).posB [e₀, (m, ds.map halves)] q : Fin (2 ^ s.codeLog)) : ℕ)
      = (Link.idxOf (2 ^ s.codeLog) s.checks ds).getD q 0 :=
  Link.idxCode_sqDs s.codeLog hnQ ds hds q

variable (tags : Role → MTag)

/-- **An accepting BASE draws `checks` positions.** -/
theorem bpos_len (s : Shp) (t1 : Tr) (p : BaseP) (pos : List ℕ) (t : Tr) (hc : 0 < s.checks)
    (hpos : (baseT1 H t1 p).challengeIndices H s.checks s.domain = some (pos, t)) : pos.length = s.checks := by
  rw [challengeIndices_idxOf H _ s.checks s.domain pos t hc hpos, Link.idxOf_length, Link.sqDs_length]
  have := (idxCnt_bounds s.checks s.checks hc (by omega)).1
  omega

/-- **BASE's final state at the executable's reading.** On an accepting `verifyBase` (terminal transcript `t`),
BASE's state after its two rounds, read by the code's reader with J's decoders at the executable's reading `bRd`,
holds: the claim check `claim r = Mt + λ·T` and every column check `λ·d₀(J q) + m(J q) = enc r (J q)`. Premises:
BASE's rung is `baseRungOf` at BASE's width `n`, pads `Q` and incoming weights (`hH`); the statement's target is the
batch's (`hT`); the extracted data and mask rows at the drawn positions are the opened columns' values (`hD`, `hM`,
the column links). -/
theorem lbase_exec (hU : U ^ 2 = algebraMap GF K 7) {Sx : Type} (s : Shp) (root : Dig) (b : Batch) (p : BaseP)
    (t : Tr) (hacc : verifyBase H tags s root b p = some t) (n Q e : ℕ) (hn : 0 < n) (hw : s.width = n)
    (hq : s.pads = Q) (hc : 0 < s.checks) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (HB : Sx → BaseRung K (Fin (2 ^ s.codeLog)) (Fin (n + Q))) (dat : Sx → LBaseData K (Fin (2 ^ s.codeLog)))
    (x : Sx) (hH : HB x = baseRungOf n Q s.codeLog e hn (wK U b.weights n)) (hT : (dat x).T = b.target.toK U)
    (hD : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat x).d₀ ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.d.toK U)
    (hM : ∀ (q : Fin s.checks) (c : BaseCol), p.cols[(q : ℕ)]? = some c →
      (dat x).m ((bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q).posB
        (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) q) = c.m.toK U) :
    lbaseSt (bRdC U hbij s (idxCnt s.checks s.checks) hnQ n Q) HB dat x
      (dRd id (bRd H s root b p (idxCnt s.checks s.checks))) := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := (verifyBase_eq_some_iff H tags s root b p t).mp hacc
  have h1 : p.msg.length = n := hl.1.trans hw
  have h2 : p.pads.length = Q := hl.2.trans hq
  subst h1 h2
  obtain ⟨-, hmc, lam, t1, pos, hd, -, hcan, hpos, hlen, -, hcl, hcols⟩ :=
    (verifyBase_ok_iff_J2 H tags U hU (fun a b ha hb h => Fp2.toK_injective U hU ha hb h) s root b p t hn e).mp hacc
  obtain ⟨rfl, rfl⟩ := drawField_eq H _ _ lam t1 hd
  have hall : ∀ c ∈ p.msg ++ p.pads, c.Canon := fun c h' => (canon_iff c).mp (List.all_eq_true.mp hcan c h')
  set d0 := ((baseT0 H s root b p).squeeze H).1 with hd0
  set ds := Link.sqDs H (baseT1 H ((baseT0 H s root b p).squeeze H).2 p) (idxCnt s.checks s.checks) with hds
  have hτ : dRd id (bRd H s root b p (idxCnt s.checks s.checks)) = [(fpB [b.target, p.maskTarget], [halves d0]),
      (fpB p.msg ++ fpB p.pads, ds.map halves)] := rfl
  rw [hτ] at hD hM ⊢
  have hresp : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).respB
      [(fpB [b.target, p.maskTarget], [halves d0]), (fpB p.msg ++ fpB p.pads, ds.map halves)]
      = respVec U p.msg p.pads := gRB_fpB U p.msg p.pads hall
  have hmt : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).mtB [(fpB [b.target, p.maskTarget], [halves d0])]
      = p.maskTarget.toK U := gMtB_fpB U b.target p.maskTarget ((canon_iff _).mp hmc)
  have hlam := lamB_bRd U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length (fpB [b.target, p.maskTarget]) d0
  have hposE : pos = Link.idxOf s.domain s.checks ds := challengeIndices_idxOf H _ s.checks s.domain pos t hc hpos
  have hpl : pos.length = s.checks := bpos_len H s _ p pos t hc hpos
  rw [lbaseSt_two]
  refine ⟨?_, fun q => ?_⟩
  · rw [hresp, hmt, hlam, hH, hT]
    exact hcl
  · have hq : (q : ℕ) < pos.length := by rw [hpl]; exact q.isLt
    have hqc : (q : ℕ) < p.cols.length := by rw [← hlen]; exact hq
    have hcq : p.cols[(q : ℕ)]? = some p.cols[(q : ℕ)] := List.getElem?_eq_getElem hqc
    have hmem : (pos[(q : ℕ)], p.cols[(q : ℕ)]) ∈ List.zip pos p.cols := by
      rw [List.mem_iff_getElem]
      exact ⟨q, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
    obtain ⟨hgeo, heq⟩ := hcols _ hmem
    have hpq : (bRdC U hbij s (idxCnt s.checks s.checks) hnQ p.msg.length p.pads.length).posB
        [(fpB [b.target, p.maskTarget], [halves d0]), (fpB p.msg ++ fpB p.pads, ds.map halves)] q
        = ⟨pos[(q : ℕ)], hgeo.2.2.2.1⟩ := by
      apply Fin.ext
      rw [posB_bRd U hbij s (idxCnt s.checks s.checks) hnQ _ _ _ _ ds (Link.sqDs_length H _ (idxCnt s.checks s.checks)) q]
      show _ = pos[(q : ℕ)]
      rw [← getD_eq_get pos q 0 hq, hposE]
      rfl
    rw [hD q _ hcq, hM q _ hcq, hlam, hresp, hH, hpq]
    exact heq hgeo.2.2.2.1

end Rd

end ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX

open ZK60.Exec ZK60.Lib.SegmentRun.JTower

/-- The component's non-vacuity (gate convention): the targets message `fpB [0, 1]` is two 16-byte words, and the word
`gMtB` reads (after the first `16` bytes) is the second value's bytes (the mask target's), not the first's. No
probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (fpB [Fp2.zero, Fp2.one]).length = 32
  honestAccepts _ := (fpB [Fp2.zero, Fp2.one]).drop 16 = Fp2.one.toBytes

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ?_, ?_⟩
  · show (fpB [Fp2.zero, Fp2.one]).length = 32
    rw [fpB_length]
    rfl
  · show (fpB [Fp2.zero, Fp2.one]).drop 16 = Fp2.one.toBytes
    unfold fpB
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.drop_left' (Fp2.toBytes_length _)]

end ZK60.Lib.SegmentRun.JTowerSound.LaterBaseX
