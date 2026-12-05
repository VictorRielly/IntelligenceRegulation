/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L20: **the first rung's reading
links of the later rungs' inclusion, at J's first rung `jfJ`** (`LaterIncl.ljSix_exec`'s `hrd` and `hts`).

**What is proved.**
* `cRd_frz`: a scheduled reader that has read all its rounds is frozen on anything appended;
* **`fL_readAll_J`** (`hrd`): on J's accepting chain cut as `hd ++ es ++ ins ++ bat ++ Z` (exactly the tower lane's
  `BatAliveJ.batAlive_J` cut: `hd` the header up to the head's window `a₂`, `es` the head's rounds, `ins` `blockT3`'s
  absorbs, `bat` the BAT round; `Z` anything, e.g. the first four absorbs of W2's `laterT0`), the first rung read as a
  later-shaped record (`LaterW2X.fL` at `jfJ`, BAT window `|hd ++ es ++ ins|`, label `BatAliveJ.jfBatLab kk`) reads
  exactly the executable's head and BAT digests (`ReadJ.readH`, `ReadJ.readB`, `RdExec.rdH_exec`, `RdExec.rdB_exec`,
  the BAT reader frozen on `Z` by `cRd_frz`);
* `wsOf` (the bind draws read back from `θ` as canonical words), **`tsOfJ`** (J's claim-terms reader: the statement's
  accepting claims mapped by `mapShieldClaims`, batched by `claimBatch` at the draws `wsOf θ`), `claimBatch_ws`
  (an accepting `claimBatch` has one canonical draw per claim), **`tsOfJ_eq`** (`hts`: at the tower lane's links `hsrc`,
  `hcb`, `hθ`, `hnw`, the reader returns the executable's terms).
Premises: exactly `batAlive_J`'s chain premises (`hhd`, `ha2`, `ht`, `ht₃`, `hE`, `hokS`, `hF3`, `hok3`, `hins`,
`hm2P`) and `batFin_J`'s `hsrc`/`hcb`/`hθ`/`hnw`/`hx` forms, so one instantiation on the event's chain serves both
lanes. `hcx` of `ljSix_exec` is `batFin_J`'s `hcx` (at `hd = τ.take a₂`). None carries a conclusion.

Witness (`nonVacuity`): `cRd_frz`'s round-count premise holds for the zero-round reader; failure fixture: the one-round
reader `hrdNvR` has NOT read its round on no entries (`cRd hrdNvR []` has `0` rounds), so the premise is a real check. No
probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterIncl
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatAliveJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstTabJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterHrd

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm TermJ keyBytes claimBatch BlockSrc canon canon_iff guard_some_iff)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (fL)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.TermTab (batchCl)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.J.Blk (towerClaims)
open ZK60.HonestClassify (ofK)
open ZK60.Circuit (GF gP)

/-! ## 1. A reader that has read its rounds is frozen -/

/-- **Frozen after its rounds**: a reader that has read `R.n` rounds off `es` reads the same off `es ++ Z`. -/
theorem cRd_frz {D : Type} (R : Rounds) (W : UInt64 → ℕ) (es Z : List (TItem × D))
    {ptr : List (List UInt8 × List D)} {pm : Option (List UInt8)} {ds : List D}
    (h : cRd R W es = some (ptr, pm, ds)) (hn : R.n ≤ ptr.length) :
    cRd R W (es ++ Z) = some (ptr, pm, ds) := by
  unfold cRd at h ⊢
  rw [List.foldl_append, h]
  exact foldl_cRdStep_frozen R W hn Z

/-! ## 2. `hrd`: the first rung's complete reading at `jfJ` -/

section Hrd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
  (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
  (uB : List (QB L × Dig) → SxJ → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
variable (H : HIn → Dig)

/-- **`hrd` at `jfJ`**: on J's accepting chain cut as `hd ++ es ++ ins ++ bat ++ Z` (`batAlive_J`'s cut, then
anything), the first rung read as a later-shaped record reads exactly the executable's head digests and BAT digests. -/
theorem fL_readAll_J (off : Option Dig → UInt64) (P : JSegP) (o : JHd) (hm2P : P.m2 = idxCnt s.checks s.checks)
    (hkrr : o.rung.fold.rounds.length = kr)
    (hd es ins bat Z : List (TItem × Dig)) (hhd : hd.length = a₂) (ha2 : 1 ≤ a₂) (ht : tRem W hd = some 0)
    (ht₃ : tRem W (hd ++ es ++ ins) = some 0)
    (T1 : Tr) (h0 : T1.counter = 0) (xT : Fp2)
    (hE : (hd ++ es).drop (a₂ - 1) = (opTrace H T1 (Link.stpsOps (s2 P o xT))).map (keyE kk off))
    (hokS : Link.StpOK (fun c => W (c + off kk)) 0 (s2 P o xT))
    (t4 : Tr) (c3 : UInt64) (hc4 : t4.counter = c3) (pt : Fp2) (gens : List (ℕ × Fp2 × Fp2))
    (hF3 : ins ++ bat = (opTrace H t4 (Link.stpsOps (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))).map
      (keyE kk off))
    (hok3 : Link.StpOK (fun c => W (c + off kk)) c3 (t3Stps pt gens ++ batStps (1 + 2 * s.checks)))
    (hins : ins.length = 1 + 2 * s.checks) (hgl : gens.length = s.checks) :
    (fL (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP) (hd ++ es ++ ins).length
        (jfBatLab kk)).readAll (hd ++ es ++ ins ++ bat ++ Z)
      = some (hdRd (fpB [o.rung.fold.maskSum])
          (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H (ascii "b6b-source-fold-mask-sum")
            (fpB [o.rung.fold.maskSum])).squeeze H).1
          o.rung.fold.rounds
          (foldDigs H o.rung.fold.rounds
            (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H (ascii "b6b-source-fold-mask-sum")
              (fpB [o.rung.fold.maskSum])).squeeze H).2)
          o.rung.w2Root.toList
          (Link.sqDs H ((runOps H (((T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT])).absorb H
              (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2
              (Link.stpsOps (foldStps (foldAb o)))).absorb H
            (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H ((runOps H t4 (Link.stpsOps (t3Stps pt gens))).absorb H
            (ascii "b6b-w2-bat-weights") (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]) := by
  set Jf := jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP with hJf
  obtain ⟨hRn, hRm, hRl0, hRlf, hRlW, hRw, hRwJ⟩ := jfJ_rdH U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP
  obtain ⟨-, hBm, hBl, hBw⟩ := jfJ_rdB U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP (jfBatLab kk)
  -- the head's reading
  have hcH := readH H Jf.R₂h W kk off T1 h0 P o xT kr hkrr (hd ++ es) ins (a₂ - 1) hE hokS hRn hRm hRl0 hRlf hRlW
    hRw (hRwJ.trans hm2P.symm)
  have ha21 : a₂ - 1 + 1 = a₂ := by omega
  rw [ha21, List.drop_left' hhd, show hd ++ es ++ ins = hd ++ (es ++ ins) from List.append_assoc _ _ _,
    List.drop_left' hhd] at hcH
  -- the BAT's reading
  have hcB := readB H (Jf.R₃ (jfBatLab kk)) W kk off t4 c3 hc4 pt gens (1 + 2 * s.checks) (by rw [hgl])
    (ins ++ bat) 0 (by rw [List.drop_zero]; exact hF3) hok3 (by show 1 ≤ kr + 3 - (kr + 2); omega) hBm hBl hBw
  rw [Nat.zero_add, show (ins ++ bat).drop (1 + 2 * s.checks) = bat by rw [List.drop_left' hins]] at hcB
  have hcBZ := cRd_frz (Jf.R₃ (jfBatLab kk)) W bat Z hcB (by
    rw [rdOut_length]
    show kr + 3 - (kr + 2) ≤ _
    simp [rsB])
  -- the executable's digests
  set T1' := T1.absorb H (ascii "b6b-source-fold-target") (fpB [xT]) with hT1'
  have he1 : es = (opTrace H T1' (Link.stpsOps (rdStps (rsH P o)))).map (keyE kk off) := by
    have h1 : es = ((hd ++ es).drop (a₂ - 1)).drop 1 := by
      rw [List.drop_drop, show a₂ - 1 + 1 = a₂ by omega, List.drop_left' hhd]
    rw [h1, hE, s2_rsH, Link.stpsOps_cons]
    show ((opTrace H T1 (Op.absorb (ascii "b6b-source-fold-target") (fpB [xT]) :: Link.stpsOps (rdStps (rsH P o)))).map
      (keyE kk off)).drop 1 = _
    rw [opTrace, List.map_cons, List.drop_one, List.tail_cons]
  have hab : AbOnly (t3Stps pt gens) := fun s' hs' => abOnly_t3 pt gens s' (List.mem_append_left _ hs')
  have hl3 : (opTrace H t4 (Link.stpsOps (t3Stps pt gens))).length = 1 + 2 * s.checks := by
    rw [Block.opTrace_length, len_ops_ab _ hab, t3Stps_length, hgl]
  set t4' := runOps H t4 (Link.stpsOps (t3Stps pt gens)) with ht4'
  have hbat : bat = (opTrace H t4' (Link.stpsOps (rdStps (rsB (1 + 2 * s.checks))))).map (keyE kk off) := by
    have h1 : bat = (ins ++ bat).drop (1 + 2 * s.checks) := by rw [List.drop_left' hins]
    rw [h1, hF3, Link.stpsOps_append, Block.opTrace_append, List.map_append,
      List.drop_left' (by rw [List.length_map, hl3]), batStps_rsB]
  have hrd : rdOut (rsH P o) es ++ rdOut (rsB (1 + 2 * s.checks)) bat
      = hdRd (fpB [o.rung.fold.maskSum])
          ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).1
          o.rung.fold.rounds
          (foldDigs H o.rung.fold.rounds
            ((T1'.absorb H (ascii "b6b-source-fold-mask-sum") (fpB [o.rung.fold.maskSum])).squeeze H).2)
          o.rung.w2Root.toList
          (Link.sqDs H ((runOps H ((T1'.absorb H (ascii "b6b-source-fold-mask-sum")
              (fpB [o.rung.fold.maskSum])).squeeze H).2 (Link.stpsOps (foldStps (foldAb o)))).absorb H
            (ascii "b6b-bind-w2-before-old-positions") o.rung.w2Root.toList) (idxCnt s.checks s.checks))
        ++ [(ascii "scalar,ordered-source-and-u", Link.sqDs H (t4'.absorb H (ascii "b6b-w2-bat-weights")
            (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))] := by
    conv_lhs => rw [he1, hbat]
    rw [rdH_exec H kk off P o T1', rdB_exec H kk off (1 + 2 * s.checks) t4', hm2P, hgl]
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
  have hlH : (rdOut (rsH P o) es).length = kr + 2 := by rw [rdOut_length, rsH_length, hkrr]
  have hlB : (rdOut (rsB (1 + 2 * s.checks)) bat).length = 1 := by rw [rdOut_length]; rfl
  unfold LRungP.readAll
  show (if tRem W ((hd ++ es ++ ins ++ bat ++ Z).take a₂) = some 0
      ∧ tRem W ((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length) = some 0 then
    (rdDone (kr + 2) (cRd Jf.R₂h W (((hd ++ es ++ ins ++ bat ++ Z).take (hd ++ es ++ ins).length).drop a₂))).bind
      (fun ptr => (rdDone 1 (cRd (Jf.R₃ (jfBatLab kk)) W
        ((hd ++ es ++ ins ++ bat ++ Z).drop (hd ++ es ++ ins).length))).map (fun ρ => ptr ++ ρ))
    else none) = _
  rw [hta, ht3, hd3, hes, hcH, hcBZ]
  simp only [ht, ht₃, and_self, ↓reduceIte, rdDone, hlH, hlB, Option.bind_some, Option.map_some]

end Hrd

/-! ## 3. `hts`: J's claim-terms reader -/

section Hts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The bind draws read back from the statement's `θ`** as canonical words, `n` of them (zero past `wT`). -/
noncomputable def wsOf (wT n : ℕ) (θ : Fin wT → K) : List Fp2 :=
  List.ofFn (fun q : Fin n => if h : q.1 < wT then ofK U hbij (θ ⟨q.1, h⟩) else Fp2.zero)

/-- **J's claim-terms reader**: the statement's accepting claims (`x.2.2`) mapped by `mapShieldClaims` at the block
parameters `P`, batched by `claimBatch` at the draws read back from `θ`; `[]` when either refuses. -/
noncomputable def tsOfJ (P : BlockParams) (kc wc : ℕ) (az : Bool) {wT : ℕ} (xθ : SxJ × (Fin wT → K)) : List WTerm :=
  match mapShieldClaims xθ.1.2.2.claims.a xθ.1.2.2.claims.h P.logupSumClaim with
  | none => []
  | some src => ((claimBatch kc wc az [(0, src.a), (36, src.h)]
      (wsOf U hbij wT (batchCl [(0, src.a), (36, src.h)]).length xθ.2)).map Prod.snd).getD []

/-- **An accepting `claimBatch` has one canonical draw per claim.** -/
theorem claimBatch_ws {k width : ℕ} {az : Bool} {groups : List (ℕ × List (List TermJ × Fp2))} {ws : List Fp2}
    {tg : Fp2} {ts : List WTerm} (h : claimBatch k width az groups ws = some (tg, ts)) :
    (batchCl groups).length = ws.length ∧ ∀ w ∈ ws, w.Canon := by
  unfold claimBatch at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some_iff, exists_const, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, hl0, hall0, -, -, -⟩ := h
  have hl : (batchCl groups).length = ws.length := hl0
  have hall : ((batchCl groups).zip ws).all
      (fun p => canon p.1.2.2 && canon p.2 && (az || !p.2.isZero)) = true := hall0
  refine ⟨hl, fun w hw => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < (List.zip (batchCl groups) ws).length := by
    rw [List.length_zip, hl, Nat.min_self]
    exact hi
  have hp := List.all_eq_true.mp hall _ (List.getElem_mem hi')
  rw [List.getElem_zip] at hp
  simp only [Bool.and_eq_true] at hp
  exact (canon_iff _).mp hp.1.2

include hU in
/-- **`hts` at J**: at the statement `(x, θ)` whose claims map to `src` (`hsrc`, with `x.2.2 = acc`), whose `θ` is the
executable's accepting bind draws in `K` (`hθ`, `hnw`: the tower lane's forms), J's claim-terms reader returns the
executable's terms `ts` of the accepting `claimBatch` (`hcb`). -/
theorem tsOfJ_eq (P : BlockParams) (acc : Acc) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h P.logupSumClaim = some src)
    {wT kc wc : ℕ} {az : Bool} {ws : List Fp2} {tgt : Fp2} {ts : List WTerm}
    (hcb : claimBatch kc wc az [(0, src.a), (36, src.h)] ws = some (tgt, ts))
    (hnw : (towerClaims P acc).length ≤ wT) (θ : Fin wT → K)
    (hθ : ∀ q : Fin (towerClaims P acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (x : SxJ) (hx : x.2.2 = acc) :
    tsOfJ U hbij P kc wc az (x, θ) = ts := by
  obtain ⟨hl, hc⟩ := claimBatch_ws hcb
  have hT := FirstTabJ.batchCl_length P acc hsrc
  have hws : wsOf U hbij wT (batchCl [(0, src.a), (36, src.h)]).length θ = ws := by
    apply List.ext_getElem?
    intro i
    unfold wsOf
    rw [List.getElem?_ofFn]
    by_cases hi : i < (batchCl [(0, src.a), (36, src.h)]).length
    · have h2 : i < ws.length := by rw [← hl]; exact hi
      have hiT : i < (towerClaims P acc).length := by rw [← hT]; exact hi
      have hiw : i < wT := lt_of_lt_of_le hiT hnw
      have e : θ ⟨i, hiw⟩ = (ws.getD i Fp2.zero).toK U := hθ ⟨i, hiT⟩
      simp only [hi, hiw, ↓reduceDIte]
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      exact congrArg some (LaterExec.ofK_toK U hU hbij _ (hc _ (List.getElem_mem h2)))
    · have h2 : ws.length ≤ i := by rw [← hl]; omega
      simp only [hi, ↓reduceDIte]
      rw [List.getElem?_eq_none h2]
  unfold tsOfJ
  dsimp only
  rw [hx, hsrc]
  dsimp only
  rw [hws, hcb]
  rfl

end Hts

end ZK60.Lib.SegmentRun.JTowerSound.LaterHrd

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterHrd

open ZK60.Exec

/-- The one-round reader `⟨1, …⟩` with no message, width `1`. -/
def hrdNvR : Rounds := ⟨1, fun _ => 1, fun _ => false, fun _ => []⟩

/-- The component's non-vacuity (gate convention): the zero-round reader has read its rounds on no entries, so
`cRd_frz` applies to it (premise, instantiated), and its reading of `[]` appended with any entries is unchanged;
failure fixture: the one-round reader `hrdNvR` has NOT read its round on no entries (`cRd hrdNvR` of `[]` has `0 < 1`
rounds), so `cRd_frz`'s round-count premise is a real check. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (⟨0, fun _ => 1, fun _ => false, fun _ => []⟩ : Rounds).n
    ≤ ([] : List (List UInt8 × List Dig)).length
  honestAccepts _ := ¬ (hrdNvR.n ≤ ([] : List (List UInt8 × List Dig)).length)
    ∧ cRd hrdNvR (fun _ => 1) ([] : List (TItem × Dig)) = some ([], none, [])

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), Nat.le_refl 0, by decide, rfl⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterHrd
