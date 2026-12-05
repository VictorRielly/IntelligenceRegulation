/-
D102 step 7, lane J7 tower soundness, bridge B4 (D63, profile J `w16b6j-dev-v1`), record item 3 (a): **values read off
the chain**, for the reading segments of J's head program (`HeadSeg.lean`).

Two segments of J's first-rung head program read digests already on the chain: the batched target `tgt` (absorbed by
`firstStartT`) is `claimBatch`'s target at the bind's draws, and `blockT3`'s absorbs come from the positions'
squeezes. The executable computes these from its transcript's squeeze outputs; here they are computed from the
CHAIN's digests, and the two agree on the executable run:

* `digsAt` (the digests of `n` chain entries from index `i`), `drawRd`, **`drawsRd`** (`draw_field` on given squeeze
  outputs);
* **`drawFields_trace`**: the executable's draws (`drawFields`) are `drawsRd` of the squeeze outputs it records
  (`opTrace`'s digests), for every oracle;
* **`snd_of_trace`**: when a chain's new entries, read through any item reader, are a trace read through `keyE`
  (`runSteps_nest`'s second conjunct), their digests are the trace's;
* **`tgtRd`**, **`tgtRd_eq`**: the batched-target reader: on a chain whose entries from `i` carry the draw run's
  outputs, it returns the target `claimBatch` computes at the executable's draws;
* `foldDigs`, **`foldRd`**, **`foldRounds_digs`**: the executable fold rounds' point and final target are `foldRd` of
  their squeeze outputs (for `blockT3`'s reader: `ptarget` and the point of `gens`);
* `idxCnt`, **`idxRd`**, **`idxLoop_digs`**: the executable positions (`idxLoop`) are `idxRd` of the `idxCnt` squeeze
  outputs its trace records (for `blockT3`'s index absorbs).

No probability bound. Witness `nonVacuity`: on two given squeeze outputs, `drawsRd` with zero draws allowed returns
their two `challengeFp2Of` values, and `tgtRd` agrees with the executable target on the one-draw run of a concrete
oracle.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.HeadSeg
import ZK60Formal.B6bFirstExec

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTower

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b.TowerExec (drawField drawFields claimBatch TermJ advance foldRounds canon dbl)

section ChainRead

/-- **The digests of `n` chain entries from index `i`.** -/
def digsAt {It D : Type} (τ : List (It × D)) (i n : ℕ) : List D := ((τ.drop i).take n).map Prod.snd

/-- One draw from a squeeze output (`draw_field`): a zero draw is refused unless allowed. -/
def drawRd (z : Bool) (d : Dig) : Option Fp2 :=
  if (!z && (challengeFp2Of d).isZero) = true then none else some (challengeFp2Of d)

/-- **The draws read off given squeeze outputs.** -/
def drawsRd (z : Bool) (ds : List Dig) : Option (List Fp2) := ds.mapM (drawRd z)

/-- **The executable's draws are `drawsRd` of the squeeze outputs its trace records.** -/
theorem drawFields_trace (H : HIn → Dig) : ∀ (n : ℕ) (t : Tr) (z : Bool),
    (drawFields H t n z).map Prod.fst = drawsRd z ((opTrace H t (List.replicate n Op.squeeze)).map Prod.snd)
  | 0, _, _ => rfl
  | n + 1, t, z => by
    have ih := drawFields_trace H n (t.squeeze H).2 z
    have hd : drawField H t z = (drawRd z (t.squeeze H).1).map (fun x => (x, (t.squeeze H).2)) := by
      unfold drawField drawRd Tr.challengeFp2
      by_cases h : (!z && (challengeFp2Of (t.squeeze H).1).isZero) = true
      · rw [if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h]
        rfl
    have htr : (opTrace H t (List.replicate (n + 1) Op.squeeze)).map Prod.snd
        = (t.squeeze H).1 :: (opTrace H (t.squeeze H).2 (List.replicate n Op.squeeze)).map Prod.snd := rfl
    rw [htr]
    unfold drawsRd at ih ⊢
    rw [List.mapM_cons, drawFields, hd]
    rcases hx : drawRd z (t.squeeze H).1 with _ | x
    · rfl
    · rw [Option.map_some]
      dsimp only
      rw [← ih]
      rcases drawFields H (t.squeeze H).2 n z with _ | ⟨ws, t'⟩ <;> rfl

/-- **A chain's new entries carry the trace's digests** when, read through any item reader, they are the trace read
through `keyE` (`runSteps_nest`'s second conjunct). -/
theorem snd_of_trace {It' : Type} (toT : It' → TItem) (k : Option Dig) (off : Option Dig → UInt64)
    (es : List (It' × Dig)) (tr : List (TItem × Dig)) (h : es.map (toTE toT) = tr.map (keyE k off)) :
    es.map Prod.snd = tr.map Prod.snd := by
  have h2 := congrArg (List.map Prod.snd) h
  rw [List.map_map, List.map_map] at h2
  exact h2

/-- **The batched-target reader**: `claimBatch`'s target at the draws read off the `n` chain entries from `i`
(`Fp2.zero` when either refuses). -/
def tgtRd {It : Type} (k width : ℕ) (zB z : Bool) (groups : List (ℕ × List (List TermJ × Fp2))) (i n : ℕ)
    (τ : List (It × Dig)) : Fp2 :=
  ((drawsRd zB (digsAt τ i n)).bind (fun ws => (claimBatch k width z groups ws).map Prod.fst)).getD Fp2.zero

/-- **The reader returns the executable's target**: on a chain whose `n` entries from `i` carry the outputs of the
executable's draw run (`n` squeezes from `t`), if the draws succeed with `ws` and `claimBatch` with target `tgt`, the
reader returns `tgt`. -/
theorem tgtRd_eq {It : Type} (H : HIn → Dig) (t t' : Tr) (k width : ℕ) (zB z : Bool)
    (groups : List (ℕ × List (List TermJ × Fp2))) (i n : ℕ) (τ : List (It × Dig))
    (hdig : digsAt τ i n = (opTrace H t (List.replicate n Op.squeeze)).map Prod.snd) (ws : List Fp2)
    (hws : drawFields H t n zB = some (ws, t')) (tgt : Fp2) (ts : List ZK60.B6b.TowerExec.WTerm)
    (hcb : claimBatch k width z groups ws = some (tgt, ts)) :
    tgtRd k width zB z groups i n τ = tgt := by
  have hd : drawsRd zB (digsAt τ i n) = some ws := by
    rw [hdig, ← drawFields_trace H n t zB, hws]
    rfl
  unfold tgtRd
  rw [hd, Option.bind_some, hcb]
  rfl

/-- **The fold rounds' squeeze outputs** (each round: its message absorbed, one squeeze), as the executable computes
them from `t`. -/
def foldDigs (H : HIn → Dig) : List (Fp2 × Fp2) → Tr → List Dig
  | [], _ => []
  | m :: ms, t => ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1
      :: foldDigs H ms ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).2

/-- **The fold rounds read off given squeeze outputs** (`advance`: both message parts and the challenge canonical,
the next target `c + x·(l + x·q)`, `l = T − 2c − q`): the point and the final target. -/
def foldRd : List (Fp2 × Fp2) → List Dig → List Fp2 → Fp2 → Option (List Fp2 × Fp2)
  | [], _, pt, tgt => some (pt, tgt)
  | _ :: _, [], _, _ => none
  | m :: ms, d :: ds, pt, tgt =>
    if (canon m.1 && canon m.2) = true then
      if canon (challengeFp2Of d) = true then
        foldRd ms ds (pt ++ [challengeFp2Of d])
          (m.1.add ((challengeFp2Of d).mul (((tgt.sub (dbl m.1)).sub m.2).add ((challengeFp2Of d).mul m.2))))
      else none
    else none

/-- **The executable's fold rounds are `foldRd` of their squeeze outputs** (point and final target). -/
theorem foldRounds_digs (H : HIn → Dig) : ∀ (ms : List (Fp2 × Fp2)) (pt : List Fp2) (tgt : Fp2) (t : Tr)
    (c : List Fp2), (foldRounds H ms pt tgt t c).map (fun r => (r.1, r.2.1)) = foldRd ms (foldDigs H ms t) pt tgt
  | [], _, _, _, _ => rfl
  | m :: ms, pt, tgt, t, c => by
    have hfd : foldDigs H (m :: ms) t = ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1
        :: foldDigs H ms ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).2 := rfl
    rw [hfd, foldRounds]
    by_cases h1 : (canon m.1 && canon m.2) = true
    · by_cases h2 : canon (challengeFp2Of ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1)
          = true
      · have ha : advance H m tgt t = some (challengeFp2Of
            ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1,
            m.1.add ((challengeFp2Of ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1).mul
              (((tgt.sub (dbl m.1)).sub m.2).add
                ((challengeFp2Of ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).1).mul m.2))),
            ((t.absorbFp2 H (ascii "b6b-source-fold-round") [m.1, m.2]).squeeze H).2) := by
          unfold advance
          rw [if_pos h1]
          exact if_pos h2
        rw [ha]
        unfold foldRd
        rw [if_pos h1, if_pos h2]
        exact foldRounds_digs H ms _ _ _ _
      · have ha : advance H m tgt t = none := by
          unfold advance
          rw [if_pos h1]
          exact if_neg h2
        rw [ha]
        unfold foldRd
        rw [if_pos h1, if_neg h2]
        rfl
    · have ha : advance H m tgt t = none := by
        unfold advance
        exact if_neg h1
      rw [ha]
      unfold foldRd
      rw [if_neg h1]
      rfl

/-- **The number of squeezes `idxLoop` takes** (four indices per squeeze, at most `fuel`). -/
def idxCnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, rem => if rem = 0 then 0 else if rem ≤ 4 then 1 else idxCnt fuel (rem - 4) + 1

/-- **The positions read off given squeeze outputs** (`idxLoop`: each output's eight-byte chunks masked to the
power-of-two bound, four per squeeze, the last squeeze cut to the remaining count). -/
def idxRd (bound : ℕ) : ℕ → List Dig → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, d :: ds, rem, acc =>
    if rem = 0 then acc
    else if rem ≤ 4 then acc ++ ((chunks8 d).map (fun c => leNat c &&& (bound - 1))).take rem
    else idxRd bound fuel ds (rem - 4) (acc ++ (chunks8 d).map (fun c => leNat c &&& (bound - 1)))

/-- **The executable's positions are `idxRd` of the squeeze outputs its trace records** (`idxCnt` squeezes). -/
theorem idxLoop_digs (H : HIn → Dig) (bound : ℕ) : ∀ (fuel : ℕ) (t : Tr) (rem : ℕ) (acc : List ℕ),
    (idxLoop H bound fuel t rem acc).1
      = idxRd bound fuel ((opTrace H t (List.replicate (idxCnt fuel rem) Op.squeeze)).map Prod.snd) rem acc
  | 0, _, _, _ => rfl
  | fuel + 1, t, rem, acc => by
    by_cases h0 : rem = 0
    · have hc : idxCnt (fuel + 1) rem = 0 := by rw [idxCnt]; exact if_pos h0
      rw [hc]
      show (idxLoop H bound (fuel + 1) t rem acc).1 = acc
      rw [idxLoop, if_pos h0]
    · by_cases h4 : rem ≤ 4
      · have hc : idxCnt (fuel + 1) rem = 1 := by rw [idxCnt, if_neg h0]; exact if_pos h4
        rw [hc]
        show (idxLoop H bound (fuel + 1) t rem acc).1
          = idxRd bound (fuel + 1) [(t.squeeze H).1] rem acc
        rw [idxLoop, idxRd, if_neg h0, if_pos h4, if_neg h0, if_pos h4]
      · have hc : idxCnt (fuel + 1) rem = idxCnt fuel (rem - 4) + 1 := by
          rw [idxCnt, if_neg h0]; exact if_neg h4
        rw [hc]
        show (idxLoop H bound (fuel + 1) t rem acc).1
          = idxRd bound (fuel + 1) ((t.squeeze H).1
            :: (opTrace H (t.squeeze H).2 (List.replicate (idxCnt fuel (rem - 4)) Op.squeeze)).map Prod.snd) rem acc
        rw [idxLoop, if_neg h0, if_neg h4, idxRd, if_neg h0, if_neg h4]
        exact idxLoop_digs H bound fuel _ _ _

end ChainRead

end ZK60.Lib.SegmentRun.JTower

namespace ZK60.Lib.SegmentRun.JTowerSound.ChainRead

open ZK60.Sound ZK60.Exec ZK60.Lib.SegmentRun.JTower
open ZK60.B6b.TowerExec (drawFields claimBatch)

/-- The fixture's oracle: every query answered by the all-zero digest. -/
def nvH : HIn → Dig := fun _ => ⟨List.replicate 32 0, rfl⟩

/-- The component's non-vacuity (gate convention): (1) with zero draws allowed, `drawsRd` on two squeeze outputs
returns their two `challengeFp2Of` values; (2) `drawFields_trace` at the all-zero oracle, one draw, zero draws allowed:
the executable's draws ARE `drawsRd` of the recorded output (a one-element list). -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ∀ d d' : Dig, drawsRd true [d, d'] = some [challengeFp2Of d, challengeFp2Of d']
  honestAccepts _ := (drawFields nvH (Tr.newKeyed nvH [] none) 1 true).map Prod.fst
      = drawsRd true ((opTrace nvH (Tr.newKeyed nvH [] none) [Op.squeeze]).map Prod.snd)
    ∧ ((opTrace nvH (Tr.newKeyed nvH [] none) [Op.squeeze]).map Prod.snd).length = 1

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), fun d d' => ?_, drawFields_trace nvH 1 _ true, rfl⟩
  simp [drawsRd, drawRd]
