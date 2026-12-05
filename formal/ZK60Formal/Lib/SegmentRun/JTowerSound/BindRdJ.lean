/-
D102 step 7, lane J7 tower soundness, the first rung's chain conjuncts, part (3): **the bind's statement on the
event's chain**, two of `BatChainJ.batChain_J`'s named links discharged on the adaptive chain of J's head program
(`cChain .. (adaptHeads .. (nxtOf .. segsJ) o n [])`):

* `cRd_sqOnly`: the scheduled reader of a one-round, message-free schedule of width `w` on the keyed trace of `w`
  squeezes (then anything) reads exactly that round, its digests the squeezes' outputs;
* `drawsRd_getD`: accepting draws read off squeeze outputs are, entry by entry, `challengeFp2Of` of the outputs;
* `chal_bdTh`: the code's draws `chalRows` of those outputs ARE the draws' vector `bdTh` in `K`
  (`LinkW16MaskChain.chal_toK`);
* `childX_of`: a `JFirst`'s child statement on a header whose bind window parses and whose bind reader read one round;
* `blkPre_J`: the event's chain starts with the keyed trace of J's block run through the bind's draws;
* **`hcx_J`** (link `hcx`): on the event's chain, the child's statement read at the head's window `n1J + 1` is
  `(xOf (chain.take i0J), bdTh U wT ws)`, `ws` the executable's accepting bind draws (`drawFields`);
* **`hx_J`** (link `hx`): at the positional claims reader `xOfJP .. (clJC ..)`, the statement read off
  `chain.take i0J` carries the accumulator of J's acceptance (`JAccW`) of the block output `o.jo`
  (`StmtJ.rdJ_cChain_take`, `StmtJ.clJC_run`, as `InclJ.stmt_adapt`).

Premises: the executable's own facts (`h1ok`, `h1fit`: the block run's widths and fits; the head count `hl` and
`SegOK`, as `CutWin.tRem_a1J`; `hws`: the accepting bind draws; `hW`: J's acceptance). No premise carries the
conclusion.

No probability bound. Witness `nonVacuity`: the reader of one message-free round of width `2` on the entries
"squeeze (digest 5), squeeze (digest 6), absorb" reads `[([], [5, 6])]`; failure fixture: at width `3` the absorb
interrupts the round and the reader leaves the schedule (`none`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.BatChainJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.BindRdJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b.TowerExec (Shp WTerm keyBytes Role claimBatch NIt NItB nestEncB drawFields)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ
open ZK60.Lib.SegmentRun.JTowerSound.BatChainJ (bdTh)
open ZK60.Circuit (GF gP)

/-! ## 1. A message-free round, and the draws it carries -/

section Sq

variable (H : HIn → Dig)

/-- **The scheduled reader on a message-free round**: a one-round schedule with no message and width `w`, on the
keyed trace of `w` squeezes whose first counter has width `w`, followed by anything, reads exactly that round. -/
theorem cRd_sqOnly (R : Rounds) (W : UInt64 → ℕ) (k : Option Dig) (off : Option Dig → UInt64) (t : Tr) (w : ℕ)
    (rest : List (TItem × Dig)) (hn : R.n = 1) (hm : R.hasMsg 0 = false) (hw : R.w 0 = w) (h0 : 0 < w)
    (hW : W (t.counter + off k) = w) :
    cRd R W ((opTrace H t (List.replicate w Op.squeeze)).map (keyE k off) ++ rest)
      = some ([([], (opTrace H t (List.replicate w Op.squeeze)).map Prod.snd)], none, []) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  unfold cRd
  rw [List.foldl_append]
  have hsq := cRd_sqRun R W ([] : List (List UInt8 × List Dig)) none (by rw [List.length_nil, hn]; omega)
    (by rw [List.length_nil, hm]; rfl)
    ((opTrace H t (List.replicate (w' + 1) Op.squeeze)).map (keyE k off)) []
    (by rw [Link.opTrace_rep_succ, List.map_cons]; exact List.cons_ne_nil _ _)
    (by
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      obtain ⟨c, hc⟩ := Link.opTrace_rep_sq H (w' + 1) t e0 he0
      exact ⟨c + off k, by show keyT k off e0.1 = _; rw [hc]; rfl⟩)
    (by rw [List.length_nil, Nat.zero_add, List.length_map, Block.opTrace_length, List.length_replicate,
      List.length_nil, hw])
    (by
      intro _ c dg rest' hes
      rw [Link.opTrace_rep_succ, List.map_cons] at hes
      have h1 := (List.cons.inj hes).1
      have h2 : c = t.counter + off k := by
        have := congrArg Prod.fst h1
        exact (TItem.squeeze.inj this).symm
      rw [h2, hW, List.length_nil, hw])
  rw [hsq, foldl_cRdStep_frozen R W (by simp [hn]) rest, List.nil_append, List.nil_append, List.map_map]
  rfl

/-- **Accepting draws read off squeeze outputs** are, entry by entry, `challengeFp2Of` of the outputs. -/
theorem drawsRd_getD (z : Bool) : ∀ (ds : List Dig) (ws : List Fp2), drawsRd z ds = some ws →
    ws.length = ds.length ∧ ∀ i (hi : i < ds.length), ws.getD i Fp2.zero = challengeFp2Of ds[i]
  | [], ws, h => by
    unfold drawsRd at h
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | d :: ds, ws, h => by
    unfold drawsRd at h
    rw [List.mapM_cons] at h
    rcases hd : drawRd z d with _ | w
    · rw [hd] at h
      cases h
    · rcases hr : ds.mapM (drawRd z) with _ | ws'
      · rw [hd, hr] at h
        cases h
      · rw [hd, hr] at h
        have hw : ws = w :: ws' := (Option.some.inj h).symm
        subst hw
        have hw0 : w = challengeFp2Of d := by
          unfold drawRd at hd
          split at hd
          · cases hd
          · exact (Option.some.inj hd).symm
        obtain ⟨hl, hi⟩ := drawsRd_getD z ds ws' hr
        refine ⟨by rw [List.length_cons, List.length_cons, hl], fun i hi' => ?_⟩
        rcases i with _ | i
        · rw [List.getD_cons_zero, List.getElem_cons_zero, hw0]
        · rw [List.getD_cons_succ, List.getElem_cons_succ]
          exact hi i (by rw [List.length_cons] at hi'; omega)

variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

include hbij in
/-- **The code's draws are the draws' vector**: `chalRows` of the squeeze outputs, read in `K`, is `bdTh U wT ws` when
`ws` are the accepting draws read off those `wT` outputs. -/
theorem chal_bdTh (z : Bool) (wT : ℕ) (ds : List Dig) (ws : List Fp2) (hlen : ds.length = wT)
    (hws : drawsRd z ds = some ws) :
    chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin wT)) (vecOf dg0 wT (ds.map halves)) = bdTh U wT ws := by
  funext i
  obtain ⟨-, hg⟩ := drawsRd_getD z ds ws hws
  have hi : (i : ℕ) < ds.length := by rw [hlen]; exact i.2
  show fp2Field gP (2 ^ 128) (Equiv.ofBijective _ hbij) ((ds.map halves).getD i dg0) = (ws.getD i Fp2.zero).toK U
  rw [hg i hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some]
  exact ZK60.Exec.Link.chal_toK U hbij ds[i]

end Sq

/-! ## 2. The child's statement of a `JFirst` -/

section Child

variable {F μ ν Qc M₁ M₂ Sx Q : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] [Fintype Qc]

/-- **The child's statement on a header** whose first `a₁` entries are whole steps and whose bind reader read one
round with digests `ds`: the bind's statement and the code's draws of `ds`. -/
theorem childX_of (J : JFirst F μ ν Qc M₁ M₂ Sx Q) (hdr : List (TItem × Dig)) (ds : List Dig)
    (ht : tRem J.W (hdr.take J.a₁) = some 0) (hc : cRd J.R₁ J.W (hdr.drop J.a₁) = some ([([], ds)], none, [])) :
    J.childX hdr = some (J.xOf₁ (hdr.take J.a₁), chalRows J.p J.eF J.eQ (vecOf dg0 J.wT (ds.map halves))) := by
  unfold JFirst.childX JFirst.bindDraws
  rw [ite_eq_left ht, hc]
  rfl

end Child

/-! ## 3. The links on the event's chain -/

section Chain

variable (R : List UInt8 → Bool) (L : ℕ) (off : Option Dig → UInt64) (W : UInt64 → ℕ) (hW : ∀ k, 0 < W k)
  (hW64 : ∀ k, W k ≤ 2 ^ 64) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (G : QB L → Dig)
variable {SrcC FP : Type} {Jp : ZK60.J.Blk.JParams SrcC FP} (pr : ZK60.J.Blk.JMProf Jp) (P : JSegP) (o : JHd) (n : ℕ)

/-- The event's chain: the adaptive chain of J's head program. -/
local notation "jXC" => cChain (nestEncB R P.key domain hs L hL) (toTK R L off) (stepsK R L off W hW hW64) G
  (adaptHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G
    (nxtOf (stepsK R L off W hW hW64) (fun o τ => segProg (segsJ R L pr P o) τ)) o n [])

/-- **The event's chain starts with J's block run through the bind's draws**, keyed by the profile key. -/
theorem blkPre_J
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    (jXC).take (i0J pr o + P.wT) = (opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))).map (keyE P.key off) := by
  obtain ⟨r, hr⟩ := heads_seg1 R L off P.key domain hs hL W hW hW64 pr G P o n hl hok
  have hblen : ((nHeads R L P.key 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))).flatMap
      (stepsK R L off W hW hW64).items).length = i0J pr o + P.wT := by
    rw [len_nHeads R L off W hW hW64 _ 0 _ h1ok h1fit, len_ops_bind]
  obtain ⟨-, hb2⟩ := runSteps_nest R L off W hW hW64 P.key domain hs hL G
    (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])) (Tr.newKeyed (liftH G) domain P.key) P.key 0 [] rfl rfl
    h1ok h1fit (newKeyed_nest R L P.key domain hs hL G)
  rw [List.length_nil, List.drop_zero] at hb2
  unfold cChain
  rw [hr, ← List.map_take, chainTake_pre (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G _ r _
    (le_of_eq hblen.symm), List.take_of_length_le (by rw [ChainEnc.chainFrom_length, List.length_nil, Nat.zero_add,
      hblen])]
  exact hb2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (mw e kr B : ℕ)
  (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)

/-- **`batChain_J`'s link `hcx`** on the event's chain: the child's statement read at the head's window `n1J + 1`
is the bind's statement read off the first `i0J` entries and the draws' vector `bdTh U wT ws` of the executable's
accepting bind draws `ws`; for every choice of the log readers. -/
theorem hcx_J
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ P.G.a.codeLog)) (Fin (P.G.a.width + P.G.a.pads)) (Fin P.wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ P.G.a.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it))
    (ws : List Fp2) (tb : Tr)
    (hws : drawFields (liftH G) (runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))) P.wT P.zB = some (ws, tb)) :
    (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) (n1J pr P o + 1) kk xOf datB uB gYP).childX
        ((jXC).take (n1J pr P o + 1))
      = some (xOf ((jXC).take (i0J pr o)), bdTh U P.wT ws) := by
  set T1 := runOps (liftH G) (Tr.newKeyed (liftH G) domain P.key)
    (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) with hT1
  set ds := (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map Prod.snd with hds
  -- the widths of the draw run
  have eA : ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])
      = (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o) ++ [.sq P.wT] := (List.append_assoc _ _ _).symm
  have h1ok' := h1ok
  rw [eA] at h1ok'
  obtain ⟨hWw, hw0, -⟩ := stpOK_right _ 0 _ _ h1ok'
  have hc1 : T1.counter = 0 + UInt64.ofNat (Link.stpsSq (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o)) := by
    rw [hT1, runOps_counter]
    exact Link.opsCtr_stpsOps 0 _
  have hWT : W (T1.counter + off P.key) = P.wT := by
    rw [hc1]
    exact hWw
  -- the chain from `i0J`
  have hpre := blkPre_J R L off W hW hW64 domain hs hL G pr P o n hl hok h1ok h1fit
  rw [ops_bind_split, opTrace_append, List.map_append] at hpre
  have hA : ((opTrace (liftH G) (Tr.newKeyed (liftH G) domain P.key)
      (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ bindAb o))).map (keyE P.key off)).length = i0J pr o := by
    rw [List.length_map, opTrace_length, len_ops_bind1]
  have hle : i0J pr o + P.wT ≤ n1J pr P o + 1 := by unfold n1J; omega
  have hhd : (jXC).take (n1J pr P o + 1) = (jXC).take (i0J pr o + P.wT)
      ++ ((jXC).drop (i0J pr o + P.wT)).take (n1J pr P o + 1 - (i0J pr o + P.wT)) := by
    rw [← List.take_add, Nat.add_sub_cancel' hle]
  have hdrop : ((jXC).take (n1J pr P o + 1)).drop (i0J pr o)
      = (opTrace (liftH G) T1 (List.replicate P.wT Op.squeeze)).map (keyE P.key off)
        ++ ((jXC).drop (i0J pr o + P.wT)).take (n1J pr P o + 1 - (i0J pr o + P.wT)) := by
    rw [hhd, hpre, List.append_assoc, List.drop_left' hA]
  have htk : ((jXC).take (n1J pr P o + 1)).take (i0J pr o) = (jXC).take (i0J pr o) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have ht1 := tRem_a1J R L off P.key domain hs hL W hW hW64 pr G P o n hl hok h1ok h1fit
  have hcrd : cRd (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) (n1J pr P o + 1) kk xOf datB uB gYP).R₁ W
      (((jXC).take (n1J pr P o + 1)).drop (i0J pr o)) = some ([([], ds)], none, []) := by
    rw [hdrop]
    exact cRd_sqOnly (liftH G) _ W P.key off T1 P.wT _ rfl rfl rfl hw0 hWT
  have hcx := childX_of (jfJ U hbij P.G.a hn hnQ mw e kr B P.wT W (i0J pr o) (n1J pr P o + 1) kk xOf datB uB gYP)
    ((jXC).take (n1J pr P o + 1)) ds ((congrArg (tRem W) htk).trans ht1) hcrd
  refine hcx.trans ?_
  -- the draws
  have hd := drawFields_trace (liftH G) P.wT T1 P.zB
  rw [hws, Option.map_some] at hd
  have hlen : ds.length = P.wT := by
    rw [hds, List.length_map, opTrace_length, List.length_replicate]
  show some (xOf (((jXC).take (n1J pr P o + 1)).take (i0J pr o)),
      chalRows gP (Equiv.ofBijective _ hbij) (Equiv.refl (Fin P.wT)) (vecOf dg0 P.wT (ds.map halves))) = _
  rw [htk, chal_bdTh U hbij P.zB P.wT ds ws hlen hd.symm]

/-- **`batChain_J`'s link `hx`** at the positional claims reader: the statement read off the first `i0J` entries of
the event's chain carries the accumulator of J's acceptance of the block output `o.jo` (at any first rung `f`). -/
theorem hx_J (k hdrLen : ℕ) (f : SrcC → ZK60.B6b.TowerExec.FirstBlock FP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec)
    (acc : Acc) (hWa : ZK60.J.Blk.JAccW P.key domain { Jp with first := f } k hdrLen G o.jo bga rs acc)
    (labA labH : List UInt8)
    (hl : (segHeads (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) []).length ≤ n)
    (hok : SegOK (nestEncB R P.key domain hs L hL) (stepsK R L off W hW hW64) G (segsJ R L pr P o) [])
    (h1ok : Link.StpOK (fun c => W (c + off P.key)) 0 (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT])))
    (h1fit : ∀ it ∈ opItems 0 (Link.stpsOps (ZK60.J.Blk.vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
      NIt.Fits R L (.std P.key it)) :
    (xOfJP P.key labA labH hdrLen (hdrLen + 10) (clJC (L := L) pr P.key domain off hdrLen)
      ((jXC).take (i0J pr o))).2.2 = acc := by
  obtain ⟨r, hr⟩ := heads_seg1 R L off P.key domain hs hL W hW hW64 pr G P o n hl hok
  have hp := rdJ_cChain_take R L off P.key domain hs hL pr G W hW hW64 o.jo (bindAb o ++ [.sq P.wT]) r h1ok h1fit
    (i0J pr o) (by unfold i0J; omega)
  rw [← hr] at hp
  exact clJC_run pr P.key domain off k hdrLen f _ G o.jo bga rs acc hWa hp

end Chain

/-! ## Fixtures -/

/-- The fixture's schedule: one message-free round of width `w`. -/
def nvR (w : ℕ) : Rounds := ⟨1, fun _ => w, fun _ => false, fun _ => []⟩

/-- The fixture's entries: two squeezes (digests `5`, `6`), then an absorb (digest `7`). -/
def nvEs : List (TItem × ℕ) := [(.squeeze 0, 5), (.squeeze 1, 6), (.absorb [1] [2], 7)]

/-- The component's non-vacuity (gate convention, module header): the reader of one message-free round of width `2`
(every squeeze counter of width `2`) on `nvEs` reads the round `([], [5, 6])`; failure fixture: at width `3` the
absorb interrupts the round and the reader leaves the schedule. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (nvR 2).n = 1 ∧ (nvR 2).hasMsg 0 = false
  honestAccepts _ := cRd (nvR 2) (fun _ => 2) nvEs = some ([([], [5, 6])], none, [])
    ∧ cRd (nvR 3) (fun _ => 3) nvEs = none

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨rfl, rfl⟩, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JTowerSound.BindRdJ
