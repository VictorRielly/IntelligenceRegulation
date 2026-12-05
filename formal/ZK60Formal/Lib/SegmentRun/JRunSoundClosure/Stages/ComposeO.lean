/-
D102 step 7, lane J7 CLOSURE, the STAGE PORT, remaining-work item 1 (profile J, `w16b6j-dev-v1`): **OUT-C's endpoint
term `hOut` bounded at the four-cut chain**, with OUT-C's opening facts a NAMED per-stage probability premise
(`OpenEv.JcsOpenBndOut … εOutOpen`, ruling 2026-12-05T04:26:30Z).

The event is `hOut`'s at the four-cut chain without its census conjunct (a larger event): J's run accepts, the stages' IO
half on J's view holds at the common log (`JStageIOV` at `Lg := jcLg4`, `ev := jcsEv`), and OUT-C's relation is
refused at J's matrix `jcX4` (premise (d) `b ≤ 1` named). Its probability is at most
`εOutOpen + slot bound (RunSl) + define-draw bound + LogUp bound (RunFSO)`, at OUT-C's prover
`AO := jcProver Adv (jcsRepO … 26)`, any query budget `q` at least `AO`'s and any operation count `ℓ` at least `AO`'s.

The event inclusion, pointwise in the oracle (OUT-C's transcript `τ` of `AO`, its log `(AO.runLog G).2`):
* OUT-C's opening facts fail → `jcsOpenEvOut` (the named premise);
* else `StgTrueAt` (`PerOutO.jcspd_outc_trueAt`: the census's `B_out` half from `JStageIOV`, moved from `jcLg4` to the
  prover's log by `jcsr_hX` and `jcsp_jcXr`; the accumulator joined by `jOutcVerify_ok`) and `StgTermAtV`
  (`jcspd_outc_termAt`); a slot failing at its start → the slot event; else `StgSlotStartAt` and `StgDefAtV`
  (`jcspd_outc_defAt`);
* OUT-C's doom at the slot polynomial `jcsfF0` (`RunPvO.jcspo_outc_doom_pv`, `RunDoom.jcsf_doom2`): a doomed define
  draw at some reading → the define-draw event; otherwise every define state is alive at every reading, so OUT-C's
  byte slots' clause equations hold (`jcsc_outc_slots`, W16R2's `shd_outc_slots_run` with its R0 entrant replaced by
  the per-reading alive states) and, with the two sum facts (`jcsc_outc_sum`: `OutCSum` from the `H` opening's LogUp
  sum claim, `JcsOpenOk`'s `lsc` conjunct, by `shd_outcSum_of_lsc`; the zero-sum row from slot `7`'s define polynomial
  by `ssh_defAllB` / `shd_zsO_of_phi`), `StgLkAtV` (`shd_hLO_of_slotsT`) → the LogUp event.

Declarations: `jcsc_prH_four`, `jcsc_vwLoc_FstO`, `jcsc_outc_slots`, `jcsc_outc_sum`, `jcsc_hinp`,
**`jcsc_outc_bound`**. New instance facts against `RunPvO.jcspo_outc_bound` (all of OUT-C's registered public
numbers, W16R2's): `Vo.pub.ltab = 12`, `Vo.pub.lt = 12`, `O.llo = O.ldo = O.ltab = 12`, `7 < P0.geom.slots.length`,
the slot sizes `hN`/`hN64` (as `ssh_hDO`), slot degrees `< p` and `≤ dmax` (`jcsf_sl_bound`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the slot event's and the LogUp event's doom conjuncts have members at
concrete instances (`RunSl.jcsf_sl_doom_fix`, `RunPvO.jcspo_lk_doom_fix`), and the three leading terms of the bound at
`q + ℓ + 1 = 2^64`, `dmax = 2^10`, define-draw numerator `2^64·2^10` sum below `1` (`jcsc_lead_lt_one`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO
import ZK60Formal.RunStgShieldOutSum
import ZK60Formal.RunStgShieldOutZS
import ZK60Formal.Lib.NonVacuity
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsPvLog jcsp_jcXr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_hX jcsr_outFrame_ops jcsr_outC_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO (jcsf_outc_defs_bound jcsf_outc_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_bound jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
  (jcsRepO jcsRepO_bounded jcsRepO_run jcspo_log jcspo_fitlen jcspo_outc_doom_pv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_outc_trueAt jcspd_outc_defAt jcspd_outc_termAt
  jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenOutOk jcsOpenEvOut JcsOpenBndOut)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open scoped ENNReal

/-! ## 1. Helpers -/

section Help

/-- A four-way union bound for `prH`. -/
theorem jcsc_prH_four {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]
    {P E0 E1 E2 E3 : (Q → D) → Prop} {a b c d : ℝ≥0∞}
    (h : ∀ G, P G → (E0 G ∨ E1 G) ∨ (E2 G ∨ E3 G))
    (h0 : prH E0 ≤ a) (h1 : prH E1 ≤ b) (h2 : prH E2 ≤ c) (h3 : prH E3 ≤ d) :
    prH P ≤ (a + b) + (c + d) :=
  (prH_mono h).trans ((prH_or_le _ _).trans (add_le_add ((prH_or_le _ _).trans (add_le_add h0 h1))
    ((prH_or_le _ _).trans (add_le_add h2 h3))))

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C's real slot polynomial reads the view below `hdrLen + 9`** (at a constant family). -/
theorem jcsc_vwLoc_FstO (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (tag : MTag)
    (h64 : 64 ≤ L) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen lc h Q e rA rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hn0 : n0 ≤ hdrLen + (7 + 2)) (k : ℕ) (sn : StageFS.SeenS) :
    VwLoc (hdrLen + (7 + 2))
      (fun v => stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO v k sn) := by
  intro v v' h1 h2
  have hc := vwLoc_stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl
    v v' h1 h2
  have hR := vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega) v v' h1 h2
  have hw : v.2.take n0 = v'.2.take n0 := by
    have h3 := congrArg (fun l => l.take n0) h2
    simp only [List.take_take, Nat.min_eq_left hn0] at h3
    exact h3
  show stgFR U hbij P0 (fun v _ => (vdWout (fun _ => Vo) (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRv U tag h64 S (hdrLen + 3)) v k sn
    = stgFR U hbij P0 (fun v _ => (vdWout (fun _ => Vo) (v.2.take n0)).bp) OutcV.bga
      (stgCsv U tag h64 lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgRv U tag h64 S (hdrLen + 3)) v' k sn
  unfold stgFR
  beta_reduce
  rw [hc, hR, hw]

end Help

/-! ## 2. OUT-C's byte slots and sum facts at every reading, from alive define states and the opening facts -/

section Slots

variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S BYTE SLOTS' CLAUSE EQUATIONS AT EVERY READING FROM ALIVE DEFINE STATES** (W16R2's `shd_outc_slots_run`
at the constant family `fun _ => Vo`, its "no doomed R0 entrant" replaced by: at every reading, every drawing slot's
define state is alive before its draw). -/
theorem jcsc_outc_slots (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hn0 : n0 ≤ hdrLen + (7 + 2))
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeom : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrLen absOf
        (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO)
        sshDgO k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []) :
    ShdOutcSlotsT U key domain (fun _ => Vo.bp) hdrLen OutcV.bga tag h64 O 76 hdrLen (stgVw absOf Lg τ)
      (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2) (stgVw absOf Lg τ)) G τ := by
  intro hdr core ch rs hrd
  obtain ⟨hch, hl⟩ := stg_rd_chal key domain _ 2 hdrLen _ G τ hdr core ch rs hrd
  have hslen : core.slots.length = Vo.bp.geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
  have hrs7 : 7 ≤ rs.length := by rw [hrsl, hslen, ← hP.2]; exact hsl
  have hmem : ∀ k, k < 7 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hd4 : 0 < P0.draws 4 := by rw [hP.1]; show 0 < Vo.pub.llo + 2 + 1; omega
  have hd5 : 0 < P0.draws 5 := by rw [hP.1]; show 0 < Vo.pub.ldo + 10 + 1; omega
  have hd6 : 0 < P0.draws 6 := by rw [hP.1]; show 0 < Vo.pub.ltab + 2 + 1; omega
  have hN4 : stgN P0 4 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.llo + 1 = 13; omega
  have hN5 : stgN P0 5 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.ldo + 1 = 13; omega
  have hN6 : stgN P0 6 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.ltab + 1 = 13; omega
  set w := stgVw absOf Lg τ with hw
  -- the define polynomial at slot `k` vanishes at every draw, at `τ`'s view
  have hzk : ∀ k, k ∈ stgDrawing P0 → ∀ y : Fin (P0.draws k) → K,
      stgΦB U hbij P0 Vo.bp
        (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
    intro k hk y
    have hkl : k < core.slots.length := by
      rw [hslen, ← hP.2]
      exact List.mem_range.mp (List.mem_filter.mp hk).1
    obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
    have hz := stg_def_zero_of_alive key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO) sshDgO
      G Lg τ hdr core ch rs hrd hP hgeom hgt k hkl.le (hal hdr core ch rs hrd k hk) y
    obtain ⟨h1, -⟩ := stg_rd_def key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs hrd hgt k q hq
    have hmv := vw_take absOf Lg (hdrLen + (7 + 2)) (stgDefPos Vo.bp 2 hdrLen k) (by unfold stgDefPos; omega) _
      (vwLoc_sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        hIOl hn0 k (ch, (rs.take k).map Block.SlotRec.draws) y) τ
    have hz' : sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        w k (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
      rw [hw, ← hmv, h1]
      exact hz
    exact hz'
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  refine ⟨hl, fun z => ?_, fun k c => ?_, fun c => ?_, fun c => ?_⟩
  · -- LZC's single relation
    obtain ⟨e1, -⟩ := outc_lzc_clauses U hbij hU tag h64 P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num))
      (hzk 4 (hmem 4 (by norm_num) hd4)) 12 hllo z
    obtain ⟨v3, v4⟩ := outc_lzc_vals U hbij tag h64 hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w hGb hOL hllo hlc
      (N := stgN P0 4) hN4 z
    have e1' : shdLzcR U hbij Vo
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 4
        * ((ch.getD 1 Fp2.zero).toK U - (shdLzcR U hbij Vo
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 3 + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1 = 0 := e1
    rw [v3, v4] at e1'
    exact e1'
  · -- DZC's pair relations
    have e := outc_dzc_pairs U hbij hU tag h64 P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num))
      (hzk 5 (hmem 5 (by norm_num) hd5)) 12 hldo c k.val k.isLt
    rw [outc_dzc_vals U hbij tag h64 hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL hldo hlc
      (N := stgN P0 5) hN5 c k] at e
    exact e
  · -- TAB's relation
    obtain ⟨t1, -, -⟩ := outc_tab_clauses U hbij hU tag h64 P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨-, v1, v2, v3⟩ := outc_tab_vals U hbij tag h64 hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t1' : shdTabR U hbij Vo ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3
        * ((ch.getD 1 Fp2.zero).toK U - shdTabR U hbij Vo ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 1)
        - shdTabR U hbij Vo ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 2 = 0 := t1
    rw [v1, v2, v3] at t1'
    exact t1'
  · -- TAB's helper pad
    obtain ⟨-, -, t3⟩ := outc_tab_clauses U hbij hU tag h64 P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨v0, -, -, v3⟩ := outc_tab_vals U hbij tag h64 hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t3' : (1 - shdTabR U hbij Vo ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 0)
        * shdTabR U hbij Vo ch
          (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3 = 0 := t3
    rw [v0, v3] at t3'
    exact t3'

/-- **OUT-C'S TWO SUM FACTS AT EVERY READING** from its opening facts (`JcsOpenOk`'s `lsc` conjunct: the `H`
opening's value-`0` LogUp sum claim true of the extracted `H` table gives `OutCSum`, `shd_outcSum_of_lsc`), the slot
start and `StgTrueAt` (slot `7`'s define polynomial vanishes, `ssh_defAllB`, which is the zero-sum row,
`shd_zsO_of_phi`). -/
theorem jcsc_outc_sum (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen rH S : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeom : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hlt12 : Vo.pub.lt = 12)
    (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hok : JcsOpenOutOk U tag h64 key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G Lg τ)
    (hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ) :
    ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      OutCSum (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2) (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ))
      ∧ ∑ j, (shdOutcHd U tag h64 O rH (hdrLen + 4 + 2)
        (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ)).2.2.2 j = 0 := by
  intro hdr core ch rs hrd
  refine ⟨?_, ?_⟩
  · have e := hok.2.2 hdr core ch rs hrd
    have hlay : Vo.lay = outcLay O 14 := by
      show outcLay Vo.pub Vo.geo.bLogN = outcLay O 14
      rw [hGb, hOL]
    rw [hlay] at e
    have hz : ((outcLay O 14).logupSumClaim.value).toK U = 0 := Fp2.toK_zero U
    rw [hz] at e
    exact shd_outcSum_of_lsc U tag h64 hU O hOllo hOldo hOltab hOlt rH (hdrLen + 4 + 2) _ e
  · have hhf := ssh_hostAt_of_M U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga
      (Block.absOfC (chainEncB key domain hs L hL)) (stgMsv U tag h64 S (hdrLen + 3)) G Lg τ hok.2.1
    have hall := ssh_defAllB U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL)) (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgRv U tag h64 S (hdrLen + 3)) (stgMsv U tag h64 S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
      (fun _ => hgeom) (fun _ => stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0)
      (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsv_mlin U tag h64 S (hdrLen + 3))
      (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout (fun _ => Vo) n0 _ (by omega))
      (vwLoc_stgCsv U tag h64 ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) _ (by omega)
        (by omega) csIO hIOl)
      (vwLoc_stgRv U tag h64 S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsv U tag h64 S (hdrLen + 3) _ (by omega))
      hslot htrue (Or.inr hhf)
    obtain ⟨r, -, -, hΦ⟩ := hall hdr core ch rs hrd 7 h7
    have hrl : 7 ≤ rs.length := by
      have hslen : core.slots.length = Vo.bp.geom.slots.length := hrd.2.2.2.1.1
      obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
      have hrsl : rs.length = core.slots.length :=
        (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
      rw [hrsl, hslen, ← hP.2]
      omega
    exact shd_zsO_of_phi U hbij tag h64 hU P0 Vo hP O hGb hOL hlt12 hlc 76 rH hdrLen (hdrLen + 4 + 2) csIO _ _
      ((rs.take 7).map Block.SlotRec.draws) (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

end Slots

/-! ## 3. The composed bound -/

section Run

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}
variable {SrcC FP Blk WideClaims JointProof : Type}

/-- **The census's `B_out` half moves from the common log to OUT-C's prover's log**: on a trace, if every `B_out`
claim of an accumulator is true under `jCsIOO` at every view of `bindPre ++ rest` over `jcLg4`, it is true at every
view of OUT-C's header `preOps 26 ++ rtOutcFrame` followed by any `rest` over any prover log extending `jcLg4`
(`jCsIOO` reads J's matrix at J's root only: `jcsr_hX`, `jcsp_jcXr`). -/
theorem jcsc_hinp (U : K) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (h99 : 99 ≤ L) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {first : SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mS : ℕ → ℕ)
    (stmtD0 : Dig → Dig) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0) (hpos : ∀ G, (R G).pos = pos0)
    (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig)) (hdi : ∀ G, (R G).decodeIn = decIn0)
    (Adv : OC (QB L) Dig (List (List UInt8))) {G : QB L → Dig}
    (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg first l (jcSegs Adv) G)
    {β : Type} (AO : OC (QB L) Dig β) (Rx : List (QB L × Dig))
    (hRx : (AO.runLog G).2 = jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G ++ Rx) (accW : Block.Acc)
    (hinp : ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
      jCsIOO U jcsEv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL))
        (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G)
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (Rt.bindPre T ++ rest))) .inp c = c.value.toK U) :
    ∀ (rest : List Op) (c : Block.ZClaim), c ∈ accW.claims.inp →
      jCsIOO U jcsEv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (AO.runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          ((Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest))) .inp c
        = c.value.toK U := by
  intro rest c hc
  obtain ⟨more, hmore⟩ := JRt.preOps_bindPre Rt mS T ZK60.J.blocks
  have el : (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) ++ rest
      = Rt.bindPre T ++ (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest)) := by
    rw [hmore]
    simp only [List.append_assoc]
  have e1 := hinp (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest)) c hc
  have e2 := jcsr_hX Rt T xJ (Block.absOfC (chainEncB key domain hs L hL))
    (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest))
  have e3 := jcsr_hX Rt T xJ (Block.absOfC (chainEncB key domain hs L hL)) (jcsPvLog AO)
    (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest))
  have e4 := jcsp_jcXr xJ hs hL h99 Rt stmtD0 st0 pos0 hst hpos decIn0 hdi Adv G T (jcsPvLog AO) Rx hRx
  rw [el]
  show ioSem U jcsEv (jXv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL)) (jcsPvLog AO G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.bindPre T ++ (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest)))))) (ZK60.J.sites - 1) c
    = c.value.toK U
  rw [e3, e4]
  have e1' : ioSem U jcsEv (jXv xJ Rt.rootPos (stgVw (Block.absOfC (chainEncB key domain hs L hL))
      (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv G)
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.bindPre T ++ (more ++ (rtOutcFrame Vo.stageIndex Vo.pub.wDigest ++ rest)))))) (ZK60.J.sites - 1) c
      = c.value.toK U := e1
  rw [e2] at e1'
  exact e1'

/-- **OUT-C'S ENDPOINT TERM AT THE FOUR-CUT CHAIN, WITH THE OPENING FACTS A NAMED PREMISE** (D102 step 7, J7 stages,
remaining-work item 1). On J's run with segments `jcSegs Adv`, at OUT-C's prover `AO := jcProver Adv (jcsRepO … 26)`
(header length `H := |hdr| + 2 + inLen + jBlksLen (jBlkLen …) 26 + 2`), for every query budget `q` at least `AO`'s and
every operation count `ℓ` at least `AO`'s:
`Pr[run accepts ∧ JStageIOV at jcLg4 ∧ jcsOutRel refused at jcX4] ≤ εOutOpen + slot bound + define-draw bound + LogUp
bound`, where `εOutOpen` bounds OUT-C's opening event (`JcsOpenBndOut`, named), the slot bound is `jcsf_sl_bound`'s at
OUT-C's real slot polynomial `stgFstO`, and the define-draw and LogUp bounds are `RunFSO`'s. Named premises beyond
the instance facts: `hopen` (ruling 04:26:30Z), premise (d) `hb : b ≤ 1`, `hcanT`/`hshT` (OUT-C's decoder,
`jcspo_canon_out`), `hfitT` (`jinst_hfitB`). -/
theorem jcsc_outc_bound (U : K) (hU : U ^ 2 = algebraMap GF K 7) (hK2 : Module.finrank GF K = 2)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (hL20 : 2 ^ 20 ≤ L)
    (hL64 : L < 2 ^ 64) (tag : MTag) (h64 : 64 ≤ L) (O : OutcPub)
    (P0 : Block.BlockParams) (Vi : IncV) (p : RtPart) (epRoot : Dig) (Vo : OutcV) (b n0 rA rH S : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (epX : StgVw L → Block.ZClaim → K) (hrA : rA = 76)
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeomO : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hgeomLO : ∀ k, k < Vo.bp.geom.slots.length → 56 + 16 * ((Block.slotShape Vo.bp k).2.2 + 1) ≤ L
      ∧ 55 + 16 * Block.slotTerms Vo.bp k ≤ L)
    (h7 : 7 < P0.geom.slots.length)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (dmax : ℕ) (hdeg : ∀ k, k < P0.geom.slots.length → (Block.slotShape P0 k).2.2 < gP
      ∧ (Block.slotShape P0 k).2.2 ≤ dmax)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12) (hdB : Vo.pub.dBits = 12)
    (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hdPad : Vo.pub.dPad = 4096) (hlt : Vo.pub.lt ≤ ogStage.lc) (hlt12 : Vo.pub.lt = 12) (hlc : 0 < Vo.bp.logCols)
    (hOllo : O.llo = 12) (hOldo : O.ldo = 12) (hOltab : O.ltab = 12) (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    (hb : b ≤ 1)
    (hverd : Vo.pub.verdict = b) (hrowR : Vo.pub.verdictRow = Rp.row.val)
    (hcc : Vo.pub.c = Rp.out.c) (hlim : Vo.pub.limbs = Rp.out.limbs) (hdd : Vo.pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ Vo.pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, Vo.pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = Vo.pub.g0) (hcn : Rp.out.cn = Vo.pub.cn) (htn : Rp.out.tn = Vo.pub.tn)
    (hceps : Vo.pub.ceps = Rp.out.ceps)
    {E : (QB L → Dig) → Entry (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {R : (QB L → Dig) → RunSteps (jSig SrcC (List UInt8) (JInSeg Vi p) StageSeg Blk WideClaims JointProof)}
    {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
    {J : ℕ → JParams SrcC FP} {tags : Role → MTag} {cfg : BlockCfg} {fH : (HIn → Dig) → SrcC → FirstBlock FP} {l : ℕ}
    (Rt : JRt key domain L E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo)) (mtag : ℕ → MTag) (mS : ℕ → ℕ)
    (hPm : ∀ k, (J k).P.maskVerify = maskField (mtag k) (mS k))
    (hgeom : ∀ k i, i < (J k).P.geom.slots.length → 1 ≤ (slotShape (J k).P i).2.2)
    (hdecS : ∀ (G : QB L → Dig) k raw b p (fr : Core × Option (List UInt8)) fin,
      (R G).decodeFrame k raw b p = some (fr, fin) → fr.1.slots.length = (J k).P.geom.slots.length
        ∧ ∀ i sp, fr.1.slots[i]? = some sp → sp.rounds.length = (slotShape (J k).P i).1 + (slotShape (J k).P i).2.1)
    (cntA cntH : ℕ → ℕ → ℕ)
    (hdefA : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .a df.tabs = cntA k s)
    (hdefH : ∀ k s hist dr (df : SlotDef), (J k).P.define s hist dr = .ok df → cmCount .h df.tabs = cntH k s)
    (hn0 : n0 ≤ Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + 8)
    (emax : ℕ) (he : ∀ k ∈ stgDrawing P0, sshDgO k ≤ emax)
    -- the replay of the run (`jcsRepO_run`, `jcsRepO_bounded`)
    (stmtD0 : Dig → Dig) (hsd : ∀ G, Rt.stmtD G = stmtD0) (bdig0 : ℕ → Dig)
    (hbd : ∀ G, Rt.bdig G = bdig0) (st0 pos0 : Tr → Dig) (hst : ∀ G, (R G).state = st0)
    (hpos : ∀ G, (R G).pos = pos0) (decIn0 : List UInt8 → Dig → Dig → Option (JInSeg Vi p × Dig × Dig))
    (hdi : ∀ G, (R G).decodeIn = decIn0)
    (decF : ℕ → List UInt8 → Dig → Dig → Option ((Core × Option (List UInt8)) × Dig))
    (hdf : ∀ G, (R G).decodeFrame = decF)
    (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr)) (qb : ℕ → ℕ)
    (hblkB : ∀ j fr t, (blkOC j fr t).Bounded (qb j)) (hblk : JcBlkRepH R J tags cfg fH mS bdig0 blkOC)
    (decO0 : List UInt8 → Dig → Dig → Option (StageSeg × JointProof × Dig)) (hdo : ∀ G, (R G).decodeOut = decO0)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hAdv : Adv.Bounded qa)
    (hfitT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G) j (hj : j < ZK60.J.blocks), ∀ op ∈ jBlkOps (liftH G) J tags cfg (fH (liftH G)) mS (T.blk j hj),
        op.len ≤ L)
    (hcanT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), Block.CoreCanon T.outSeg.core)
    (hshT : ∀ G (T : JTrace E R (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) JT J tags cfg (fH (liftH G)) l
      (jcSegs Adv) G), StageFS.SlotsShape Vo.bp.geom T.outSeg.core)
    -- the query budget and operation count (at least OUT-C's prover's)
    (q ℓ : ℕ) (hq : qa + (1 + (Rt.hdr.length + ((2 + Rt.inLen) + ∑ j ∈ Finset.range ZK60.J.blocks, qb j))) ≤ q)
    (hℓ : Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2)
      + shapeLen Vo.bp 0 Vo.bp.geom.slots ≤ ℓ)
    -- OUT-C's opening facts: the named per-stage premise (ruling 2026-12-05T04:26:30Z)
    (εOutOpen : ℝ≥0∞)
    (hopen : JcsOpenBndOut U tag h64 key domain hs hL Vo
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S E R (fun G => jBlockSteps (liftH G) J)
      (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
      (jcSegs Adv)
      (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
        ZK60.J.blocks)) (fun o : List Op => o) εOutOpen) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J)
        (fun G => jStageStepsS (liftH G) Vi p epRoot Vo) (fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))) JT l
        (jcSegs Adv) G
      ∧ JStageIOV U jcsEv xJ (Block.absOfC (chainEncB key domain hs L hL))
          (jcLg4 domain key Rt.hdr stmtD0 st0 pos0 decIn0 Adv) epX Vi p epRoot Vo JT J tags cfg (fH (liftH G)) l
          (jcSegs Adv) Rt G
      ∧ ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b
        (jcX4 xJ key domain hs hL Rt.hdr stmtD0 st0 pos0 decIn0 Adv E R) G)
      ≤ (εOutOpen
          + ((((q + ℓ + 1) * dmax : ℕ) : ℝ≥0∞) / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig))
        + (((((q * emax
              + sqND (stgDefsV P0 2 (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks
                  + 2) (Block.absOfC (chainEncB key domain hs L hL))
                (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0
                  (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc
                  ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO)) : ℕ) : ℝ≥0∞)
              / Fintype.card K * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)
          + ((((q * shdP_eO + 2 * shdP_eO) : ℕ) : ℝ≥0∞) / Fintype.card K
              * (1 + (gP : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ^ 2
            + collBound (q + ℓ + 1) Dig + collBound (q + ℓ + 1 + 1) Dig)) := by
  subst hrA
  have h99 : 99 ≤ L := le_trans (by norm_num) hL20
  have hL81 : 81 ≤ L := le_trans (by norm_num) hL20
  have hsl : 7 ≤ P0.geom.slots.length := h7.le
  have hA : (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)).Bounded q :=
    (jcProver_bounded hAdv (fun s => jcsRepO_bounded domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0
      decIn0 decF blkOC decO0 Vo qb hblkB ZK60.J.blocks s)).mono hq
  have hpos8 : Rt.rootPos < Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + 8 := by
    unfold JRt.rootPos
    omega
  have hIOl : VwLoc (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2))
      (jCsIOO U jcsEv xJ Rt.rootPos) :=
    vwLoc_jCsIOO U jcsEv xJ Rt.rootPos _ (by omega)
  have hhost := stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0
  have h1 := jcsf_sl_bound U hU hK2 key domain hs hL hL64 hL81 P0 (fun _ => Vo.bp) 2
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga (stgHostOut P0)
    (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
      ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos)) dmax hdeg
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + (7 + 2))
    (fun k _ => by unfold stgDefPos; omega)
    (fun k sn => jcsc_vwLoc_FstO U hbij tag h64 P0 Vo n0
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
      ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) hIOl (by omega) k sn)
    (fun _ => hP) (fun _ => hgt) (fun _ k hk => ⟨hgeomO k hk, (hgeomLO k hk).1, (hgeomLO k hk).2⟩)
    (fun _ => hhost) (fun o : List Op => o) ℓ q _ hA
  have h2 := jcsf_outc_defs_bound U hU hK2 hbij key domain hs hL hL64 tag h64 P0 (fun _ => Vo) b n0
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
    ogStage.Q ogStage.e 76 rH xJ Rt.rootPos hpos8 hn0 (fun _ => hP) (fun _ => hlt) emax he hgt hgeomO
    (fun o : List Op => o) ℓ q _ hA
  have h3 := jcsf_outc_lk_bound U hU hK2 key domain hs hL hL64 tag h64 O
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) (fun _ => Vo.bp) OutcV.bga
    (fun o : List Op => o) ℓ q _ hA
  refine jcsc_prH_four ?_ hopen h1 h2 h3
  intro G hG
  obtain ⟨hacc, hio, hnot⟩ := hG
  by_cases hok : JcsOpenOutOk U tag h64 key domain hs hL Vo
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
      ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G
      ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
        ZK60.J.blocks)).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G))
  swap
  · exact Or.inl (Or.inl ⟨hacc, hok⟩)
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  have hops : (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)).run G
      = Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
    rw [jcProver_run]
    exact jcsRepO_run Rt mS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Vo G T
      ZK60.J.blocks rfl
  obtain ⟨hfit, hlen⟩ := jcspo_fitlen hL20 Rt mS cntA cntH hdefA hdefH hdecS T (hfitT G T) Vo T.outSeg.core
    (hshT G T) hgt hgeomLO
  have hlenP : (Rt.preOps mS T ZK60.J.blocks).length + 2
      = Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 := by
    rw [jpre_length Rt mS cntA cntH hdefA hdefH hdecS T ZK60.J.blocks le_rfl]
  obtain ⟨⟨ch, rs, hrd⟩, hdoom⟩ := jcspo_outc_doom_pv U tag h64 hbij hU key domain hs hL hL20 O P0 Vi p epRoot Vo b
    n0 76 rH shdP_eO xJ (fun _ => []) (jcsfF0 U P0 (fun _ => [])) rfl hP hgt hgeomO hsl hGb hOL hllo hldo hdB hlift
    htB hbo hdPad hlt hlc hOlt Rp hPv hb hverd hrowR hcc hlim hdd hwl hwD hg0 hcn htn hceps Rt mtag mS hPm hgeom
    hdecS stmtD0 hsd bdig0 hbd st0 pos0 hst hpos decIn0 hdi decF hdf blkOC hblk decO0 hdo Adv T (hfitT G T)
    (hcanT G T) (hshT G T) hnot
  rw [hlenP] at hrd hdoom
  have hfit' : ∀ op ∈ (fun o : List Op => o) ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0
      pos0 decIn0 decF blkOC decO0 Vo ZK60.J.blocks)).run G), op.len ≤ L := by
    intro op hop
    have hop' : op ∈ Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest
        ++ StageFS.stageRootOps Vo.bp T.outSeg.core 2 ++ Block.fullOps Vo.bp 0 T.outSeg.core.slots := by
      rw [← hops]; exact hop
    exact hfit op hop'
  have hlen' : ((fun o : List Op => o) ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0
      decIn0 decF blkOC decO0 Vo ZK60.J.blocks)).run G)).length ≤ ℓ :=
    le_trans (le_of_eq ((congrArg List.length hops).trans hlen)) hℓ
  -- OUT-C's verifier: the slot phase at the trace's state, and no `.out` claim
  have hv := jcsr_outC_ok T.houtC
  obtain ⟨-, -, chV, recsV, accJ, accV, t4V, t5, t6, hstV, -, -, -, -, -, -, -, -, hout, -, -, -, -, -⟩ :=
    jOutcVerify_ok (liftH G) Vo _ _ _ _ _ hv
  -- the census's `B_out` half at the common log
  obtain ⟨accW, ⟨chW, recsW, t4W, hSW⟩, hinpW⟩ := (hio T).2
  rw [hstV] at hSW
  simp only [Except.ok.injEq, Prod.mk.injEq] at hSW
  obtain ⟨-, -, hWV, -⟩ := hSW
  subst hWV
  rw [jcsr_outFrame_ops, (jOutHead_ops Rt mtag mS hPm hgeom hdecS T).1, ← runOps_append] at hstV
  -- the reading's records are the verifier's
  obtain ⟨-, -, -, -, ⟨acc0, t0', hacc0⟩, -⟩ := id hrd
  have hacc0' : StageFS.stageSlots (liftH G) Vo.bp 2 OutcV.bga T.outSeg.core
      (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest)) = .ok (ch, rs, acc0, t0') := hacc0
  rw [hstV] at hacc0'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hacc0'
  obtain ⟨hc1, hc2, -, -⟩ := hacc0'
  subst hc1
  subst hc2
  obtain ⟨Rx, hRx⟩ := jcspo_log domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
    ZK60.J.blocks Adv G
  have hinp := jcsc_hinp U xJ key domain hs hL h99 Vi p epRoot Vo Rt mS stmtD0 st0 pos0 hst hpos decIn0 hdi Adv T
    (jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
      ZK60.J.blocks)) Rx hRx accV hinpW
  have htrue := jcspd_outc_trueAt U tag h64 key domain hs hL Vo hgt n0
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
    ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hok
    (Rt.preOps mS T ZK60.J.blocks ++ rtOutcFrame Vo.stageIndex Vo.pub.wDigest) T.outSeg.core chV recsV hrd accV t4V
    hstV hout hinp
  have hterm := jcspd_outc_termAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
    ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgeomO hN
    (jcspd_ioo_value jcsEv xJ Rt.rootPos U) htrue
  -- the slot event, or every slot starts alive
  by_cases hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstO U hbij tag h64 P0 (vdWout (fun _ => Vo)) n0
        (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
        ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos)) G
      ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
        ZK60.J.blocks)).runLog G).2
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G))
  swap
  · refine Or.inl (Or.inr ⟨hfit', hlen', ?_, hterm⟩)
    by_contra hne
    exact hslot (jcsf_slotStart_of U key domain P0 _ 2 _ _ _ _ _ G _ _ hne)
  have hDV := jcspd_outc_defAt U hbij hU tag h64 key domain (Block.absOfC (chainEncB key domain hs L hL)) P0 Vo n0
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
    ogStage.Q ogStage.e 76 rH S (jCsIOO U jcsEv xJ Rt.rootPos) G _ _ hP hgt hgeomO hhost hN hN64 hIOl hslot htrue
    hok.2.1
  -- the doom: a doomed define draw, or a doomed LogUp run
  rcases jcsf_doom2 U key domain P0 (fun _ => Vo.bp) 2
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga (fun _ => []) _
    _ sshDgO shdP_eO _ G _ _ hdoom _ _ chV recsV hrd with hd | hd
  · exact Or.inr (Or.inl ⟨hfit', hlen', _, _, chV, recsV, hrd, hd, hDV⟩)
  by_cases hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) OutcV.bga G
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).run G)) hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2
        (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
        (Block.absOfC (chainEncB key domain hs L hL))
        (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0
          (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) ogStage.lc ogStage.h
          ogStage.Q ogStage.e 76 rH (jCsIOO U jcsEv xJ Rt.rootPos)) sshDgO k).St
        ((jcProver Adv (jcsRepO domain key Rt.hdr Rt.inOps Rt.inLen stmtD0 st0 pos0 decIn0 decF blkOC decO0 Vo
          ZK60.J.blocks)).runLog G).2
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []
  swap
  · refine Or.inr (Or.inl ⟨hfit', hlen', ?_⟩)
    by_contra hne
    apply hal
    intro hdr core ch rs hr k hk
    by_contra hn
    exact hne ⟨hdr, core, ch, rs, hr, ⟨k, hk, hn⟩, hDV⟩
  have hLV := shd_hLO_of_slotsT U tag h64 O
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2)
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) (by omega) rH
    (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2 + 4 + 2) key domain
    (fun _ => Vo.bp) OutcV.bga (Block.absOfC (chainEncB key domain hs L hL)) G _ _
    (jcsc_outc_slots U hbij hU key domain (Block.absOfC (chainEncB key domain hs L hL)) tag h64 O P0 Vo n0
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) rH
      (jCsIOO U jcsEv xJ Rt.rootPos) hIOl (by omega) hP hgt hgeomO hsl hGb hOL hllo hldo hltab hlt hlc G _ _ hal)
    (jcsc_outc_sum U hbij hU key domain hs hL tag h64 O P0 Vo n0
      (Rt.hdr.length + 2 + Rt.inLen + jBlksLen (jBlkLen J mS cntA cntH) ZK60.J.blocks + 2) rH S
      (jCsIOO U jcsEv xJ Rt.rootPos) hIOl hP hgt hgeomO h7 hN hN64 hGb hOL hlt12 hlc hOllo hOldo hOltab hOlt G _ _
      hok hslot htrue)
  exact Or.inr (Or.inr ⟨hfit', hlen', _, _, chV, recsV, hrd, hd, hLV⟩)

end Run

/-! ## 4. Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_doom_fix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO (jcspo_lk_doom_fix)

/-- **The bound's three leading terms evaluate below `1`** at `q + ℓ + 1 = 2^64` (slot term, `dmax = 2^10`), a
define-draw numerator `2^64·2^10` and the LogUp numerator `2^64·shdP_eO + 2·shdP_eO`, over a degree-`2` extension. -/
theorem jcsc_lead_lt_one {K : Type} [Field K] [Fintype K] [Algebra GF K] (hK2 : Module.finrank GF K = 2) :
    (((2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) : ℕ) : ℕ) : ℝ≥0∞)
      / Fintype.card K < 1 := by
  have hcard : Fintype.card K = Fintype.card GF ^ 2 := by
    rw [← hK2]
    exact Module.card_eq_pow_finrank
  have hgP : Fintype.card GF = gP := ZMod.card gP
  have hK : 2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) < Fintype.card K := by
    rw [hcard, hgP]
    unfold gP shdP_eO
    norm_num
  have hK0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [ENNReal.div_lt_iff (Or.inl hK0) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast hK

/-- The component's non-vacuity (gate convention): the doom conjuncts of the slot event and of the LogUp event of
`jcsc_outc_bound` have members at concrete instances (a slot over `GF` whose sumcheck state fails before its first
round, `jcsf_sl_doom_fix`; OUT-C's LogUp state at `stgLkOut` with the limb plane constantly `256`, doomed at every log
and header, `jcspo_lk_doom_fix`), and the bound's three leading terms evaluate below `1` (`jcsc_lead_lt_one`). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (QB 64 × Dig) × List (TItem × Dig)
  premises x := ¬ (stgLkSqV 2 0 shdP_eO (fun _ => none)
      (stgLkOut (K := GF) (Lq := 64) (fun _ _ => ((256 : ℕ) : GF)) (fun _ _ _ => 0) (fun _ _ => 0))).St
      x.1 x.2 []
    ∧ ¬ (slotSub (0 : GF) ⟨0, 1, 1, fun _ => (fun _ => (1 : GF), Fp2.zero)⟩ 0).St x.2 []
  honestAccepts _ := ∀ (K : Type) [Field K] [Fintype K] [Algebra GF K], Module.finrank GF K = 2 →
    (((2 ^ 64 * 2 ^ 10 + 2 ^ 64 * 2 ^ 10 + (2 ^ 64 * shdP_eO + 2 * shdP_eO) : ℕ) : ℕ) : ℝ≥0∞)
      / Fintype.card K < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨([], []), ⟨jcspo_lk_doom_fix 0 [] [], jcsf_sl_doom_fix []⟩, fun K _ _ _ hK2 => jcsc_lead_lt_one (K := K) hK2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO
