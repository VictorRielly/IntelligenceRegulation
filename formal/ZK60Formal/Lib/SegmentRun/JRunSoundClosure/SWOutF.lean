/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 32: **OUT-C's W16R2 stage lemmas, generic in the
column extractor** (FINDING J7c-2 for OUT-C: at S OUT-C's openings are checked at rule `lrV2`, one salted query per
leaf, so v1's extraction reads no column at S's roots). Each twin is its original's name with `G` appended, the pair
`tag h64` replaced by an extractor `xE : SWExt.ColEx L`, proofs unchanged; already-twinned names (`SWLam`, `SWBaseA`,
`SWBaseB`, `SWOpen`, `SWRun`, the earlier `SWOut*` files) are used in place of their originals.

Twins (sources `Stages.OpenEv`, `WinCvStU`, `Stages.ComposeO`, `Stages.PerOutO`, `Stages.OutC`): OUT-C's opening facts **`JcsOpenOutOkG`** and the union window's side event **`StOutOpenFailG`** (at an extractor `xE`), the composition `jcsc_outc_slotsG`, `jcsc_outc_sumG`, the per-slot facts `jcspd_outc_defAtG`, `jcspd_outc_termAtG`, and OUT-C's relation layer `jcsoDataG`, `jcso_identInG`, `jcso_io0_valG`, `jcso_io0_eqG`, `jcso_outC_of_partsG`, `jcso_sat_rdG`, `jcso_doomAtG`, `jcso_tieG`, **`jcso_doom_of_not_relG`** (a refused OUT-C relation at J's matrix gives OUT-C's doom at the extractor).

No premise added. Non-vacuity (`nonVacuitySpec`, `nonVacuity`), at S's salted extractor `SWExt.cxS` (`L = 2^20`, `6`
rows): an opened column is read, and a twin of this file reads S's extractor (honest); failure control: the empty log
opens no column, so the extractor is not constant.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutE
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOpen
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWRun
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.OutC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF

open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.J ZK60.J.Run ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStU
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J ZK60.J.Run ZK60.J.Blk ZK60.Exec.Block
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsInRel jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_loc jcsr_inc_doom_run_cl)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsp_fit0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_outc_doom_run)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunDoom (jcsfF0 jcsf_doom2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (JcsOpenInOk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvSt (wLog stFullOps_fit)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStU (EvStUJ StUSl StUDf StULk)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCv (noRekey)
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open Code
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.ComposeO
open ZK60.Lib.SegmentRun.JRunSoundClosure.Adv
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.End (jcX4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsOutRel jcsEv jcsPix0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPv (jcsPvLog jcsp_jcXr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunRd (jcsr_hX jcsr_outFrame_ops jcsr_outC_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunFSO (jcsf_outc_defs_bound jcsf_outc_lk_bound)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunSl (jcsf_sl_bound jcsf_slotStart_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunPvO
  (jcsRepO jcsRepO_bounded jcsRepO_run jcspo_log jcspo_fitlen jcspo_outc_doom_pv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO (jcspd_outc_trueAt jcspd_ioo_value)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (jcsOpenEvOut JcsOpenBndOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Rep4 (JcBlkRepH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.PerOutO
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify
open ZK60.Exec.StageV (OutcV)
open ZK60.J ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OpenEv (jcsoe_ok_nil jcsoe_noRd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RdUniq (jcsu_rd_unique jcsu_acc_eq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC
open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.StageV
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.Exec.Link ZK60.StageX ZK60.TokenRun ZK60.Exec.StageCheck
open ZK60.Exec.StageV (OutcPub outcLay ocC_X)
open ZK60.Exec.StageV (OutcPub outcLay ocC_X ocC_D ocC_DSQ ocC_LIMB ocC_MULT)
open ZK60.Out (OutCPublic OutCSat sigOf)
open ZK60.Exec.StageV (OutcPub outcLay)
open ZK60.Out (OutCPublic OutCSat)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWExt
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWLam
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBaseB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutC
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutD
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutE
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOpen
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatA
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWSatB
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWRun

section Sec
variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C's opening facts**: `A`/`H`/`M` at OUT-C's parameters. -/
def JcsOpenOutOkG (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  JcsOpenOkG U xE key domain (Block.absOfC (chainEncB key domain hs L hL)) (fun _ => Vo.bp) 2 hdrLen OutcV.bga
    lc h Q e rA rH S Vo.lay.logupSumClaim G Lg τ

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C's opening failure at a log and trace** (the union window's side event): OUT-C's opening facts
(`JcsOpenOutOkG`) and the opened claims' truth (`StgTrueAt`) do not both hold. -/
def StOutOpenFailG (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ¬ (JcsOpenOutOkG U xE key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsvG U xE S (hdrLen + 3)) G Lg τ)

end Sec

section Sec
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S BYTE SLOTS' CLAUSE EQUATIONS AT EVERY READING FROM ALIVE DEFINE STATES** (W16R2's `shd_outc_slots_run`
at the constant family `fun _ => Vo`, its "no doomed R0 entrant" replaced by: at every reading, every drawing slot's
define state is alive before its draw). -/
theorem jcsc_outc_slotsG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (xE : ColEx L) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen rH : ℕ)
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
        (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO)
        sshDgO k).St Lg
        (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
          (hdr ++ StageFS.stageRootOps Vo.bp core 2 ++ Block.fullOps Vo.bp 0 (core.slots.take k))) []) :
    ShdOutcSlotsTG U key domain (fun _ => Vo.bp) hdrLen OutcV.bga xE O 76 hdrLen (stgVw absOf Lg τ)
      (shdOutcHdG U xE O rH (hdrLen + 4 + 2) (stgVw absOf Lg τ)) G τ := by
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
        (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := by
    intro k hk y
    have hkl : k < core.slots.length := by
      rw [hslen, ← hP.2]
      exact List.mem_range.mp (List.mem_filter.mp hk).1
    obtain ⟨q, hq⟩ : ∃ q, core.slots[k]? = some q := ⟨_, List.getElem?_eq_getElem hkl⟩
    have hz := stg_def_zero_of_alive key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO) sshDgO
      G Lg τ hdr core ch rs hrd hP hgeom hgt k hkl.le (hal hdr core ch rs hrd k hk) y
    obtain ⟨h1, -⟩ := stg_rd_def key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs hrd hgt k q hq
    have hmv := vw_take absOf Lg (hdrLen + (7 + 2)) (stgDefPos Vo.bp 2 hdrLen k) (by unfold stgDefPos; omega) _
      (vwLoc_sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        hIOl hn0 k (ch, (rs.take k).map Block.SlotRec.draws) y) τ
    have hz' : sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        w k (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
      rw [hw, ← hmv, h1]
      exact hz
    exact hz'
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  refine ⟨hl, fun z => ?_, fun k c => ?_, fun c => ?_, fun c => ?_⟩
  · -- LZC's single relation
    obtain ⟨e1, -⟩ := outc_lzc_clausesG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num))
      (hzk 4 (hmem 4 (by norm_num) hd4)) 12 hllo z
    obtain ⟨v3, v4⟩ := outc_lzc_valsG U hbij xE hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w hGb hOL hllo hlc
      (N := stgN P0 4) hN4 z
    have e1' : shdLzcR U hbij Vo
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 4
        * ((ch.getD 1 Fp2.zero).toK U - (shdLzcR U hbij Vo
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 4) z 3 + (ch.getD 0 Fp2.zero).toK U * algebraMap GF K (tagU8 : GF))) - 1 = 0 := e1
    rw [v3, v4] at e1'
    exact e1'
  · -- DZC's pair relations
    have e := outc_dzc_pairsG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q ogStage.e
      76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num))
      (hzk 5 (hmem 5 (by norm_num) hd5)) 12 hldo c k.val k.isLt
    rw [outc_dzc_valsG U hbij xE hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL hldo hlc
      (N := stgN P0 5) hN5 c k] at e
    exact e
  · -- TAB's relation
    obtain ⟨t1, -, -⟩ := outc_tab_clausesG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨-, v1, v2, v3⟩ := outc_tab_valsG U hbij xE hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t1' : shdTabR U hbij Vo ch
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3
        * ((ch.getD 1 Fp2.zero).toK U - shdTabR U hbij Vo ch
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 1)
        - shdTabR U hbij Vo ch
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 2 = 0 := t1
    rw [v1, v2, v3] at t1'
    exact t1'
  · -- TAB's helper pad
    obtain ⟨-, -, t3⟩ := outc_tab_clausesG U hbij hU xE P0 Vo hP ch hch ogStage.lc ogStage.h ogStage.Q
      ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w hlt ((rs.take 6).map Block.SlotRec.draws) (hlen 6 (by norm_num))
      (hzk 6 (hmem 6 (by norm_num) hd6)) 12 hltab c
    obtain ⟨v0, -, -, v3⟩ := outc_tab_valsG U hbij xE hU O Vo 76 rH hdrLen (hdrLen + 4 + 2) csIO w ch hGb hOL
      hltab hlc (N := stgN P0 6) hN6 c
    have t3' : (1 - shdTabR U hbij Vo ch
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 0)
        * shdTabR U hbij Vo ch
          (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
          (stgN P0 6) c 3 = 0 := t3
    rw [v0, v3] at t3'
    exact t3'

/-- **OUT-C'S TWO SUM FACTS AT EVERY READING** from its opening facts (`JcsOpenOkG`'s `lsc` conjunct: the `H`
opening's value-`0` LogUp sum claim true of the extracted `H` table gives `OutCSum`, `shd_outcSum_of_lscG`), the slot
start and `StgTrueAt` (slot `7`'s define polynomial vanishes, `ssh_defAllB`, which is the zero-sum row,
`shd_zsO_of_phiG`). -/
theorem jcsc_outc_sumG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (xE : ColEx L) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV) (n0 hdrLen rH S : ℕ)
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
    (hok : JcsOpenOutOkG U xE key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S G Lg τ)
    (hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL))
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      OutCSum (shdOutcHdG U xE O rH (hdrLen + 4 + 2) (stgVw (Block.absOfC (chainEncB key domain hs L hL)) Lg τ))
      ∧ ∑ j, (shdOutcHdG U xE O rH (hdrLen + 4 + 2)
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
    exact shd_outcSum_of_lscG U xE hU O hOllo hOldo hOltab hOlt rH (hdrLen + 4 + 2) _ e
  · have hhf := ssh_hostAt_of_M U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga
      (Block.absOfC (chainEncB key domain hs L hL)) (stgMsvG U xE S (hdrLen + 3)) G Lg τ hok.2.1
    have hall := ssh_defAllB U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0)
      (Block.absOfC (chainEncB key domain hs L hL)) (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgRvG U xE S (hdrLen + 3)) (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
      (fun _ => hgeom) (fun _ => stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0)
      (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsvG_mlin U xE S (hdrLen + 3))
      (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout (fun _ => Vo) n0 _ (by omega))
      (vwLoc_stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) _ (by omega)
        (by omega) csIO hIOl)
      (vwLoc_stgRvG U xE S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsvG U xE S (hdrLen + 3) _ (by omega))
      hslot htrue (Or.inr hhf)
    obtain ⟨r, -, -, hΦ⟩ := hall hdr core ch rs hrd 7 h7
    have hrl : 7 ≤ rs.length := by
      have hslen : core.slots.length = Vo.bp.geom.slots.length := hrd.2.2.2.1.1
      obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
      have hrsl : rs.length = core.slots.length :=
        (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
      rw [hrsl, hslen, ← hP.2]
      omega
    exact shd_zsO_of_phiG U hbij xE hU P0 Vo hP O hGb hOL hlt12 hlc 76 rH hdrLen (hdrLen + 4 + 2) csIO _ _
      ((rs.take 7).map Block.SlotRec.draws) (by rw [List.length_map, List.length_take]; omega) r.draws hΦ

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S `StgDefAtV` AT THE REAL `ΦO`** from `StgTrueAt`, `StgMAt` and the slot start at the real slot polynomial
(W16R2's `ssh_hDO`'s last step, unchanged). -/
theorem jcspd_outc_defAtG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hd : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hhost : ∀ k hist dr df, Vo.bp.define k hist dr = .ok df →
      df.hosted = (stgHostOut P0 k).map (fun x => (x.1, dr.getD x.2 Fp2.zero)))
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hN64 : ∀ k, k < P0.geom.slots.length → stgN P0 k < 64)
    (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hslot : StgSlotStartAt U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga (stgHostOut P0) absOf
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ)
    (hM : StgMAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgDefAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen lc h Q e rA rH csIO) G Lg τ :=
  ssh_defAtV U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen _ (stgHostOut P0) _ _ _
    (stgRvG U xE S (hdrLen + 3)) (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
    (fun _ => hd) (fun _ => hhost) (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩)
    (stgMsvG_mlin U xE S (hdrLen + 3)) (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout (fun _ => Vo) n0 _ (by omega))
    (vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRvG U xE S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsvG U xE S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inr (ssh_hostAt_of_M U key domain _ 2 hdrLen OutcV.bga _ _ G Lg τ hM))

/-- **OUT-C'S `StgTermAtV` AT THE REAL SLOT POLYNOMIAL** from `StgTrueAt` (W16R2's `stgFR_termAt`, unchanged). -/
theorem jcspd_outc_termAtG (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 Vo.bp) (hd : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hIOv : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2), csIO v cm { z with value := a } = csIO v cm z)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout (fun _ => Vo)) (v.2.take n0)).bp)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgTermAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (stgFstOG U hbij xE P0 (vdWout (fun _ => Vo)) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ :=
  stgFR_termAt U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf _
    (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3))
    (stgRvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hd) hN
    (fun _ => stg_hpolyOut (fun (_ : Unit) (_ : ℕ) => Vo) () 0)
    (stgCsvG_value U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO hIOv)
    (fun v => stgMsvG_mlin U xE S (hdrLen + 3) v) htrue

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **Stage OUT-C's committed data at a view, on J**: the `A_out` planes at header index `iA` (as W16R2's) and, as
`B_out`'s verdict row, J's plane `26` at row `row` read at the view (`jXv`), projected by `piB`. -/
noncomputable def jcsoDataG (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos row : ℕ)
    (w : StgVw Lq) : OutCData 1 12 12 12 12 where
  D := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_D) 1 w
  Dsq := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_DSQ) 1 w
  limb := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_LIMB) 12 w
  pl := fun p => stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff (ocC_X + p.val)) 12 w
  mult := stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 iA ((outcLay O 14).aOff ocC_MULT) 12 w
  bout := fun c => Exec.Block.Join.W16.piB K
    (jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (row * 4096 + msbIndex 12 c)))

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ}

/-- **OUT-C's IO identity on J** (J's `outc_identIn_w16`): OUTC-00's `In` table at the cube point `(c, 0)` is J's word
at plane `26`, column `4096·row + msbIndex c` (at `(c, 0)` `sel = 1` and the mask coefficient is `0`). -/
theorem jcso_identInG (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (P : Block.BlockParams)
    (lc h Q e rA rH iA iH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw L)
    {N : ℕ} (hN : N = 13) (c : Fin 12 → Bool) (r mr : ℕ) (hr : r < 128) :
    stgTabK U hbij P (stgCsvG U xE lc h Q e rA rH iA iH (jCsIOO U jcsEv xJ pos) w) 12 1
        (fun i : Fin N => (bit (cptS 12 c i) : K))
        (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits r 7 ++ rhoC 0 12, mr, 0⟩)
      = jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (r * 4096 + msbIndex 12 c)) := by
  unfold stgTabK stgTabW
  dsimp only
  rw [show ∀ z, stgCsvG U xE lc h Q e rA rH iA iH (jCsIOO U jcsEv xJ pos) w .inp z
      = jCsIOO U jcsEv xJ pos w .inp z from fun _ => rfl]
  rw [jcso_ioo_val U hbij hU xJ pos w P _ (0, Fp2.one) rfl 12 1 (by omega) _]
  dsimp only
  rw [selK_cptS 12 c hN, cmK_cptS 12 c hN]
  have hz : (fun j : Fin 19 => Block.ptK U (Block.xrK 12 (fun i : Fin N => (bit (cptS 12 c i) : K)))
      (fixedBits r 7 ++ rhoC 0 12) j.val) = fun a => (bit (Fin.append (msbBits 7 r) c a) : K) :=
    funext fun a => ptK_fixedBits_rho U (by omega) r c a
  rw [hz, mleAt_bit, Fp2.toK_one, jcs_outPlane]
  have hp : ZK60.B6b.TowerExec.rowIdx 19 (Fin.append (msbBits 7 r) c) = msbIndex 7 (msbBits 7 r) * 2 ^ 12
      + msbIndex 12 c := jcs_packed_index (msbBits 7 r) c
  rw [hp, msbIndex_msbBits 7 r hr]
  simp only [one_mul, mul_one, zero_mul, add_zero]
  norm_num

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {Lq : ℕ} (xE : ColEx Lq)

/-- **OUTC-00'S DEFINE POLYNOMIAL AT THE BITS OF `c`, ON J** (J's `outc_io0_val_w16`): the `A_out` plane `X` at `c`
minus J's word at plane `26`, column `4096·row + msbIndex c`. -/
theorem jcso_io0_valG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols) (hrow : Vo.pub.verdictRow < 128) (c : Fin 12 → Bool) :
    stgΦB U hbij P0 Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) (OutcV.bga ch) [] 0
        (stgWords U hbij (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0))
      = shdOutcAG U xE O rA iA ocC_X w c
        - jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c)) := by
  set y : Fin (P0.draws 0) → K := fun a => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0 with hy
  have hIO := jcso_ioDeg U hbij hU xJ pos Vo.bp.endpointLogN (OutcPrivIO Vo.pub)
  have hdraws : P0.draws 0 = 12 := by rw [hP.1]; exact hdB
  have hN : stgN P0 0 = 13 := by unfold stgN; rw [stg_slotShape hP]; show Vo.pub.dBits + 1 = 13; omega
  have hsh : Block.slotShape Vo.bp 0 = (12, 1, 2) := by
    rw [show Block.slotShape Vo.bp 0 = (Vo.pub.dBits, 1, 2) from rfl, hdB]
  let restTabs : List Block.Tab :=
    [.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩,
     .priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩]
  have hdef : Vo.bp.define 0 ⟨(OutcV.bga ch).1, (OutcV.bga ch).2.1, (OutcV.bga ch).2.2, []⟩ (stgWords U hbij y)
      = .ok ⟨.eq ((stgWords U hbij y).take 12) 0 :: restTabs, ioPoly, []⟩ := by
    have h := outcDefIO_ok Vo.pub Vo.geo (stgWords U hbij y)
    rw [hdB, hlift, htB, hbo] at h
    exact h
  have hok : ∀ t ∈ restTabs, TabPrivOK (OutcPrivIO Vo.pub) t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact tabPrivOK_a_fixed_rho _ _ _ _ _ _
    rcases List.mem_cons.mp ht with rfl | ht
    · have e := tabPrivOK_outc_io0 Vo.pub Vo.geo.bOutRow
      rw [hbo, htB, hdB] at e
      exact e
    · exact absurd ht List.not_mem_nil
  have hcanT : ∀ t ∈ restTabs, ∀ pt s, t = .eq pt s → ∀ a ∈ pt, a.Canon := by
    intro t ht pt s he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    rcases List.mem_cons.mp ht with rfl | ht; · cases he
    exact absurd ht List.not_mem_nil
  let polyK : (ℕ → K) → K := fun g => g 0 * (g 1 - g 2)
  have hpK : ∀ vals : List Fp2, (∀ a ∈ vals, a.Canon) →
      (ioPoly vals).toK U = polyK (fun idx => (vals.map (Fp2.toK U)).getD idx 0) := by
    intro vals hv
    show ((vg vals 0).mul ((vg vals 1).sub (vg vals 2))).toK U = _
    rw [Fp2.toK_mul U hU, Fp2.toK_sub U _ _ (vg_canon hv 1) (vg_canon hv 2), vg_toK_map, vg_toK_map, vg_toK_map]
  have hpDeg : ∀ g : ℕ → (Fin (stgN P0 0) → K) → K,
      (∀ idx, IndDegLE 1 (g idx)) → IndDegLE 2 (fun x => polyK (fun idx => g idx x)) := by
    intro g hg
    exact IndDegLE.mul (hg 0) (IndDegLE.sub (hg 1) (hg 2))
  have hfit : tabsFit 12 restTabs := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    rcases List.mem_cons.mp ht with rfl | ht
    · trivial
    · exact absurd ht List.not_mem_nil
  have hev := stgΦB_sa_evalG U hbij hU xE P0 Vo.bp hP ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
    (OutcPrivIO Vo.pub) (jCsIOO U jcsEv xJ pos) w hlt hIO (OutcV.bga ch) [] 0 12 1
    2 12 rfl (by omega) le_rfl rfl hsh restTabs ioPoly y hdef hok hcanT polyK hpK hpDeg
  rw [hev, ite_eq_left hfit]
  have hcube := cube_eqDraw_single (M := P0.draws 0) (N := stgN P0 0) 12 (by omega) hN y c
    (fun a ha => by
      show (if h : a < 12 then (bit (c ⟨a, h⟩) : K) else 0) = _
      rw [dite_eq_left ha])
    (fun x : Fin (stgN P0 0) → K =>
      (restTabs.map (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 0 0
      - (restTabs.map (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
        (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 1 0)
  have hcs' : cubeSum (fun x : Fin (stgN P0 0) → K => polyK (fun idx => match idx with
      | 0 => eqDrawK 12 12 1 (by omega) y x
      | j + 1 => (restTabs.map (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
          (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD j 0))
      = cubeSum (fun x : Fin (stgN P0 0) → K => eqDrawK 12 12 1 (by omega) y x *
          ((restTabs.map (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 0 0
          - (restTabs.map (stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
            (jCsIOO U jcsEv xJ pos) w) 12 1 x)).getD 1 0)) := rfl
  rw [hcs', hcube]
  show stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (jCsIOO U jcsEv xJ pos) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.a, [((outcLay Vo.pub Vo.geo.bLogN).aOff ocC_X, Fp2.one)], (outcLay Vo.pub Vo.geo.bLogN).aLog.getD ocC_X 0,
        fixedC (List.replicate 0 Fp2.zero) ++ rhoC 0 12,
        (outcLay Vo.pub Vo.geo.bLogN).aMaskBase + 2 * ((outcLay Vo.pub Vo.geo.bLogN).prefixA 0 + 0), 0⟩)
    - stgTabK U hbij Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH
      (jCsIOO U jcsEv xJ pos) w) 12 1
      (fun i : Fin (stgN P0 0) => (bit (cptS 12 c i) : K))
      (.priv ⟨.inp, [(0, Fp2.one)], 19, fixedBits Vo.pub.verdictRow 7 ++ rhoC 0 12, Vo.geo.bOutRow, 0⟩) = _
  rw [outc_identAxG U hbij xE hU O Vo rA rH iA iH (jCsIOO U jcsEv xJ pos) w hGb hOL hldo hlc hN c _,
    jcso_identInG U hbij hU xE Vo.bp ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH iA iH xJ pos w hN c _ _ hrow]

/-- **OUTC-00 AT EVERY POINT, ON J** (J's `outc_io0_eq_w16`): OUTC-00's define polynomial vanishing at every draw gives
`x(c) = X(26·width + 4096·row + msbIndex c)` in `K`, and in the base field `stgPlBG … ocC_X … c = piB (that word)`. -/
theorem jcso_io0_eqG (hU : U ^ 2 = algebraMap GF K 7) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (hP : StgSame P0 Vo.bp) (ch : List Fp2) (rA rH iA iH : ℕ)
    (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (w : StgVw Lq)
    (hlt : Vo.pub.lt ≤ ogStage.lc)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14) (hldo : Vo.pub.ldo = 12)
    (hdB : Vo.pub.dBits = 12) (hlift : Vo.pub.lift = 0) (htB : Vo.pub.tBits = 7) (hbo : Vo.pub.bOutLog = 19)
    (hlc : 0 < Vo.bp.logCols) (hrow : Vo.pub.verdictRow < 128)
    (hzero : ∀ y : Fin (P0.draws 0) → K, stgΦB U hbij P0 Vo.bp (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e
      rA rH iA iH (jCsIOO U jcsEv xJ pos) w) (OutcV.bga ch) [] 0 (stgWords U hbij y) = 0)
    (c : Fin 12 → Bool) :
    algebraMap GF K (stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c)
        = jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c))
      ∧ stgPlBG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA iA ((outcLay O 14).aOff ocC_X) 12 w c
        = Exec.Block.Join.W16.piB K
          (jXv xJ pos w (ZK60.J.blocks * ZK60.J.width + (Vo.pub.verdictRow * 4096 + msbIndex 12 c))) := by
  have h := hzero (fun a : Fin (P0.draws 0) => if h : a.val < 12 then (bit (c ⟨a.val, h⟩) : K) else 0)
  rw [jcso_io0_valG U hbij xE hU O P0 Vo hP ch rA rH iA iH xJ pos w hlt hGb hOL hldo hdB hlift htB hbo hlc hrow c,
    shdOutcA_algG] at h
  have e := sub_eq_zero.mp h
  refine ⟨e, ?_⟩
  rw [← e, Exec.Block.Join.W16.piB_alg]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **`OutCSat` from the slot facts, on J** (J's `shd_outC_of_parts_w16`). -/
theorem jcso_outC_of_partsG (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
    (pos row : ℕ) (w : StgVw Lq) {d : ℕ} (P : OutCPublic d) (b : ℕ)
    (hd : d ≤ 4096) (hlim : 32 + P.limbs ≤ 4096)
    (hio : ∀ c, (jcsoDataG U xE O iA xJ pos row w).pl 0 c = (jcsoDataG U xE O iA xJ pos row w).bout c)
    (htzc : let Dt := jcsoDataG U xE O iA xJ pos row w
      let L := shdOutcLay (algebraMap GF K) P b hd hlim
      Dt.Dsq L.z0 - Dt.D L.z0 * Dt.D L.z0 = 0 ∧
      Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 0) = 0 ∧
      2 * Dt.D L.z0 - l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - l3 (tzcLimbs (algebraMap GF K) P b Dt L 2) = 0 ∧
      Dt.Dsq L.z0 + l3 (tzcLimbs (algebraMap GF K) P b Dt L 1) - (P.ceps : GF)
        = ∑ i, liveW (algebraMap GF K) P b Dt L 0 i * liveW (algebraMap GF K) P b Dt L 0 i)
    (hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (jcsoDataG U xE O iA xJ pos row w)
      ((jcsoDataG U xE O iA xJ pos row w).D (fun _ => false)) j (msbBits 12 i.val) = 0)
    (hmar : sigOf b * limbSum (fun j : Fin P.limbs =>
        (jcsoDataG U xE O iA xJ pos row w).limb (msbBits 12 (32 + j.val))) + ((b : GF) + (P.c : GF))
      = ∑ i : Fin d, (jcsoDataG U xE O iA xJ pos row w).pl 3 (msbBits 12 i.val) * (P.wΔ i : GF))
    (hB : AllBytes (jcsoDataG U xE O iA xJ pos row w).limb (outcP1 (jcsoDataG U xE O iA xJ pos row w))
      (outcP2 (jcsoDataG U xE O iA xJ pos row w))) :
    OutCSat P (fun i => (jcsoDataG U xE O iA xJ pos row w).bout (msbBits 12 i.val)) b := by
  obtain ⟨t1, t2, t3, t4⟩ := htzc
  exact outC_of_facts (algebraMap GF K) P b (jcsoDataG U xE O iA xJ pos row w)
    (shdOutcLay (algebraMap GF K) P b hd hlim) hB
    ⟨fun c => hio c, t1, t2, t3, t4, fun i j => hdz i j, hmar⟩

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)
variable [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **`OutCSat` AT A NON-DOOMED OUT-C READING, ON J** (J's `shd_outc_sat_rd_w16`), at `τ`'s view, on J's plane `26` at
the verdict row. The IO semantics is `jCsIOO` at `ev := jcsEv`; its locality needs J's root before OUT-C's header end
(`hpos`). -/
theorem jcso_sat_rdG (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hdr : List Op) (core : Block.Core) (ch : List Fp2) (rs : List Block.SlotRec)
    (hrd : StgRd key domain Lq (fun _ => (F b).bp) 2 hdrLen OutcV.bga G τ hdr core ch rs)
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12) (hrow : (F b).pub.verdictRow < 128)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (hal : ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrLen absOf
      (sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
        (jCsIOO U jcsEv xJ pos)) sshDgO k).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key)
        (hdr ++ StageFS.stageRootOps (F b).bp core 2 ++ Block.fullOps (F b).bp 0 (core.slots.take k))) [])
    (hlk : (stgLkSqV 2 hdrLen e absOf (shd_ΛOG U xE O hdrLen)).St lg
      (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (hdr ++ Block.rootOpsA (F b).bp core)) []) :
    OutCSat P (fun i => (jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
      (msbBits 12 i.val)) b := by
  have hIOl : VwLoc (hdrLen + (7 + 2)) (jCsIOO U jcsEv xJ pos) := vwLoc_jCsIOO U jcsEv xJ pos _ hpos
  obtain ⟨hch, -⟩ := stg_rd_chal key domain _ 2 hdrLen _ G τ hdr core ch rs hrd
  have hslen : core.slots.length = (F b).bp.geom.slots.length := hrd.2.2.2.1.1
  obtain ⟨acc, t', hacc⟩ := hrd.2.2.2.2.1
  have hrsl : rs.length = core.slots.length :=
    (ssh_rd_facts key domain _ 2 hdrLen _ G τ hdr core ch rs hrd hgt hgeom acc t' hacc).1
  have hrs7 : 7 ≤ rs.length := by rw [hrsl, hslen, ← hP.2]; exact hsl
  have hmem : ∀ k, k < 7 → 0 < P0.draws k → k ∈ stgDrawing P0 := fun k hk hdk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hdk⟩
  have hd0 : 0 < P0.draws 0 := by rw [hP.1]; show 0 < (F b).pub.dBits; omega
  have hd2 : 0 < P0.draws 2 := by
    have h7 : P0.draws 2 = 7 := by rw [hP.1]; rfl
    omega
  have hd4' : 0 < P0.draws 4 := by rw [hP.1]; show 0 < (F b).pub.llo + 2 + 1; omega
  have hd5 : 0 < P0.draws 5 := by rw [hP.1]; show 0 < (F b).pub.ldo + 10 + 1; omega
  have hlen : ∀ k, k ≤ 7 → ((rs.take k).map Block.SlotRec.draws).length = k := fun k hk => by
    rw [List.length_map, List.length_take]; omega
  set w := stgVw absOf lg τ with hw
  have hzk : ∀ k, k ∈ stgDrawing P0 → ∀ y : Fin (P0.draws k) → K,
      stgΦB U hbij P0 (F b).bp
        (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2)
          (jCsIOO U jcsEv xJ pos) w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := fun k hk =>
    shd_outc_zero_rdAG U hbij key domain absOf xE P0 F b n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH
      _ hIOl G lg τ hdr core ch rs hrd hP hgt hgeom hW k hk (hal k hk)
  have hlim7 := outc_limbs_le7 P hPv
  have hkN := outc_kN_bd P hPv
  -- OUTC-00
  have hio : ∀ c, (jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow w).pl 0 c
      = (jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow w).bout c := fun c =>
    (jcso_io0_eqG U hbij xE hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) xJ pos w hlt hGb hOL hldo
      hdB hlift htB hbo hlc hrow (hzk 0 (hmem 0 (by norm_num) hd0)) c).2
  -- OUTC-02 TZC
  obtain ⟨t1, t2, t3, t4⟩ := outc_tzcG U hbij xE hU O P0 (F b) hP ch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 2).map Block.SlotRec.draws) (hlen 2 (by norm_num)) (hzk 2 (hmem 2 (by norm_num) hd2)) hGb hOL hldo hlc
    hOlt P hceps hPv.cepsa hPv.cepsb hdd hd4
  -- OUTC-05 DZC
  have hdz : ∀ (i : Fin d) (j : Fin 3), dzcCB P (jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow w)
      ((jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow w).D (fun _ => false)) j (msbBits 12 i.val) = 0 :=
    fun i j => outc_dzc_cbG U hbij xE hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
      ((rs.take 5).map Block.SlotRec.draws) (hlen 5 (by norm_num)) (hzk 5 (hmem 5 (by norm_num) hd5)) hGb hOL hldo hlc
      P hg0 hcn htn hkN hPv.tn _ (fun _ _ => rfl) _ rfl (msbBits 12 i.val)
      (by rw [msbIndex_msbBits 12 i.val (lt_of_lt_of_le (by omega : i.val < 4096) (by norm_num)), hdd]; exact i.isLt) j
  -- OUTC-04 LZC: the margin
  have hmar := outc_marginG U hbij xE hU O P0 (F b) hP ch hch 76 rH hdrLen (hdrLen + 4 + 2) _ w hlt
    ((rs.take 4).map Block.SlotRec.draws) (hlen 4 (by norm_num)) (hzk 4 (hmem 4 (by norm_num) hd4')) hGb hOL hllo hldo
    hdB hlift hdPad hlc P b hb hverd hcc hPv.c hlim hlim7 hdd hd4 hwl hwD hPv.w
  -- the bytes
  have hB := shd_outc_bytes_rdG U xE key domain absOf O hdrLen e (fun _ => (F b).bp) OutcV.bga G lg τ hdr core ch
    rs hrd hlk
  exact jcso_outC_of_partsG U xE O hdrLen xJ pos (F b).pub.verdictRow w P b hd4 (by omega) hio
    ⟨t1, t2, t3, t4⟩ hdz hmar hB

/-- **OUT-C'S DOOM FROM A FAILING `OutCSat`, ON J** (J's `shd_outc_doomAt_w16`): if `X` is J's plane `26` at the
verdict row at `τ`'s view and `OutCSat P X b` fails, every OUT-C reading has a doomed entrant. -/
theorem jcso_doomAtG (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rA rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12) (hrow : (F b).pub.verdictRow < 128)
    {d : ℕ} (P : OutCPublic d) (hPv : P.Valid) (hb : b ≤ 1) (hverd : (F b).pub.verdict = b)
    (hcc : (F b).pub.c = P.c) (hlim : (F b).pub.limbs = P.limbs) (hdd : (F b).pub.d = d) (hd4 : d ≤ 4096)
    (hwl : d ≤ (F b).pub.wDelta.length) (hwD : ∀ i : Fin d, (F b).pub.wDelta.getD i.val 0 = P.wΔ i)
    (hg0 : P.g0 = (F b).pub.g0) (hcn : P.cn = (F b).pub.cn) (htn : P.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = P.ceps)
    (X : Fin d → GF) (hnot : ¬ OutCSat P X b)
    (htie : X = fun i => (jcsoDataG U xE O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ)).bout
        (msbBits 12 i.val)) :
    StgDoomAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga hostOf absOf Fst
      (sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ pos))
      sshDgO e (shd_ΛOG U xE O hdrLen) G lg τ := by
  subst hrA
  intro hdr core ch rs hrd
  by_contra hcon
  rcases not_or.mp hcon with ⟨h1, h23⟩
  rcases not_or.mp h23 with ⟨h2, -⟩
  simp only [not_exists, not_and, not_not] at h1
  rw [not_not] at h2
  apply hnot
  rw [htie]
  exact jcso_sat_rdG U xE hbij hU key domain absOf O P0 F b n0 hdrLen rH e xJ pos hpos G lg τ hdr
    core ch rs hrd hP hgt hgeom hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt hrow P hPv hb hverd hcc
    hlim hdd hd4 hwl hwD hg0 hcn htn hceps h1 h2

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)

/-- **The stage's reading of `B_out` is `jcsOutRel`'s**: at the installed column map `jcsPix0` and projection `piB`,
J's plane `26` at the public row is the OUT-C data's verdict row, wherever the view's matrix is J's matrix. -/
theorem jcso_tieG (O : OutcPub) (iA : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos row : ℕ)
    (w : StgVw Lq) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (X : ℕ → K) (hrowR : row = Rp.row.val)
    (hX : jXv xJ pos w = X) :
    (fun i => jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 X ZK60.J.blocks (Rp.row, i))
      = fun i => (jcsoDataG U xE O iA xJ pos row w).bout (msbBits 12 i.val) := by
  funext i
  have hi : i.val < 2 ^ 12 := by
    have h1 : i.val < 3072 := i.isLt
    omega
  unfold jcsPlane jcsoDataG
  dsimp only
  rw [msbIndex_msbBits 12 i.val hi, hX, hrowR, jcsPix0_eq]

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) {Lq : ℕ} (xE : ColEx Lq)
variable [DecidableEq K] (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **OUT-C'S DOOM FROM A REFUSED `jcsOutRel`, ON J** (S2's conclusion): at the installed reading (`π := piB`,
`pix0 := jcsPix0`), with the statement's verdict bound `b ≤ 1` (premise (d), ruling 2026-12-05 01:32:00Z: the
statement construction's check `ClassifyRunStatement::new_chunk`, `vdChk_le`, named here until J's verifier model
carries it), OUT-C's public data `(F b)` matching `Rp.out` and `Rp.row`, and the view's matrix being J's matrix (`hX`),
a refused `jcsOutRel` dooms every OUT-C reading at `τ`. -/
theorem jcso_doom_of_not_relG (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (absOf : QB Lq → Option (List UInt8)) (O : OutcPub) (P0 : Block.BlockParams)
    (F : ℕ → OutcV) (b n0 hdrLen rA rH e : ℕ) (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hpos : pos < hdrLen + (7 + 2))
    (hostOf : ℕ → List (ℕ × ℕ)) (Fst : StgVw Lq → (k : ℕ) → StageFS.SeenS → (Fin (stgN P0 k) → K) → K)
    (hrA : rA = 76)
    (G : QB Lq → Dig) (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 (F b).bp) (hgt : (F b).bp.geom.slots.length = (F b).bp.geom.terms.length)
    (hgeom : ∀ k, k < (F b).bp.geom.slots.length → 1 ≤ (Block.slotShape (F b).bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length) (hW : vdWout F (τ.take n0) = F b)
    (hGb : (F b).geo.bLogN = 14) (hOL : outcLay (F b).pub 14 = outcLay O 14)
    (hllo : (F b).pub.llo = 12) (hldo : (F b).pub.ldo = 12) (hdB : (F b).pub.dBits = 12)
    (hlift : (F b).pub.lift = 0) (htB : (F b).pub.tBits = 7) (hbo : (F b).pub.bOutLog = 19)
    (hdPad : (F b).pub.dPad = 4096) (hlt : (F b).pub.lt ≤ ogStage.lc) (hlc : 0 < (F b).bp.logCols)
    (hOlt : O.lt = 12)
    (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (hPv : Rp.out.Valid)
    -- premise (d): the statement's verdict bound
    (hb : b ≤ 1)
    (hverd : (F b).pub.verdict = b) (hrowR : (F b).pub.verdictRow = Rp.row.val)
    (hcc : (F b).pub.c = Rp.out.c) (hlim : (F b).pub.limbs = Rp.out.limbs) (hdd : (F b).pub.d = shieldS0.d)
    (hwl : shieldS0.d ≤ (F b).pub.wDelta.length)
    (hwD : ∀ i : Fin shieldS0.d, (F b).pub.wDelta.getD i.val 0 = Rp.out.wΔ i)
    (hg0 : Rp.out.g0 = (F b).pub.g0) (hcn : Rp.out.cn = (F b).pub.cn) (htn : Rp.out.tn = (F b).pub.tn)
    (hceps : (F b).pub.ceps = Rp.out.ceps)
    (X : (QB Lq → Dig) → ℕ → K) (hX : jXv xJ pos (stgVw absOf lg τ) = X G)
    (hnot : ¬ jcsOutRel Rp (Exec.Block.Join.W16.piB K) jcsPix0 b X G) :
    StgDoomAtV U key domain P0 (fun _ => (F b).bp) 2 hdrLen OutcV.bga hostOf absOf Fst
      (sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH (jCsIOO U jcsEv xJ pos))
      sshDgO e (shd_ΛOG U xE O hdrLen) G lg τ := by
  have hrow : (F b).pub.verdictRow < 128 := by rw [hrowR]; exact Rp.row.isLt
  have hns : ¬ OutCSat Rp.out (fun i => jcsPlane (Exec.Block.Join.W16.piB K) jcsPix0 (X G) ZK60.J.blocks (Rp.row, i))
      b := fun h => hnot ⟨hb, h⟩
  exact jcso_doomAtG U xE hbij hU key domain absOf O P0 F b n0 hdrLen rA rH e xJ pos hpos hostOf Fst hrA G lg τ hP
    hgt hgeom hsl hW hGb hOL hllo hldo hdB hlift htB hbo hdPad hlt hlc hOlt hrow Rp.out hPv hb hverd hcc hlim hdd
    (by decide) hwl hwD hg0 hcn htn hceps _ hns
    (jcso_tieG U xE O hdrLen xJ pos (F b).pub.verdictRow (stgVw absOf lg τ) Rp (X G) hrowR hX)

end Sec

/-! ## Non-vacuity -/

/-- Premises (failure control): at `L ≥ 2^20` S's salted extractor reads no column from the empty log. Honest: it reads
an opened column, and this file's twins read it. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := ℕ
  premises L := 2 ^ 20 ≤ L ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (c : ColR 6) (rb : Option (List UInt8)),
    cxS tag L h64 1 6 [] rb 0 ≠ c.1
  honestAccepts L := (∀ (tag : MTag) (h64 : 64 ≤ L) (hr : 32 + 8 * 6 ≤ L) (s ℓ sib root : Dig) (c : ColR 6),
      ℓ ≠ root →
        cxS tag L h64 1 6
          [((saltedMerkleEncB tag L 6 h64 hr).leafQ s c, ℓ), ((saltedMerkleEncB tag L 6 h64 hr).nodeQ ℓ sib, root)]
          (some root.toList) 0 = c.1)
    ∧ ∀ (tag : MTag) (h64 : 64 ≤ L) (key : Option Dig) (domain : List UInt8)
      (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (Vo : OutcV)
      (hdrLen lc h Q e rA rH S : ℕ) (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)),
      JcsOpenOutOkG (1 : GF) (cxS tag L h64) key domain hs hL Vo hdrLen lc h Q e rA rH S G Lg τ
        = JcsOpenOkG (1 : GF) (cxS tag L h64) key domain (Block.absOfC (chainEncB key domain hs L hL)) (fun _ => Vo.bp) 2
          hdrLen OutcV.bga lc h Q e rA rH S Vo.lay.logupSumClaim G Lg τ

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(2 ^ 20 : ℕ), ⟨le_rfl, fun tag h64 c rb => SWOutA.fx_nil_ne tag h64 c rb⟩,
    fun tag h64 hr s ℓ sib root c hne => cxS_two tag (2 ^ 20) h64 6 hr s ℓ sib root c hne,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF
