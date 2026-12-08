/-
Profile J v2 (D109), the S bundle's item 7 (OUT-C covers), part 38: **OUT-C's slot and define facts at a per-verdict
verifier family `F`** (FINDING J7c-6, option (a)).

`SWOutF`'s four composition lemmas fix the stage verifier reader to the constant family `fun _ => Vo`. At S the OUT-C
verifier is `voS cfg v` at the statement's verdict `v`, and the statement varies with the oracle, so a window built at
`fun _ => Vo` cannot serve every oracle. The twins here take ANY family `F : ℕ → OutcV` in the define polynomial
`SWOutA.sshΦOG`, the slot polynomial `SWOutC.stgFstOG … (vdWout F)` and the true-claims reader, with the reading's
schedule `fun _ => Vo.bp` unchanged:

* **`StOutOpenFailF`**: `SWOutF.StOutOpenFailG` with the reader `vdWout F`;
* **`jcsc_outc_slotsF`**, **`jcsc_outc_sumF`**, **`jcspd_outc_defAtF`**, **`jcspd_outc_termAtF`**: the twins of the
  `G` lemmas. Only `jcsc_outc_slotsF` needs a new premise: `hW : vdWout F (τ.take n0) = Vo` (the verdict the header
  shows is `Vo`'s; at the constant family it is `rfl`; at S it is the header's verdict absorb, `RunVerdictW.vdByte_eq`);
* **`sshΦOG_vd`**: at a view whose prefix reads back `Vo`, `sshΦOG` at `F` is `sshΦOG` at `fun _ => Vo`.

No premise carries a conclusion. Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the read-back `hW` holds wherever the
header's absorb `6` is the one-byte verdict (`vdByte_eq`); failure control: the empty prefix reads verdict `0`, not `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWOutF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF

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
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutF (JcsOpenOutOkG)

section Sec
variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **OUT-C's opening failure at a log and trace** (the union window's side event): OUT-C's opening facts
(`JcsOpenOutOkG`) and the opened claims' truth (`StgTrueAt`) do not both hold. -/
def StOutOpenFailF (U : K) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L) (F : ℕ → OutcV) (Vo : OutcV)
    (n0 hdrLen rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (G : QB L → Dig)
    (Lg : List (QB L × Dig)) (τ : List (TItem × Dig)) : Prop :=
  ¬ (JcsOpenOutOkG U xE key domain hs hL Vo hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH S G Lg τ
    ∧ StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e rA rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgMsvG U xE S (hdrLen + 3)) G Lg τ)

end Sec

section Sec
variable {K : Type} [Field K] [DecidableEq K] [Algebra GF K] {L : ℕ}

/-- **OUT-C'S BYTE SLOTS' CLAUSE EQUATIONS AT EVERY READING FROM ALIVE DEFINE STATES** (W16R2's `shd_outc_slots_run`
at a per-verdict family `F` whose read-back at `τ` is `Vo` (`hW`), its "no doomed R0 entrant" replaced by: at every reading, every drawing slot's
define state is alive before its draw). -/
theorem jcsc_outc_slotsF (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8) (absOf : QB L → Option (List UInt8))
    (xE : ColEx L) (O : OutcPub) (P0 : Block.BlockParams) (F : ℕ → OutcV) (Vo : OutcV) (n0 hdrLen rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (hIOl : VwLoc (hdrLen + (7 + 2)) csIO)
    (hn0 : n0 ≤ hdrLen + (7 + 2))
    (hP : StgSame P0 Vo.bp) (hgt : Vo.bp.geom.slots.length = Vo.bp.geom.terms.length)
    (hgeom : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hsl : 7 ≤ P0.geom.slots.length)
    (hGb : Vo.geo.bLogN = 14) (hOL : outcLay Vo.pub 14 = outcLay O 14)
    (hllo : Vo.pub.llo = 12) (hldo : Vo.pub.ldo = 12) (hltab : Vo.pub.ltab = 12)
    (hlt : Vo.pub.lt ≤ ogStage.lc) (hlc : 0 < Vo.bp.logCols)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    -- the verdict read back from `τ`'s prefix is `Vo` (at the constant family: `rfl`)
    (hW : vdWout F (τ.take n0) = Vo)
    (hal : ∀ hdr core ch rs, StgRd key domain L (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs →
      ∀ k ∈ stgDrawing P0, (stgDefSqV P0 2 hdrLen absOf
        (sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO)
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
      (sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO) sshDgO
      G Lg τ hdr core ch rs hrd hP hgeom hgt k hkl.le (hal hdr core ch rs hrd k hk) y
    obtain ⟨h1, -⟩ := stg_rd_def key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga G τ hdr core ch rs hrd hgt k q hq
    have hmv := vw_take absOf Lg (hdrLen + (7 + 2)) (stgDefPos Vo.bp 2 hdrLen k) (by unfold stgDefPos; omega) _
      (vwLoc_sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        hIOl hn0 k (ch, (rs.take k).map Block.SlotRec.draws) y) τ
    have hz' : sshΦOG U hbij xE P0 F n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH csIO
        w k (ch, (rs.take k).map Block.SlotRec.draws) y = 0 := by
      rw [hw, ← hmv, h1]
      exact hz
    have hz'' : stgΦB U hbij P0 (vdWout F (τ.take n0)).bp
        (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO w)
        (OutcV.bga ch) ((rs.take k).map Block.SlotRec.draws) k (stgWords U hbij y) = 0 := hz'
    rw [hW] at hz''
    exact hz''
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
theorem jcsc_outc_sumF (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (xE : ColEx L) (O : OutcPub) (P0 : Block.BlockParams) (F : ℕ → OutcV) (Vo : OutcV) (n0 hdrLen rH S : ℕ)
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
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrLen ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH S
        csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga (Block.absOfC (chainEncB key domain hs L hL))
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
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
      (Block.absOfC (chainEncB key domain hs L hL)) (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE ogStage.lc ogStage.h ogStage.Q ogStage.e 76 rH hdrLen (hdrLen + 4 + 2) csIO)
      (stgRvG U xE S (hdrLen + 3)) (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
      (fun _ => hgeom) (fun _ => stg_hhOut (fun (_ : Unit) (_ : ℕ) => Vo) P0 (fun _ _ => hP) () 0)
      (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩) (stgMsvG_mlin U xE S (hdrLen + 3))
      (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout F n0 _ (by omega))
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
theorem jcspd_outc_defAtF (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (F : ℕ → OutcV) (Vo : OutcV)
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
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ)
    (hM : StgMAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgDefAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO) G Lg τ :=
  ssh_defAtV U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen _ (stgHostOut P0) _ _ _
    (stgRvG U xE S (hdrLen + 3)) (stgMsvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hgt)
    (fun _ => hd) (fun _ => hhost) (ssh_hostOut2 P0) (fun k hk => ⟨(hN k hk).1, hN64 k hk, (hN k hk).2⟩)
    (stgMsvG_mlin U xE S (hdrLen + 3)) (hdrLen + (7 + 2)) le_rfl (vwLoc_vdWout F n0 _ (by omega))
    (vwLoc_stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) _ (by omega) (by omega) csIO hIOl)
    (vwLoc_stgRvG U xE S (hdrLen + 3) _ (by omega)) (vwLoc_stgMsvG U xE S (hdrLen + 3) _ (by omega))
    hslot htrue (Or.inr (ssh_hostAt_of_M U key domain _ 2 hdrLen OutcV.bga _ _ G Lg τ hM))

/-- **OUT-C'S `StgTermAtV` AT THE REAL SLOT POLYNOMIAL** from `StgTrueAt` (W16R2's `stgFR_termAt`, unchanged). -/
theorem jcspd_outc_termAtF (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hU : U ^ 2 = algebraMap GF K 7) (xE : ColEx L) (key : Option Dig) (domain : List UInt8)
    (absOf : QB L → Option (List UInt8)) (P0 : Block.BlockParams) (F : ℕ → OutcV) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH S : ℕ) (csIO : StgVw L → Block.Cm → Block.ZClaim → K)
    (G : QB L → Dig) (Lg : List (QB L × Dig)) (τ : List (TItem × Dig))
    (hP : StgSame P0 Vo.bp) (hd : ∀ k, k < Vo.bp.geom.slots.length → 1 ≤ (Block.slotShape Vo.bp k).2.2)
    (hN : ∀ k, k < P0.geom.slots.length → 0 < stgN P0 k ∧ stgN P0 k * (Block.slotShape P0 k).2.2 + 2 ≤ 512)
    (hIOv : ∀ v (cm : Block.Cm) (z : Block.ZClaim) (a : Fp2), csIO v cm { z with value := a } = csIO v cm z)
    (htrue : StgTrueAt U key domain (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (fun v _ => ((vdWout F) (v.2.take n0)).bp)
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3)) G Lg τ) :
    StgTermAtV U key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf
      (stgFstOG U hbij xE P0 (vdWout F) n0 hdrLen lc h Q e rA rH S csIO) G Lg τ :=
  stgFR_termAt U hbij hU key domain P0 (fun _ => Vo.bp) 2 hdrLen OutcV.bga absOf _
    (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO) (stgMsvG U xE S (hdrLen + 3))
    (stgRvG U xE S (hdrLen + 3)) 512 G Lg τ (fun _ => hP) (fun _ => hd) hN
    (fun _ => stg_hpolyOut (fun (_ : Unit) (_ : ℕ) => Vo) () 0)
    (stgCsvG_value U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO hIOv)
    (fun v => stgMsvG_mlin U xE S (hdrLen + 3) v) htrue

end Sec

section Sec
variable {K : Type} [Field K] [Algebra GF K] (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  {L : ℕ} (xE : ColEx L)

/-- **At a view whose prefix reads back `Vo`, the define polynomial at `F` is the one at `fun _ => Vo`.** -/
theorem sshΦOG_vd (P0 : Block.BlockParams) (F : ℕ → OutcV) (Vo : OutcV) (n0 hdrLen lc h Q e rA rH : ℕ)
    (csIO : StgVw L → Block.Cm → Block.ZClaim → K) (v : StgVw L) (hW : vdWout F (v.2.take n0) = Vo) (k : ℕ)
    (hh : List Fp2 × List (List Fp2)) (y : Fin (P0.draws k) → K) :
    sshΦOG U hbij xE P0 F n0 hdrLen lc h Q e rA rH csIO v k hh y
      = sshΦOG U hbij xE P0 (fun _ => Vo) n0 hdrLen lc h Q e rA rH csIO v k hh y := by
  show stgΦB U hbij P0 (vdWout F (v.2.take n0)).bp
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO v) (OutcV.bga hh.1) hh.2 k (stgWords U hbij y)
    = stgΦB U hbij P0 Vo.bp
      (stgCsvG U xE lc h Q e rA rH hdrLen (hdrLen + 4 + 2) csIO v) (OutcV.bga hh.1) hh.2 k (stgWords U hbij y)
  rw [hW]

end Sec

/-! ## Non-vacuity -/

/-- Premises (failure control): the empty prefix reads verdict `0`, not `1`, so `hW` is not automatic. Honest: wherever
absorb `6` is the one-byte verdict `v < 256`, the reader `vdWout F` gives `F v` (the route of `hW` at S). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := List (TItem × Dig)
  premises τ := vdByte τ ≠ 1
  honestAccepts _ := ∀ (F : ℕ → OutcV) (τ' : List (TItem × Dig)) (v : ℕ),
    Block.absAt τ' 6 = some [UInt8.ofNat v] → v < 256 → vdWout F τ' = F v

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨[], by show vdByte ([] : List (TItem × Dig)) ≠ 1; unfold vdByte Block.absAt; simp,
    fun F τ' v h hv => by unfold vdWout; rw [vdByte_eq τ' v h hv]⟩

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWOutFF
