# ZK-D2 lane record: `D2` of piece [D] (`ZkSAsm.DPartA.D2`), J v2

Branch `claude/seal-zkd2` (from `claude/seal-zkd` @ 11cc24f95, merged `claude/seal-zk` record 06c40c31c).
Files owned: `formal/ZK60Formal/Lib/SegmentRun/JPrivacy/ZkSD2*.lean`, this record, untracked `drafts/`.

## Target

`D2 W v verdict s : ShdSegL2Data GF shdP_K (AdmissibleFor R verdict) (JNativeL1Coins ..) (JNativeL1View ..)
(D1 W v verdict).view (shdSegKind s) (shdSegHosts (astHostCoeffs (hdOf W v)) s) shdP_U 7 (shdP_L2Spec s) (astQs s)`,
with `astQs s = 256`. J's block slots are `W16R2.shieldSlots = R13.shieldSlots` (`JRunInst.jPk_slots`), so
`shdP_L2Spec` is J's geometry.

## Field inventory (value at S, source, status)

| field | value at S | source | status |
|---|---|---|---|
| `hd`, `hdc` | slot degree bounds | `shdP_L2_slot_bounds` | done (`segL2`) |
| `c` | `toK` of slot t's CFS challenge `slotC` (after the define draws and `pb-slot`) | reader from `v` | public half done (`SegPub.spec` takes `cs`); reader open |
| `hc` | `c t ≠ 0` | code refusal `slotProve`: `(slotC ..).isZero` (HonestClassifyBlock.lean:139); `toK_ne_zero` | done given `isZero = false` |
| `ρ` | `vecK` of the slot's sumcheck challenges (`ρ ‖ e`; `e ∉ {0,1}` also code-checked, line 141) | reader | public half done; reader open |
| `θ` | `toK` of the mask opener's `θ` squeeze (`maskProveR`, `mTheta`) | reader | public half done; reader open |
| `P` | `mPub256 s fs θ rs idx`: `G_512`, pads after `L_s`, weights of the code functionals, ALL 256 drawn points (repeats kept) | `segMOpenPub` fields | done |
| `hm`, `hmF`, `hy`, `hsum`, `hpad` | | `shdP_M_pub_facts` (pad lemma at ANY sample map) | done |
| `hW`, `hlay` | | `segMOpenPub_hW/_hlay`, `slotAcc_codeFuns_hW_hlay` at the geometry carrier `specBP s` | done (`CodeFsAt.spec`, draft, gate pending) |
| `w` | `segMaskW s` | | done |
| `f` | J's installed slot polynomial (`ConcreteSlots.slotPolynomial`; = legacy `slotPolyK` off the selected lane, `LoopArithJ.slotPolynomial_none_eq`; selected lane: J plane terminal, `PlaneTermJ`) at the tables of the input and the Level-1 coins | | OPEN |
| `hf`, `hstd` | individual degree; standalone cube sums 0 | `IncSlotsJ.inc_legacy_facts`, `OutcSlotsJ.outc_sa_maskArith`, `BlkSlotsJ.blk_sa_maskArith`, under the code-checked α guards (D66(3)) | OPEN |
| `hsumH` | host identity | `SlotKindsJ.host_maskArith`, `BlkHostJ` | OPEN |
| `T`, `hterm` | slot terminal formula on the claims read off `D1.view` (endpoint view: Sol's; tower view: `withEp_view`, rfl) | sumcheck terminal identity (precedent `incU1SlotPolyK_at_vecK_eq_fromView`) | OPEN (largest) |

## Audit requirements, stated

1. **Every `v` and verdict.** `segPick good act` is the actual data where the answer-vector condition `good`
   holds and `segIdle` elsewhere (`c = 1`, `ρ = 0`, `θ = 0`, zero weights, so `hlay` is `0 = mfComb 0 .. = 0`;
   `f = 0`, `T = 0`). Neither needs an element of `Dt`, so verdicts with no admissible input are covered
   (`nonVacuity`: idle data over `Empty`). At refused `v` the build ignores the views (the refusal lane's
   `model_refused_at`).
2. **Fixed count 256.** The deployed opener `LeafRuleProver.maskProveR` maps over ALL 256 drawn indices with no
   deduplication; `mPub256` has one point per drawn index, `x q = 7·ω₁₂^(idx q)`, so `qOpen = 256 = astQs s` is the
   deployed opening at EVERY `v`, repeated indices included. `hpad` holds at any index map
   (`shdP_M_pub_facts`' pad lemma takes any `smp : Fin q → Fin 4096`, `q ≤ 256`). Failure control
   `nonVacuity_discriminates`: the W16R2 deduplicated count at 256 repeats of one index is 1, not 256.
3. **No x-dependent refusal.** `good` will hold only code-checked answer-vector conditions: slot challenges not
   zero, extension challenges not in `{0, 1}`, the α guards (`incAlphaBad`, `outcAlphaBad`, `jBlkTabBad`). The
   input half's facts must hold at EVERY admissible input under `good`.

## Gates and commits

- szkd2-b0: base build green (5791 jobs).
- szkd2-g1 PASSED: `ZkSD2Pub.lean` (510 L); 2444 sources, AXIOMS OK 2360 modules / 70394 decls standard 3,
  NONVACUITY OK 1627. Interfaces: `mPub256` (+ `_y _π _Wre _Wim _x _hy _hsum _hpad _hW _hlay`), `CodeFsAt`,
  `CodeFsAt.ofSlotAcc`, `SegPub`, `SegPub.ofCode`, `SegPub.idle`, `SegInp`, `SegInp.idle`, `segL2`, `segL2_view`
  (rfl), `segIdle`, `segPick` (`_pos`, `_neg`), `d2Fam`, `d2A` (exact `ZkSDAsm.dPartA_of` `D2` type).

## Plan for the rest

1. `ZkSD2Code.lean` (drafted): geometry carrier `specBP`, `specDfs`, `specFs`, `CodeFsAt.spec`, `SegPub.spec`.
2. Readers: positions of `cs`, `rhos`, `θ`, `rs`, `idx` per segment in the fixed schedule (`jIncSchedGen`,
   `jBlkFixedProgGen`, `jOutcFixedProgGen` slot loops: draws, `pb-slot`, `c`, `pb-scalar`, rounds; mask opener:
   `θ`, `q'`, `2S+2` coefficients, prox, 256 indices); `good` = the code-checked conditions above, shown implied
   by `jAccepts` (refusal lane).
3. Input half per segment kind (IN-C, block, OUT-C): `f` from J's installed slot polynomial, `hf`/`hstd`/`hsumH`
   from the JHonest slot arithmetic under `good`, `T`/`hterm` from the sumcheck terminal identity at the claims
   read off `D1.view`.
4. Hand to the decomposition lane: `segL2_view`, `SegPub.spec_P`, and the fact that `P` depends on the functionals
   only through their terms' `toK` values.
