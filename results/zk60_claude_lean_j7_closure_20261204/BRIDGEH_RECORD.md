# D102 step 7, lane J7 closure: the H-INDEXED FIRST RUNG (bridgeH record)

Finding 2 of the closure inventory (log 2026-12-05T03:15:02Z, Astra 03:03:38Z); coordinator ruling 03:16:15Z item 1:
owner the Claude J7 closure lane, ADDITIVE ONLY (`JRunBridge.lean`, `JRunSound.lean`, `JRunChain.lean` untouched).
Branch `claude/lean-j7-fourcut` (worktree `wt-lean-j7f`), closure branch and main line merged at `0c3efb39e`. Owned:
`formal/ZK60Formal/Lib/SegmentRun/JRunSoundClosure/BridgeH.lean`, `BridgeH/*.lean`, this record.

## Where the first rung enters (design note, log 03:21:18Z)
* Run level: only the separate argument `first` of `jBlockTower (liftH G) tags cfg first` inside `fun G` (`RunAcc`,
  `JTrace`, `BlockRun`, the closure's `JcBlkRep`/`JcTermRep`/`JcLenRep`/`jcBlksOps`). `jBlockSteps` does NOT read
  `(J k).first` (`Br.jBlockSteps_jpH`, `rfl`).
* Block level, too: `JParams.first` is used by `towerStep`, so `BlkInst.jp.first` is inside `BAcc`/`JBlockAcc`, `JAccW`
  and every block event (`evFirst` … `evLk`, `evIO`); `hJt : (J k).first = first` links run and block in
  `blockRun_jBlockVerify`/`jBr_of_hdr`. With J's installed rung (`firstBlock H …` replays with `firstBlockReplay H …`)
  a FIXED `jp` cannot accept what the run accepted, so `hBr` is false in general at a fixed `jp`.
* J's honest first-rung DECODE also queries the oracle (`JHonest/BlockFirstWire.decode H tags G` expands retained
  Merkle frontiers), so the representation carries an oracle-computation decode as well as a replay.

## Per-block shape and layout (Astra 03:19:39Z, final shape proof 03:20:19Z)
All 26 calibrated `BlockShape` values of `export_u1` are pairwise distinct (`cnA`: 848 vs 2600 already on blocks 0/1;
common carrier 128 x 3072); `jPk` wraps `shdU1_Pk0`, typed at `shieldShape Ly`; `RunBlkU1Doom.shieldU1LayD` gives
`W16Layout (shieldShape (shieldU1LyD h k hk)) CtU1 CwU1 CgU1 CjU1 CdU1 CfU1` per block. So the twin takes
`S : ℕ → BlockShape`, `Lay : (k : ℕ) → W16Layout (S k) Ct Cw Cg Cj Cd Cf` (common coordinate types),
`bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)`, `hW k`, `h24 k`, and `JChainD` (JChain for the dependent family).

## Proved (all only `propext`, `Classical.choice`, `Quot.sound`)
| module | what |
|---|---|
| `BridgeH/Base.lean` (part 1) | `FirstOC L SrcC FP` (oracle-indexed rung `fH`, OC decode `dec` and replay `rep` with run = the field of `fH (liftH G)` on every input, budgets `qd`, `qr`, oracle-free W2 root `w2`); `FirstOC.ofPure` (old model, budgets 0), `FirstOC.ofPure_term`; `jcDecTowerOC` (+run, +bounded); `jcTermTowerOCH` (+run = `jTowerTerm (liftH G) tags cfg (fH (liftH G) sc) …`, +bounded `qd + ((8 + |va| + |vh|) + (4 + (qr + jcChainB)))`); `jcTermOCH` (cap), `jcTermBH`; `JcTermRepH`, `JcLenRepH`; **`jcTermRepH`** (the terminal part's premise from the cap alone). Witness `ncTermH_capped`; failure fixture `ncDecTower_short`. |
| `BridgeH/First.lean` (part 2) | operation lists and fold lemmas for `firstT0`, `firstStartT`, `blockT3`; `jcFirstT0OC` (6), `jcChFp2OC` (1), `jcOldStep`/`jcOldColsOC` (A's and H's Merkle checks asked, `jcOldB G` per column), `jcBatTail`/`jcFirstBatchW_eq`; **`jcFirstReplayOC`** with `jcFirstReplayOC_run` (= `firstBlockReplay (liftH G) …`, every input) and `jcFirstReplayOC_bounded` (`jcFirstRepB G = 6 + 6 + 1 + 2k + 1 + checks + jcOldB·checks + (1 + 2·checks) + (2 + 2·checks)`; extra checks `|pos| ≤ checks`, `|gens| ≤ checks` always met); `FirstExpandOC` (the multiproof expansion as an OC) and **`jcFirstOC`** (J's installed first rung as a `FirstOC`). Witness `ncFirstRep_refuses` (no A claim: refused by the mirror with no query and by the executable), `ncFirstRepB_zero` (= 17); failure fixture `ncChFp2_not_bounded0`. |
| `BridgeH/Run.lean` (part 3) | `jcJpH`, `jcAtH` (per oracle), `jcAtH_A/_bsat/_bio` (rfl), `jcJpH_const`/`jcAtH_const` (old model = constant family); `jrun_union` (the union bound over abstract per-block events with two pointwise covers); `JChainD`, `jcEvB`, `JcBrH`, `JcCsIOD`; `jcNoEndH`, `jcCovB`, `jcCovI` (existing pointwise lemmas at `jcAtH (bi k) fH G`); **`jrun_knowledge_H`** (per-block `S k`/`Lay k`, events at `jcAtH`, same bound). Witness `jcJpH_const` + `jcJpH_moves` (the H-indexing is not vacuous). |
| `BridgeH/BlkM.lean` (part 5) | `jcPrH` (JMProf transport), `evMJ_jpH` (rfl), **`jM_boundH`** (same `jMEps` as `jM_bound`, events at `jcJpH J fH G`), `evM_jcAtH`. Witness: profile transport and constant family. |
| `BridgeH/Blk4.lean` (part 6) | `jcAt4H` (four-cut instance with the first rung at the oracle), `jcAt4H_atG`/`_base` (rfl: `(jcAt4H bi fH G).base = jcAtH bi.base fH G`), `jcAt4H_const`; **`jsc_bound4NH`**, **`jrel_bound4H`**, **`jlk_bound4H`**, **`jio_bound4H`**, **`jio_bound_run4H`**: the four-cut bounds' SAME terms for the events at `(jcAt4H bi fH G).atG … G`. Witness: parameters at two oracles share `P`, `srcA`, `srcH`, first rung moves. |
| `BridgeH/Rep4.lean` (part 7) | **`JcBlkRepH`** (block replay premise on the H-tower), `jcBlkRepH_const` (`Iff.rfl` with `JcBlkRep` at a constant family); `jcLoop_traceH`, **`jcRep_runH`**, `jr4_traceH`, `cut4_traceH`, **`jcXr_fourH`**, **`jcHcsIO4H`** (one shape per block). Witness: `Replay`'s. |
| `BridgeH/End4.lean` (part 8) | **`jrun_knowledge4H`** (`jrun_knowledge4` per block shape, events at `jcAt4H (bi k) fH G`, via `jrun_union`); **`JcBlk4NH`** (`JcBlk4N` with the `AccTJ4` facts diagonal at `jcAt4H bi fH G`; terms `eSc`/`eRel`/`eLk`/`eIO` = `JcBlk4N`'s, `ofConst` + `ofConst_e*` rfl); **`jrun_knowledge_4cNH`** (THE ENDPOINT, bound = `jrun_knowledge_4cN`'s). |
| `BridgeH/Hdr4.lean` (part 9) | **`jcHdr4H`** (`HdrOK` for the replayed four-cut blocks on every H-tower trace: `jhdrOK_of_replays` + `jcRep_runH`), **`jcBr4H`** (the endpoint's `hBr`, by `jBr_of_hdrH`). |
| `BridgeH/Br.lean` (part 4) | `jBlockSteps_jpH`; **`jBr_of_hdrH`** (`JcBrH` from `HdrOK`, by the existing `blockRun_jBlockVerify` at `jcJpH (J k) fH G`); **`jrun_knowledge_hdrH`** (`jrun_knowledge_H` on J's instance with `hBr` discharged). Witness `ncSteps_same`. |

## Commits and gates
* `2836e7441` Base, `2d3e0680d` root import, `05b2f9d24` namespace fix (j7h-g1 failed only on the witness's
  namespace). Gate j7h-g2: PASSED (110 owned typed witnesses; AXIOMS OK 841 modules / 35,912 declarations), SHA-256
  `4fb35b8c157b552b25d2fffe7e65ef4917003d8ab5356bf942a4f84a6721a456`.
* `05ac83066` Run, `5abebd1e0` root import. Gate j7h-g3: PASSED (111 owned typed witnesses; AXIOMS OK 842 modules /
  35,936 declarations), SHA-256 `51e4e385a4d528605cf744f35db17d0d3af73f6dff18b4d2e7a846179c8a9137`.
* `f3a54fb44` First, `02202d912` root import; `312acba81` Br, `5d3122b9a` root import. Gate j7h-g4: PASSED (113 owned
  typed witnesses; AXIOMS OK 844 modules / 36,012 declarations), SHA-256
  `ac02272673977499b052ea438eae6696163eec4740d18c922ca6458b49846baa`.
* `f4629025c` BlkM, `a51aabb29` root import. Gate j7h-g5: PASSED (114 owned typed witnesses), SHA-256
  `f31b5c65dbf845e49416b620e79e189d20bccde03851e559f931c28976d65e7a`.
* Name scan: every new name once (fixture `ncQ` renamed `ncQh`: clash with `Adv.ncQ`).
* Session 2: merged the main line and `claude/lean-j7-closure` as `a559c9856` (no conflict). `df8f74f8f` Blk4,
  `0696ebfcf` Rep4, `0f7fa25f5` End4, `9d1be81f0` root imports. Gate j7h-g6: PASSED (147 owned typed witnesses;
  AXIOMS OK 878 modules / 36,659 declarations), SHA-256
  `b00080c2b6859b1c266d61ae4968a4c19e9d17d23c58f6bee8498bc4bd11fb78`. `ec2a82665` Hdr4, `263e65d64` root import; gate
  j7h-g7 on `263e65d64`. Name scan: every new name once.

## Lesson (part 2)
`simp only [jcOB_some]` on a goal whose executable side is a `do` block with a tuple pattern (`let (tgt, ts) ← …`)
produced a proof the kernel could not check (19.7 GiB, deep recursion; bisected with `sorry` variants). `rw
[jcOB_some]` (once per distinct instance: `rw [jcOB_some, jcOB_some]` when both sides carry one) followed by `dsimp
only` checks at 3.8 GiB. A `have k := G.k` in the executable needs `dsimp only` (zeta) before the first `cases`.

## Part 5 (first block-bound transfer): `BridgeH/BlkM.lean`
The pattern for every block bound, checked on `M`: each existing bound is `measure_mono` into first-independent events
plus a POINTWISE cover (`jm_cover`) whose premises `hdec`/`hsq` are stated at a fixed `J`; the cover is applied at
`J := jcJpH J fH G` for the oracle at hand, `M`'s profile transported field-wise (`jcPrH`; a `JMProf` reads `J.P`
only), and the events identified by `rfl` (`evMJ_jpH`; probe at 3.7 GiB). **`jM_boundH`**: same bound `jMEps` as
`jM_bound`; premises as `jM_bound`'s except `hdec`/`hsq`, stated for the parameters at every oracle (`∀ G₀ G,
JBlockAcc key domain (jcJpH J fH G₀) k … G … → …`: at J from the frame decoder (R1b `jcDec_inst`) and the run header,
which do not read the first rung). `evM_jcAtH` (rfl): `jrun_knowledge_H`'s `hM` event is `jM_boundH`'s at `bi.jp = J`.
Witness limited to the profile transport (`jcPrH` keeps `S` and `hdrLen` at two oracles; constant family); the bound
itself is `jM_bound`'s, evaluated in J6.

## The endpoint and its interface (parts 6-9, session 2)
**`End4.jrun_knowledge_4cNH`** is `jrun_knowledge_4cN` (closure, `FourCut/EndN.lean`) with: block `k` at `S k`/`Lay k`
(`bi : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)`, `hW k`, `h24 k`, conclusion chaining `JChainD`); the run's block
tower `fun G => jBlockTower (liftH G) tags cfg (fH (liftH G))` in `RunAcc`/`CensusOK`; `hblk : JcBlkRepH R J tags cfg
fH mS bdig0 blkOC`; `hBr : JcBrH … (fun k => (bi k).base) fH` (DISCHARGED by `Hdr4.jcBr4H` from the schedule facts
of `jrun_knowledge_rt` plus `hJt`, `hjp`, `hhl`); `hdec` diagonal (`∀ k < blocks, ∀ G, JBlockAcc key domain (jcJpH
(bi k).jp fH G) k (bi k).hdrLen G ((bi k).A.run G) → …`); `f : ∀ k, k < blocks → JcBlk4NH … k (bi k) fH`. Same bound.
How the closure lane plugs in: build `JcBlk4NH` at the installed `bi k` from the same lemmas as `JcBlk4N` (e.g.
`jcHvR4`, `jcHvH4` are generic in `bi`: apply them at `jcAt4H (bi k) fH G₀` and take `G₀ := G`; `hdec` from R1b at
`jcJpH (bi k).jp fH G`); at a constant family `JcBlk4NH.ofConst` turns a `JcBlk4N` into one.

**Interface for the tower lane** (their `hFirst`/`hLater`, at the installed rung
`fH := fun H src => firstBlock H tags G kOpen nttLog allowZero src (BlockFirstWire.decode H tags G)`, `G` here the
`FirstGeo`; oracle written `Gr`):
* `hFirst : ∀ k < blocks, prH (fun Gr => evFirst U key domain hs hL k ((jcAt4H (bi k) fH Gr).atG key domain hs hL Gr)
  Gr) ≤ εfirst k`, i.e. `evFirst` at `jcAtH ((bi k).atG key domain hs hL Gr) fH Gr` (`Blk4.jcAt4H_atG`, rfl): J's
  accepting run with the parameters `{ (bi k).jp with first := fH (liftH Gr) }`, W2 good, tower claim false.
* `hLater : ∀ k < blocks, prH (fun Gr => evLater key domain k (jcAt4H (bi k) fH Gr).base Gr) ≤ εlater k`.
* `hM` at `(jcAt4H (bi k) fH Gr).base` is `BlkM.jM_boundH` (`evM_jcAtH`, with `jcAt4H_base`).

## Remaining plan (ordered)
1. (open) `FirstExpandOC` at `BlockFirstWire.decode H tags G` (item 3 below): blocked on `private` helpers of
   `JHonest/RetainedFrontier.lean` (`readInitialLevel`, `readParentLevel`, `payloadLeaf`, `nativeDig`, `node`,
   `missingSiblings`, `readRestored` are `private`); options in the coordination entry.
2. (not needed by the endpoint) the three-cut twins of `hSc`/`hRel`/`hLk`/`hIO` for `Run.jrun_knowledge_H`: same pattern
   as `Blk4` (the three-cut endpoint is superseded by the four-cut one, `FourCut/Run` fixture `fc_counter`).
## Earlier remaining plan (session 1, for reference)
1. **The other block-bound transfers at `jcAtH`** (`hSc`, `hRel`, `hLk`, `hIO` of `jrun_knowledge_H`, and the four-cut
   ones): same pattern as `jM_boundH` (cover at `jcJpH J fH G`, first-independent `hdec`/`hsq`-style premises).
2. The tower lane's `hFirst`/`hLater` at `jcAtH` (their bounds are per oracle at `firstBlock (liftH G)`, log 03:19:04Z):
   restate their final specialisation with `fH := fun H src => firstBlock H tags G kOpen nttLog allowZero src
   (BlockFirstWire.decode H tags G)`.
3. The replay twins at the H-tower: `JcBlkRepH`/`jcBlkRep_detH` (BlkRep's `jcBlkRep_src` at the tower
   `jBlockTower (liftH G) tags cfg (fH (liftH G))`, with `jcTermOCH`), then `Replay.jcRep_run`'s twin, giving
   `hHdr` of `jrun_knowledge_hdrH`; budget `TermRep`'s + `qd + qr`.
4. `FirstExpandOC` at the installed expansion `BlockFirstWire.decode H tags G` (an OC mirror of
   `RetainedFrontier.expand`), so `jcFirstOC` is fully instantiated.
5. The endpoint twin at the latest closure endpoint (`jrun_knowledge_4c`/`4b` on `claude/lean-j7-closure`), with the
   installed per-block `BlkInst4`/`JcBlk4` at `S k`/`Lay k` (the parallel closure agent's step) and `jcAtH`.
