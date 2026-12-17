# Privacy (b1) lane record: point-by-point exposure for J v2 (D110)

Branch `claude/seal-priv-b1`, branched from `claude/seal-priv` at `7795179c5`. Ruling D110 (2026-12-07): the privacy
route for J v2 (`jDeployedShieldProtocolS`) is (b1), point-by-point exposure; guardrail: the generic exposure /
conditioning lemma first, and an early check of the step-5 `hdecomp_some` shape. Paths below are under
`formal/ZK60Formal/Lib/SegmentRun/JPrivacy/` unless stated.

## 1. Session 1

### 1.1 The generic conditioning lemma (`B1Exposure.lean`, gate sb1-g1, commit `834a92124`)

The draws `Ω` of one receipt are the coins and the oracle answers. A point EXPOSES a coordinate when its query is
injective in it with everything else fixed. Which coordinate may depend on earlier answers: a selector
`σ : Ω → B1Lens Ω E` picks a lawful coordinate view (`get`/`set`) at every draw. The one condition, `LineInv σ`: the
selector is constant along its own selected line `e ↦ (σ ω).set ω e` (it does not read the coordinate it selects).

- `b1Swap_involutive`: `(ω, e) ↦ ((σ ω).set ω e, (σ ω).get ω)` is an involution of `Ω × E`. This is the conditioning
  argument: resampling the selected coordinate is a measure-preserving bijection even though which coordinate is
  selected varies with `ω`.
- **`b1_line_card`**: if every selected line meets an event in at most `m ω` points, `#event · |E| ≤ Σ_ω m ω`.
- **`b1_fresh_uniform`** (the distributional form): `#{rest ∈ S ∧ get = e} · |E| = #{rest ∈ S}`: the selected value is
  uniform and independent of the rest of the draws, for every set `S` of rests.
- Corollaries: `b1_hit_card` (`#{q = z}·|E| ≤ |Ω|`), `b1_hit_card_on` (inside a line-invariant class), `b1_pair_card`
  (an earlier point is constant along the later point's selected line, i.e. FRESH, or always different from it, i.e.
  FORMAT-SEPARATED, the choice per line: `#{q' = q}·|E| ≤ |Ω|`), `b1_mem_card` (a query set read off a line-invariant
  output: `#{q ∈ Z (g ω)}·|E| ≤ |Ω|·m`).
- Fixtures: adaptive selector on `Fin 3 → Bool` (`toy_hit`: bad event of mass `2/8 > 0`, bound `1/2 < 1`). Failure
  fixtures: a selector reading its own coordinate gives a biased "fresh" value (`toySelf_biased`: `6/8`, not `1/2`);
  a coordinate reused by an earlier point with the same format collides on every draw (`toyReuse_pair_gt`).

### 1.2 The receipt-model specification (`B1FSSpec.lean`)

`B1ExposureSpec M x H` (per point and draw: a selected single coordinate `sel`, line-invariant and exposed; per pair:
the earlier point fresh or format-separated along the later point's line; the directly read oracle points `dep` inside
one finite `depF`; double points `dbl`/`sel₂` (Merkle nodes, both children) for the `2^-512` rate; per value vector,
a coin lens for every hidden point that the receipt does not read; per-draw caps `nS`, `nD`, `nH`). Proved:
`B1ExposureSpec.hK`, `.hKc`, `.hU`, exactly the three counting premises of `ZKW16.FSModel.fs_step`, with bounds
`N·nS/|D| + N·nD/|D|²`, `pairs·(N/|D|) + k·(N·|depF|/|D|)`, `nH·(|C|·q₂/|D|)`. Lenses `valLens`, `coinLens`,
`valPairLens`; `b1_line_card_on` (the conditioning lemma on a class closed along the selected lines, Neon's note (b)). Toy `toyM`/`toySpec` (3 points, a hidden salt, a chain point, a point whose exposed answer is chosen by a
coin; when it reads the same answer as point 1 it is format-separated): all fields constructed; `toy_hidden_hit`
(mass `> 0`, bound `2/4 < 1`). Failure fixture `toyReuse_noPair`.

### 1.3 What (b1) discharges in the witness (`B1Witness.lean`)

`JDeployedB1WitnessS` = `DeployedV2Witness.JDeployedDagFSSaltWitnessS` with exactly two premise changes, and
`jDeployedS_zkL_and_sem_d63_b1` has the SAME conclusion as `jDeployedS_zkL_and_sem_d63` (`ZeroKnowledgeL` /
`SemanticHidingL` of `jDeployedShieldProtocolS`, `εzkTarget`, leakage `jPublishedLeak R geom`):
- `ord` and `dagSpec : ∀ W x H, J194DagModelSpecR (FM W) (hk W) ord x H` are REPLACED by
  `expSpec : ∀ W x H, JB1Spec (FM W) x H` (a `B1ExposureSpec` with `nS ≤ chain + leaves`, `nD ≤ nodes`,
  `nH ≤ leaves`, `2·|depF| ≤ pts`). `J194DagModelSpecR → JCausalFSSpecR → JPointCountSpec` was used only for `hK`,
  `hKc`, `hU`; `jB1_hK`, `jB1_hKc`, `jB1_hU` give them at the SAME budgets `jProgBudgetK`, `jCollBudgetKc`,
  `jHidBudgetKU`, so `hrK`/`hrKc`/`hrKU` are the existing `jPointCountSpec_hr*` and `jZKShape` is unchanged. The
  exact schedule (`JScheduleOrder`, the exact 243,629,886-point inventory) is no longer asked; `hk : k = pts` stays
  (padding).
- `hc : ShdHostCoeffs shdP_K` becomes `hc W v` (the host coefficients `ν` are Fiat–Shamir challenges; Neon's point (i),
  accepted by the coordinator). Generic twin `JVerdictB1Witness` (`SaltAwareHiding.JVerdictNativeFSSaltWitness` with
  this one change) and its `jVerdictB1_hHV`, `_zeroKnowledge`, `_zkL_and_sem_d63`.

### 1.4 Step 5: `hdecomp_some` at every fixed answer vector (D110 guardrail; posted on the log first)

- At a fixed `v`, S's refusals at IN-C α (`incAlphaBad (incCtx V.pub ch)`, over the whole public vocabulary), OUT-C α
  (`outcAlphaBad ch`) and kinds 0–4 (`lineBad`, zero, degenerate, `ν`/batching) are functions of `v` and public data,
  so `build W v` reproduces them. The challenge-dependent L1/L2 premises (`ChallengesOk`, `c ≠ 0`, `cmB ≠ 0`) coincide
  with those refusals; `ChainAt.Coset`/`Honest` do not depend on challenges (`FoldChain` is an identity at every
  `ρ`; `Coset` is the public domain). At refusal `v`, `D1 W v` can be taken at any good parameters (build ignores it).
- Blocks were the exception (J8 FINDING 7): J's Lean block prover did not refuse when the block LogUp α hits a table
  value, and there its output depends on the witness's multiplicities. The Rust refuses on public data
  (`hashline/src/private_block/protocol.rs` 2746–2784, `table_helper` / `range_table_helper`: every table entry is
  inverted, any zero refuses). Charging that set (Neon's option) costs `≈ 26·2^17/|Fp2| ≈ 2^-106.3` per proof against
  `2^-120` per proof in `εzkTarget`, so it does not fit. **Coordinator ruling: option (a), a model correction (S's
  block prover refuses when α hits any block table entry), made by privacy A; not a decision for Victor; target
  unchanged.** Merge `claude/seal-priv` after "S CORRECTED (block alpha refusal)".
- No restated `hdecomp_some` is needed after that correction: the approved shape (every `v`) stands.

### 1.5 Structural tags for re-queries (`B1Tagged.lean`)

A memo keyed by query VALUE breaks `LineInv`: moving one fresh answer along its line makes some later query equal an
earlier one for one value of the answer, which shifts every later point index. So the model's memo is STRUCTURAL:
`TOC` tags each query `fresh` or `again p` (a re-query of the `p`-th fresh point); the model answers by the tag.
`TOC.mrun_eq_run` (on an honest program the model run with the real answers is the real run: `hP`),
`TOC.mrun_log_take` (the first `m + 1` points depend only on answers below `m`: `Causal`), toy `toyT` (leaf, node,
the verifier's re-query of the leaf, a branch-dependent point), failure fixture `toyBadT` (a mis-named re-query).

## 2. Plan for per-site tagging against pOC's log interface (step 3; no per-site code yet)

1. **Tagged form of pOC.** Privacy A's `pOC` (QLBase `OC`, log `OC.queries G A`, `mem_queries_bind`, `qlPos_bind`,
   `queries_bind_prefix`) gets a tagged twin `pTOC` with `TOC.toOC pTOC = pOC` (a forgetful map, to be added with
   `run`/`queries` equalities), so `hrun`/`hbd` are unchanged. Tags: every first commit query `fresh`; every query of
   the prover's re-run verifier (`replayOC`, `verifyBaseOC`, `jointVerifyX`, `verifyReceiptR`) `again p`, `p` the
   position of the committing query (a function of earlier answers is allowed). Honesty per site: the re-run
   recomputes the same input (leaf from the opened column and salt, node from the path), which is the verifier's
   completeness on honest data.
2. **FM from the tagged program.** `k := jZKShape.pts`; point `i` = the `i`-th fresh query of a REFUSAL-FREE total
   twin of `pTOC` (it keeps asking the honest schedule after a failed check and returns the refusal output at the
   end), padded with dummy points of a reserved tag up to `pts`. The total twin makes every selector structural (no
   point's kind or index depends on a refusal decision); `hP` holds because the refusal output reads no post-refusal
   answer. Pads: singles until `chain + leaves`, then doubles, so the per-draw caps hold. `Causal` from
   `TOC.mrun_log_take`; `dep` = the eight header absorbs and the start squeeze read through `H` (`depF`, 9 queries).
3. **Per-site tags** (each a `sel` choice plus its `LineInv`, `Exposes`, `pair` facts), by site kind:
   - salted leaf `H(salt ‖ column)`: `coinLens (saltB1Lens (jFullSaltedSaltLens ..) ℓ)`, `ℓ` structural; hidden
     when unopened (`hsel` = the same lens, `hout`: the receipt never reads an unopened salt);
   - Merkle node `(tag.node, l ‖ r)`: `dbl`, `sel₂ = valPairLens jl jr` (children's positions, structural), single
     `sel = valLens jl`;
   - transcript absorb of a root/digest and squeeze: `valLens` of the previous chain answer; the posTag fork pair is
     format-separated (`squeezeQ_ne_absorbQ`, 47 vs ≥ 48 bytes); block `k`'s end tag and block `k + 1`'s start tag
     are one fresh point plus an `again` (`emitBlockR_end_eq_next_start`);
   - pads (Neon's note, 12:27:34Z, agreed): never constant dummy queries (they would break `exposes`); pad `i` is
     `(padTag, i, v (i − 1))` (`valLens (i − 1)`; a double pad reads `v (i − 2), v (i − 1)`), format-separated from
     every real query and from other pads by `i`, and VISIBLE (`vis v i = True`, recomputable from `v`), so
     `exposes`, `pair` and `vis_pts` hold on refused draws too.
   - if (b1) is applied on the oracle itself (e.g. J8's `hFresh`), selectors are only line-invariant on a good class
     (no earlier hit); use `B1FSSpec.b1_line_card_on` (a class closed along the selected lines).
4. **`pair` per kind**: fresh unless the earlier point reads the same answer (then the format argument above);
   the only such readers are the posTag fork and Merkle siblings (both children read only by their parent).
5. **Open risks**: (a) every selector must be structural in the total twin (to be checked site by site; the
   adaptivity in the opened positions only affects `again` tags and `vis`, not `sel`); (b) the closed query count of
   `pTOC` against `jZKShape.qp` (privacy A's check, Neon's point (2)); (c) the σ tail-chain shear on a 2-row toy
   before `D1` (Neon's point (ii), second half).

## 3. Gates and commits

- `sb1-c1`, `sb1-c2`: checks of `B1Exposure.lean`; `sb1-c3`: axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `sb1-g1`: `zk lean` PASSED (1292 modules; AXIOMS OK 47561 declarations). File SHA-256 before and after the gate
  `0886bd40f65bda9782eb2b6030f2961e848df3574f40957a0ddda72fd61b370b`. Commit `834a92124`.
- `sb1-c4`..`sb1-c13`: checks of `B1FSSpec`, `B1Tagged`, `B1Witness` (and axiom prints: `jDeployedS_zkL_and_sem_d63_b1`,
  `B1ExposureSpec.hKc`, `b1_line_card_on`, the `nonVacuity` theorems: `propext`, `Classical.choice`, `Quot.sound`);
  `sb1-b1`: module build of `B1FSSpec`.
- `sb1-g2`: `zk lean` PASSED (AXIOMS OK 1295 modules / 47821 declarations; log SHA-256 `d026659ad967e76492ae7da4db99b059de3348fb120f48ed0116787dab1cdff8`). The three
  files hashed before the gate and checked after it (unchanged): `B1FSSpec.lean`
  `29e5bdbfb1e97f6fe0fbe0e16c7c521de800144ee2bb308ef3794588f451abc8`, `B1Tagged.lean`
  `6961de07acfff7c64b0a1aa25a91d886aa3aed1a1743a58b04d607e2b0143c34`, `B1Witness.lean`
  `11452e70d36f627fe97b5431858bf3ee1899dc2e376e9abf2499cc7e3e6b9e59`.
- `sb1-g3`: `zk lean` PASSED (root imports of the four files; log SHA-256
  `a0000242605f1a14e7924ee1cf0d83af30a103b89f3e621f52955750427dbacf`), commit `5367b53e1`.
- Merge of `claude/seal-priv` (`b2a09e3c8`: privacy A's S correction `LeafRuleRunC` (block α refusal at `jBlkTabBad`,
  public: `tabBadAt` tests every entry of the 16 `export_u1` table columns), `DeployedV2` on the corrected chain, pOC
  parts 6–8). Root-import conflict resolved keeping both sides. `jDeployedShieldProtocolS` in `B1Witness` is the
  corrected protocol. Gate `sb1-g4` on the merged tree PASSED (AXIOMS OK 1299 modules / 47960 declarations; log SHA-256
  `d7679e383ce12657b90386c72414b68ad67f6597a62bc3f3463bb036d95a7e2d`).

## 4. Session 2: the sigma-shear test (D110 guardrail) and the route to D1

Merged `claude/seal-priv` (`6fe69ec63`: pOC part 9 `QLFirst`, main line `dd9d0a85f`); root-import conflict resolved
keeping both sides; gate `sb1-g5` PASSED; merge commit `8b9efe5fb`.

### 4.1 FINDING: the planned shear fails (`B1Shear.lean`, gate sb1-g6, commit `627dbbfdd`)

Privacy A's plan (record 9.1 there): keep the first-rung coins, shear only the tail coins by `s(delta)`. It fails:
- `baseView_claim_eq`: BASE's view determines its claim (`lambda != 0`); `tail_view_ne_of_claim_ne`: with different next
  claims the tail views differ at EVERY pair of tail coins, so no tail map works;
- `carry_claim_sub`: with the first-rung coins kept, the next claim moves with the pads by
  `sum_t a_t (x_t^n - 1) sum_l (rowFold L (p - p'))_l x_t^l`; for `p' = basePad p` this is not zero in general;
- `toy_shear_fails`: two-row chain over `shdP_K` meeting `ChainAt.Ok`, model pads `(U, 0)`, deployed `(0, 0)`.
Recorded as a failure fixture (coordinator: keep it). Gate sb1-g6 PASSED (file SHA-256
`f3e428f18167e4b9d06637ed858a04b8bb7152a0de0b09f0fcfce675f4eb2d87`, unchanged after the gate).

### 4.2 Options considered

- (A) shear the first rung's U constant word too (`toy_shearU_claim`, `toy_shearU_tail` pass at the toy). Its bad set:
  every compensating coefficient vanishes only at BAT scalar `0`; S does not refuse it (`JGeom.tower.allowZero = true`;
  Rust `wide/row_fold/native/tower/joint.rs:117`, `:137` draw with `allow_zero = true`; `/2` block towers call
  `allow_zero_draws`, `hashline/src/private_block/block_compact.rs:106`; `bat.rs:40-46` refuses zero only without
  `allow_zero`). A slack lemma (`B1BadSlack`, draft, not gated: existing per-receipt terms use at most `2^-121` of the
  `2^-120`, so `27/|K| <= 2^-121` fits) hit a 32 GiB build blow-up in its `|shdP_K|` lemma and was shelved when (B')
  arrived; draft kept outside the tree.
- (B) base-valued first-rung pad coins: changes `JFullSaltedCoins`; not needed.
- **(B') (Neon, coordinator ruling: take it if the toy passes): CHECKED, passes** (`B1BasePad.lean`, gate sb1-g7):
  the deployed first rung hides directly. With base data and a base domain, the column shift absorbing `D - D'` is
  taken base-valued (`exists_pad_absorb` over `GF`), and `basePad (z + iota d) = basePad z + iota d`
  (`basePad_add_lift`); the U shifts are `laterView_shift`'s; the next claim reads the pads only through the opened
  columns (`carry_claim_congr`, any `L`). No division by a challenge: holds at every `v` (BAT scalar, `u`, `eps`,
  `lambda` zero included). `laterView_shift_base`, `basePadStage_shift`, `basePadChain_lawHides` (generic, any
  first rung in front of any hiding chain), fixture `toy_basePad_law_eq` (two different base rows, same claim, equal
  laws of the deployed view at the toy). Gate sb1-g7 PASSED (file SHA-256
  `343f997f987be796e1ac0f38280166daf6e919f51c5444ab2a10582de14b39ff`, unchanged after the gate), commit `1f8f9469c`.

### 4.3 What (B') still needs (my estimate; Neon's "about 35 lines" covers only the stage shift, done above)

`sigma = Equiv.refl` works only if `D1`'s view IS the deployed (base-pad) view: with the existing `JNativeL1Data.view`
(K pads) no `build` reproduces the deployed output at `sigma = refl` (the deployed tail differs from the model's by the
folded imaginary pad parts at all `Q` coefficients, which the model view does not determine; cf. 4.1). So:
1. `JNativeL1DataB` (twin of `NativeSourceAndTrace.JNativeL1Data`): same fields, `buildJ`/`buildB` producing BASE head
   data (`Fin r -> Fin n -> GF`, mapped), `X` base (`cosetH` base); view with the first-rung pads through `basePad`;
   `jNativeL1B_law_eq` from twins of `jExec54_boundaryTower_sharedSourceFill_law_eq` and
   `jBlockTowerV2_sharedSourceFill_law_eq` using `basePadChain_lawHides`: about 300-450 lines.
2. `jNativeTwoLevelB_law_eq`: the L2 layer is generic in the L1 view (`ShdSegL2Data ... D1.view`), so a short
   restatement: about 50-100 lines.
3. `B1Witness`: the `D1` field at the twin type and `sigma` dropped (or `Equiv.refl`): about 50-150 lines.
4. Obligation at construction (unchanged from privacy A's 9.1): the first-rung data are base-valued. To check: the
   joint source's terminal values (`GF x GF` pairs) must enter the source rows as two base cells, not as one `shdP_K`
   element, as the Rust source rows are `Fp` words. If they do not, (B') fails for those rows: FINDING then.

### 4.4 Revised plan and estimate

1. (B') integration, items 1-3 above: about 400-700 lines (my lane, new files plus my own `B1Witness`).
2. Item 2 of the brief (tagged twin of pOC): not started this session (the shear test and the (A)/(B') evaluation took
   the session). Design unchanged (section 2); a generic layer first (`TOC.toOC`, tagged `bind`, refusal-free total
   `obind`/`ebind`, fresh-count positions), then per-site tags: about 1,500-2,500 lines over the pOC parts.
3. Items 3-4 (`FM`/`expSpec`, `D2`/`build`/`hdecomp_some`): as in section 2, after 1 and 2.

## 5. Session 3: (B') integrated, the generic tagged-program layer

Merged `claude/seal-priv` (privacy A's QL parts 10-13, gates spriv-g23/g24); merge commit `820798d01`, gate `sb1-g8`
PASSED (AXIOMS OK 1306 modules / 48181 declarations; log SHA-256
`c69b79c395268b933eaa16996e9bb606a22eee21831d36b008218884a77a79e6`).

### 5.1 Risk check before D1 (passed)

The first-rung data are base-valued in S and in the deployed code, joint terminals included:
- S: the joint source is the plane message, each site's mask pair as TWO base cells (`ShieldSample.prepare`:
  `((pair i).c0, (pair i).c1)`, flattened by `packOwned`), and the unused fill; all mapped by `Fp2.fromBase`
  (`CommitTotal.jointSourceRowsOk` checks `c1 = 0` on data and pads). The first-rung pads are `idealBaseWords` of the
  coins (`DeployedV2.jInstallSourcePads`), i.e. `basePad`.
- Deployed code: `SourceSchedule` draws each site mask as `[coins.base(), coins.base()]`, `pack_owned` flattens them
  into the `Vec<Fp>` message; the joint `prove_first` reads words and pads by `Fp2::from_base`; block A/H sources are
  `Vec<Fp>` likewise.

### 5.2 (B') at Level 1 (`B1L1Base.lean`, gate sb1-g9, commits `29922042c` + root imports `98e67ee95`)

- `base_of_coset`, `baseDom_of_cosetRung`: a coset domain with a base shift and order `2^k` (`k ≤ 32`) is base-valued
  (via `rootFp_isPrimitiveRoot`), so the base domain `basePadChain_lawHides` needs is DERIVED, not a new premise.
- `padsCoinsVia`, `basePadStage_shift_fill`, `basePadTower_with_first_fill` (twin of `tower_with_first_fill`).
- `jExec54_boundaryTowerB_law_eq`, `jBlockTowerV2B_law_eq`; **`JNativeL1DataB`** (as `JNativeL1Data`, but
  `cosetHb : GF` and `buildJ`/`buildB` return base matrices `JJointBaseData`/`JBlkBaseData`), its view (same type
  `JNativeL1View`; first-rung coins through `padsCoinsVia basePad`), **`jNativeL1B_law_eq`**,
  `jNativeTwoLevelB_law_eq`, `jNativeTwoLevelSaltB_hHV`.
- Fixture `toy_tower_fill_law_eq` (two base rows, same claim, equal `(fill, deployed view)` laws); failure control
  `toy_UDom_not_base` (a `U`-shifted domain is not base).
- `B1Witness`: `D1` at `JNativeL1DataB`, `σ` removed (`π = jSaltCoinsEquiv`); same conclusion
  `jDeployedS_zkL_and_sem_d63_b1`.
- Gate sb1-g9 PASSED (AXIOMS OK 1307 / 48232; log SHA-256
  `098869ca12fa4bfb49ff5f45f030bf8c16d01f1722dea97d141bdd26119c8169`); files unchanged across the gate
  (`B1L1Base.lean` `d73cf3773bbeeb5d61eb20ac08b7a318df7a4123055e11d4cb77f353bd7b7192`, `B1Witness.lean`
  `544b0109d8466dd1f8fd077a1b38fa62139a3c28e1619703bc1cdcbaf7944d1e`).
- Obligation left for `D1` at J (item 4): construct `JNativeL1DataB` from S's source rows (`buildJ` = the packed joint
  source as a base matrix; `hclaimJ` from the joint claim), with `cosetHb = 7`.

### 5.3 The generic tagged layer (`B1TOC.lean`, gate sb1-g10, commits `7612e506e` + `54571e1d0`)

`toOC` (forget tags: `toOC_run`, `toOC_queries`, `rlog_sublist`, `rlog_length_le`); `bindC` (continuation gets the
fresh count: `run_bindC`, `rlog_bindC`, `alog_bindC`, `rlog_bindC_pos`, `bounded_bindC`, `honest_bindC`,
`mrun_bindC`, `WFC`/`wf_bindC`); total binds `tobind`/`tebind` (`tobind_run`, `toOC_tobind_run` = `QLBase.obind`'s
run, `tobind_bounded` same budget `a + b`, `rlog_tobind`: fresh points independent of the refusal). Fixture: commit +
re-query by position, two points at an accepting and a refusing oracle; failure fixture: the stopping bind has 1 vs 2
points. Gate sb1-g10 PASSED (AXIOMS OK 1308 / 48310; log SHA-256
`aab5bfc9198eabbca0833fe6e6accefe529a528b77a3b92fcb1d50ecf231762e`; file SHA-256
`3d5dfa49c21bfc43c451be43fc478a39f85ec3a9a151f5932216e1691d8d04fc`).

### 5.4 Fresh commits and re-queries (`B1TOCFresh.lean`, gate sb1-g11, commits `8806771b7` + `f6c256942`)

Key simplification found: privacy A's `pOC` commits each tree ONCE and reads openings from the stored levels
(`QLTree.readPath_treeLevels`), so the prover's own commit parts ask each query once: their tagged twin is just
`ofOC` (every query fresh: `toOC_ofOC`, `rlog_ofOC`, `honest_ofOC`, `wf_ofOC`, `ofOC_bind`). Only the prover's re-run
of its own verifier (QL parts 6, 9, 10, 12: `replayOC`, `verifyBaseOC`, the joint and block verifiers) needs `again`
tags: `reask p q` (`honest_reask`: honest iff the `p`-th fresh query is `q`). Positions: `ocMap_queries`, `qbOf`,
`ocMap_hq_getElem`, `ocMap_hq_length` (in a map of fitting hash queries, element `i` is at position `i`). Fixture: a
two-point commit and a re-query by position (honest, model run = real run); failure fixture: the re-query named at the
wrong position is not honest. Gate sb1-g11 PASSED (AXIOMS OK 1309 / 48352; log SHA-256
`ba6f6206cdb71f3d9a59c9394b735756d147d7be2558cbde0289a39141fa89b8`), file unchanged across the gate.

### 5.4a Tree-commit positions (`B1TOCTree.lean`, gate sb1-g12, commits `894b1e0ee` + `2a79d38b2`)

`lvlOff` (parents on the stored levels below `ℓ`), `levelUpOC_queries`, `levelUpOC_length`, **`treeLevelsOC_length`**
(the commit asks every parent once: `lvlOff lv n` queries), **`treeLevelsOC_getElem`** (the query at
`lvlOff lv ℓ + i` is the node query of children `2i`, `2i + 1` of stored level `ℓ`), `treeLevelsOC_run_head`. Fixture:
a two-level tree over four leaves (3 queries; position 1 = parent of leaves 2, 3); failure fixture: that position is
not the first parent when the leaves differ. File SHA-256 `36c55ffdc42d69f7bd9baec683801b574decdba9ebcec5dc77d70a9c2d29fba3`. Gate sb1-g12 PASSED
(AXIOMS OK 1310 / 48379; log SHA-256 `799436e9a9979e2aabb035fc0f2f8dfb6ef5387e87599be1702b5d39d5ea5f5b`), file unchanged
across the gate.

### 5.5 Revised plan and estimate

1. (B') integration: DONE (sections 5.2).
2. Tagged pOC twin, remaining:
   a. tree-commit positions: DONE (5.4a); still to add: the leaf `j` of a leaf rule's column loop (v2: one query per
      leaf, `ocMap_hq_getElem`; v1: two) and the offset of the tree after the leaves in privacy A's commit parts
      (`QLCommit`); about 100-200 lines;
   b. tagged verifier pieces: `authOC` (leaf + path fold as `reask`s at those positions; honesty from
      `readPath_treeLevels` = the commit's stored node inputs), then `laterColsOC`, `replayOC`, `verifyBaseOC`,
      `laterChainOC`, the joint and block verifiers (parts 6, 9, 10, 12) and their transcript replays; about
      700-1,200 lines;
   c. assembly: the commit parts by `ofOC`, the verifier parts tagged, composed with `bindC`/`tobind`/`tebind`
      following privacy A's driver (when it lands); `hrun`/`hbd` from `toOC_tobind_run`, `tobind_bounded`; about
      300-500 lines.
3. `FM`/`expSpec` at J (selectors per site kind as in section 2): about 600-1,000 lines.
4. `D2`/`build`/`hdecomp_some` at S, and `JNativeL1DataB` at J: about 800-1,500 lines.

## 6. Session 4: commit positions and the verifier re-runs' re-queries (items 2a, 2b in part)

Merged `claude/seal-priv` (`cb9ae9c40`: privacy A's QL parts 14-15, `QLSlot`, `QLMaskV`); no conflict.

### 6.1 Item 2a, DONE (`B1TOCCommit.lean`, gate sb1-g13)

- `ocMap_getElem_const` / `ocMap_length_const`: in a map whose parts each ask exactly `c` queries, query `j < c` of
  part `i` is at `c*i + j`.
- **`treeOC_leaf_getElem`** (query `j` of leaf `i` of `QLCommit.treeOC` at `c*i + j`, `c` the leaf rule's count),
  **`treeOC_node_getElem`** (node of children `2i`, `2i+1` of stored level `l` at `c*domain + lvlOff lv l + i`),
  `treeOC_length`; per rule: `colLeafV2_queries` (v2: one salted query), `colLeafV1_queries` (v1: digest, then leaf),
  **`treeOCv2_leaf_getElem`** (v2: leaf `i` is query `i`).
- `commitRowsWithOC_of_some`: a commitment returning `od` has the tree's log over `od.rows`/`od.salts`, and
  `od.tree` is the tree's stored levels.

### 6.2 Item 2b, generic layer and the column/transcript re-runs (gates sb1-g13, sb1-g14)

- `B1TOCReask.lean`: **`reaskL ps A`** (the `i`-th query of `A` re-asks point `ps[i]`; past the list fresh: the
  fresh/re-query split is by query index, structural), `toOC_reaskL` (so run, log and budget are `A`'s),
  `rlog_reaskL` (fresh points = `A`'s log past `|ps|`), `wf_reaskL`, **`ReaskOk`** / **`honest_reaskL`**,
  `reaskOk_bind`, `mrun_reaskL_eq`.
- `B1TOCAuth.lean`: `treeLevelsOC_level_succ` (level `t+1` = one level up from `t`), `authPs`,
  **`foldPath_reaskOk`**, **`authOC_reaskOk`** (the re-run's authentication of an honest opening re-asks the
  commitment's leaf and nodes), **`opening_spec`** (what `ProverCommit.opening` reads).
- `B1TOCCols.lean`: `authPsG` (positions only when the authentication's guards pass, so the list length always equals
  the log length: `authOC_queries_length`), `OpenOk`, `opening_colOk`, **`laterColsOC_reaskOk`**,
  **`baseColsOC_reaskOk`**.
- `B1TOCBase.lean`: `ListOk`, `reaskOk_of_prefix` (a refusing guard only shortens the log),
  `verifyBaseOC_queries_prefix` (the BASE check's log is a prefix of `vbQ` on every oracle), **`verifyBaseOC_reaskOk`**
  (transcript part `vbPQ` re-asked at the prover's block `o, o+1, …`; columns at their trees).
- `B1TOCReplay.lean`: `replayOC_queries_prefix`, `laterColsOC_length_of_some`, **`replayOC_reaskOk`** (transcript
  part `rpPQ` at the prover's block; columns at the committed tree; the tail `laterT3` + BAT draws past the list is
  FRESH: the prover never asked it).

### 6.3 Findings for the remaining work (no finding against the target; no premise carries a conclusion)

1. Correction to 5.4: the COMMITS need no tags, but the prover also re-asks inside its fold: `QLFold.replayFoldOC`
   (the prover's re-read of its own rounds) asks the rounds' transcript again. Its twin is a `reaskL` block too.
2. The re-run premises `hseg` (the prover's block `o, …` holds the re-run's transcript part) are discharged at assembly
   (2c): the prover asks the same computations on the same values (verifyBase: literally the same `jOpsOC`,
   `jcDrawFieldOC`, `jcChIdxOC` calls). The fold: the prover's own re-read `replayFoldOC` IS `jcFoldRoundsOC`, the
   function the verifier's re-run asks, so both re-ask the fresh rounds of `makeRoundsOC`; one query-list equality
   `queries (jcFoldRoundsOC words …) = queries (makeRoundsOC …)` by induction on the rounds (`advance` against
   `jcAdvanceOC`; never `rfl` across the two folds) serves both.
3. The block `o, o+1, …` has length `|vbPQ|` / `|rpPQ|`, which the twin reads as a difference of `bindC` fresh counts
   (the counts the continuation receives), so the lists are structural data at every draw.

### 6.4 Gates and commits

- sb1-c20..c26: checks of the six files; sb1-b2..b6: module builds.
- sb1-g13: `zk lean` PASSED (AXIOMS OK 1316 modules / 48596 declarations; log SHA-256
  `e3d183f15be70c40c5fde15115301dd9367c153e433c998613cfbad3c1b5a2a2`); files unchanged across the gate; commits
  `2b2b4ac7d` (B1TOCCommit, B1TOCReask, B1TOCAuth, B1TOCCols) + `49f18cfd9` (root imports).
- sb1-g14: `zk lean` PASSED (AXIOMS OK 1318 modules / 48630 declarations; log SHA-256
  `2684ef28cd2feecc9d84ccb872b8f65d70c560d16bc2dcaececd83bcceb0e758`); files unchanged across the gate; commits
  `f94227524` (B1TOCBase, B1TOCReplay; B1TOCCols renames `ColOk` -> `OpenOk`, `ncShp` -> `ncColShp`, both names
  already used elsewhere in the tree, in other namespaces) + `620bbbde4` (root imports).

### 6.5 Revised plan and estimate

1. Item 2a: DONE (6.1).
2. Item 2b, remaining (verifier-side twins, same pattern as `verifyBaseOC_reaskOk` / `replayOC_reaskOk`: a
   `*_queries_prefix` lemma, the transcript part at the prover's block, the columns by `B1TOCCols`):
   a. `laterChainOC` (two `replayOC` + `verifyBaseOC`): each replay's tail is fresh IN THE MIDDLE of the chain, so the
      chain's twin is a `bindC` composition of the per-rung `reaskL` twins (not one `reaskL`), honest by
      `honest_bindC` with the log extended by each tail; needs `toOC` of a `bindC` whose continuation's `toOC` ignores
      the count: about 100-200 lines;
   b. the fold equality of 6.3 (2) and the prover's `replayFoldOC` twin: about 150-250 lines;
   c. `jointVerifyXOC` (QL part 10), `towerVerifyOC` (part 12, the block verifier), `maskVerifyOC` (part 15): about
      400-700 lines (each a prefix lemma plus its column reads).
3. Item 2c, assembly following privacy A's driver (`ofOC` commits, `reaskL` re-runs, `bindC` counts for the blocks,
   the `hseg` / `hlog` premises discharged from the prover's own run): about 300-500 lines, after privacy A's driver.
4. Steps 3 and 4: unchanged (5.5 items 3, 4).

## 7. Session 5: the later chain, the fold re-reads, the mask verifier (item 2b, most of it)

No new gated commit on `claude/seal-priv` since `cb9ae9c40` (already merged); main line unchanged (`dd9d0a85f`
merged). Item 2c (assembly) still waits for privacy A's driver.

### 7.1 The later chain (`B1TOCChain.lean`, gate sb1-g15)

- Correction to 6.5 (2a): the chain re-run inside the tower verifiers (`QLFirstW.towerVerifyOC`,
  `QLJoint.jointVerifyXOC`) comes AFTER the prover's suffix (`QLTowerB`: `proveSuffixOC`, then the verifier), whose
  rungs already re-ran `replayOC` / `verifyBaseOC` with the same arguments. So the chain re-asks those in-rung re-runs,
  their earlier FRESH tails (`laterT3`, BAT draws) included: the chain adds no fresh point.
- Generic: `TOC.obindT` (stopping bind of tagged programs; `toOC_obindT` = `QLBase.obind`, `run_obindT`,
  `rlog_obindT`, **`honest_obindT`**, `wf_obindT`), `bindC_count_irrel`, `toOC_bindC_const`, `wfc_mono`, `wfc_reaskL`;
  **`reaskOk_mono`**, **`reaskOk_again`** (a computation run earlier as `reaskL ps A`, its fresh tail logged at
  `c, c+1, …`, is re-asked honestly by `ps ++ (range n).map (c + ·)`), `rlog_reaskL_nil_of_bounded`.
- **`laterChainT`** (three `reaskL` twins joined by `obindT`), `toOC_laterChainT` (= `laterChainOC`: run, log and
  budget unchanged), **`honest_laterChainT`**, **`rlog_laterChainT_nil`** (lists as long as the budgets: no fresh
  point on any oracle, so the chain's tags are structural).
- Fixture: a two-query computation re-asked a second time, its earlier tail at position 1 (honest, no fresh point);
  failure: the tail named at position 0.

### 7.2 The fold re-reads (`B1TOCFold.lean`, gate sb1-g15)

- **`foldRounds_eq_makeRounds`**: if `makeRoundsOC … n s` returns `(words, s')`, then `jcFoldRoundsOC words` from
  `s` asks EXACTLY `makeRoundsOC`'s log and returns `s'`'s point, sum, transcript, coefficients. Induction on `n`
  (`foldEq_zero`, `foldEq_succ`; per step `makeRoundOC_some` against `jcFoldRoundsOC_cons`); no `rfl` across the two
  recursions. **`replayFoldOC_queries_eq`**, **`replayFoldOC_reaskOk`** (the prover's re-read re-asks the rounds'
  block). The same equality serves the verifier re-run's fold (`B1TOCReplay.rpFold`) at assembly.
- Lean note: a `dsimp only` reducing a `match` after `rw [h1]` over an `obind` log made the kernel fail with deep
  recursion at 19.8 GiB (twice, in the theorem and in its split-off step); the generic `obind_queries_some` lemma
  (`rw` only) fixed it. Recommend the same to writers.
- Fixture: zero rounds; failure: a non-canonical word (never written by `makeRounds`) makes the re-read refuse.

### 7.3 The mask verifier (`B1TOCMask.lean`, gate sb1-g16)

- Generic tree `gTreeOC` (`tableTreeOC_eq`: the mask table's tree is one), `gTree_leaf_getElem`,
  `gTree_node_getElem`, **`gFoldPath_reaskOk`** (twin of `foldPath_reaskOk` for any such tree).
- **`mColsOC_reaskOk`**: with every opened column honest (`MaskColOk`: index below `2^12`, the table's column and
  salt, the stored siblings), the column loop re-asks per column the leaf (`leafPs`) and path (`pathPs … 0 12`).
- `mvQ`, **`maskVerifyOC_queries_prefix`**, `mvPQ` (the transcript part: `θ`, `q'` absorb, row coefficients,
  proximity absorb, indices), **`maskVerifyOC_reaskOk`** (transcript at the opener's block `o, …`; columns at the tree).
  Assembly obligation: the opener (`QLMask.maskProveOC`) asked the same five computations (same `t`, and the
  re-run's opening `toMO (ofMO r.1)` equal to the opener's).
- Fixture: the tree over one leaf places the leaf's query at position 0; failure: nothing at position 1.
- Procedure note: the mask draft was briefly written under `formal/` while gate sb1-g15 ran (after its build and
  axiom step had passed); it was moved out at once and checked from outside the tree. The gated files' hashes were
  unchanged across that gate.

### 7.4 Gates and commits

- sb1-c27..c39: checks (`B1TOCChain`, `B1TOCFold`, `B1TOCMask`); sb1-b7: module build of `B1TOCChain`.
- sb1-g15: `zk lean` PASSED (AXIOMS OK 1320 modules / 48688 declarations; log SHA-256
  `edea1fec5cc9122a4ed9c7d71d12cba30f63f388bcd8bb04096911184250e1d8`); files unchanged across the gate
  (`B1TOCChain.lean` `13e355ff…bbfb7b`, `B1TOCFold.lean` `7536bed0…e7ec`); commits `ebca35fa2` + `425fb26a6`.
- sb1-g16: `zk lean` PASSED (AXIOMS OK 1321 modules / 48714 declarations; log SHA-256
  `c43c25679d89dd72b2b78dcd696cf03e964af5e4078bfcdf129688639aae0a8d`); file unchanged across the gate
  (`B1TOCMask.lean` `bc5549ef…cb11e`); commits `056ab7826` + `8e0a802a5`.

### 7.5 Revised plan and estimate

1. Item 2b, remaining: the joint verifier `jointVerifyXOC` (`bindJOC` transcript, `firstJointOC` fold + `srcColsOC`
   against the joint source tree, `laterChainT`, `absTermOC`; composed by `obindT`): about 300-450 lines; the block
   verifier `towerVerifyOC` (`firstDecodeOC`: the retained-frontier expansions re-ask the A/H tree nodes the frontier
   packing asked, `jcBindBlockOC`, `jcContextOC`, `firstBlockReplayOC`, `laterChainT`, `absTermOC`): about 450-700
   lines, the frontier decode being the largest part.
2. Item 2c (assembly): unchanged (6.5 item 3), after privacy A's driver; it discharges the `hseg` / `htail` / column
   premises from the prover's own run (same computations at the same arguments) and the opener/verifier argument
   equalities (`toMO (ofMO ·)`, the decoded wire = the prover's tail, the first-block replay's batch = the prover's).
3. Steps 3 and 4: unchanged (5.5 items 3, 4).

## 8. Session 6: the joint and block verifier re-runs (item 2b, all but the frontier decode)

Merged `claude/seal-priv` at `72495c06a` (privacy A's QL parts 16-18: `QLBlock`, `QLBlockB`, `QLBlockC`); no conflict;
merge commit `ae9cd288b`. Main line unchanged (`dd9d0a85f`, already merged).

### 8.1 Correction to section 6 (`replayOC_reaskOk`): the transcript part is not one block

`B1TOCReplay.replayOC_reaskOk` names the later rung's transcript part (`laterT0`, `ε`, the rounds, the next-root
absorb, the positions) by ONE contiguous block `o, o + 1, …` of the fresh log. In the prover (`QLTowerP.proveLaterOC`)
the next rung's commitment (`afterSwitchOC`, fresh points) lies between the fold rounds and the next-root absorb, so
that premise cannot be met at the honest prover. Same shape for the first joint rung and the block first-rung replay.
Not a finding against the target: **`B1TOCJoint.replayOC_reaskOkL`** takes any list `pt` with `pt.length = |rpPQ|` and
`ListOk pt rpPQ log` (at assembly: three blocks, prefix `T0 ‖ ε`, the rounds, `absorb ‖ positions`, joined by
`listOk_append`; the old lemma is the one-block case, `listOk_block`). The BASE check (`verifyBaseOC_reaskOk`: mask
commit BEFORE `T1`) and the mask verifier (`maskVerifyOC_reaskOk`: the opener's five computations are adjacent) keep
their one-block form correctly.

### 8.2 The joint verifier (`B1TOCJoint.lean`, gate sb1-g17)

- `srcColsOC_reaskOk`, `srcColsOC_length_of_some` (the source column loop at the joint source tree).
- `fjFold`, `fjAb`, `fjPQ`, `fjTail`, `fjQ`, **`firstJointOC_queries_prefix`**, `fjQ_eq`, **`firstJointOC_reaskOk`**
  (any list fitting the transcript part, then the source columns; past the list the tail `T3` + BAT draws is fresh).
- **`jointVerifyXT`** (bind, first joint rung, `laterChainT`, all `reaskL`; the terminal absorb `ofOC`),
  `toOC_jointVerifyXT` (= `jointVerifyXOC`), `run_jointVerifyXT`, **`honest_jointVerifyXT`** (per-part `ReaskOk` on the
  path taken), `honest_jointVerifyXT_none`, **`rlog_jointVerifyXT_le`** (lists covering the budgets: at most 2 fresh
  points, the terminal absorb's).
- Fixture: positions `0, 2` fit `[7, 9]` split by a commitment in `[7, 8, 9]`; failure: the one block `0, 1` does not.

### 8.3 The block verifier (`B1TOCBlock.lean`, gate sb1-g17)

- `oldColsPs`, **`oldColsOC_reaskOk`** (A then H authentication per position), `oldColsOC_length_of_some`.
- `fbFold`, `fbAb`, `fbS`, `fbPQ`, `fbTail`, `fbQ`, **`firstBlockReplayOC_queries_prefix`**, `fbQ_eq`,
  **`firstBlockReplayOC_reaskOk`**.
- `pbindT` (plain tagged bind: `toOC_pbindT`, `rlog_pbindT`, `honest_pbindT`); **`towerVerifyT`** (decode, bind,
  anchor, first-rung replay, chain re-asked; terminal absorb fresh), `toOC_towerVerifyT` (= `towerVerifyOC`),
  `run_towerVerifyT`, **`honest_towerVerifyT`**, **`rlog_towerVerifyT_le`** (at most 2 fresh points).
- Fixture: an old column pair's A-then-H positions fit; failure: the swapped order does not.

### 8.4 What remains of 2b: the frontier decode's list (`hD` of `honest_towerVerifyT`)

`hD : ReaskOk G psD (jcDecTowerOC C.later (firstDecodeOC …) bytes) log` is a part premise like every other part's,
discharged by a lemma still to write (no premise carries a conclusion). Plan:
- the decode asks `expandOCR` on A's then H's compact wire; at the honest wire its queries are the encoder's pack
  queries (`packOCR` = pure candidate, then `expandOCR` on the same compact), so the decode re-asks exactly what the
  encoder's twin asked;
- the expansion's queries against the block stage's A/H commitments: `readInitOC` asks, per sorted unique position `i`,
  the leaf of the opened column (commit position `c·i + j`, `treeOC_leaf_getElem`); `readLevelsOC` asks, at level `l`,
  per parent `j` of the level's selection, the node of children `2j, 2j + 1` (commit position
  `c·domain + lvlOff lv l + j`, `treeOC_node_getElem`). Honesty needs the invariant "every `Nodes` entry `(l, i)` is the
  stored `lv[l][i]`": leaves by the honest payload (`plainRecord` words and salt = the opening's), siblings read from the
  wire = the native path (`packCandidate` writes them from the opened paths = stored levels, `OpenOk`), parents by
  `treeLevelsOC_level_succ`. `Std.TreeMap` get/insert reasoning at `compareNode`; byte-level reads of `plainRecord`
  (`rdRecord`, `nativeTake`, `nativeDig`). Estimate 500-900 lines (two sessions).

### 8.5 Assembly inputs that wait on 2c (privacy A's driver; not yet posted)

For the joint verifier re-run inside `produceJointTowerOC` (and the same for the block):
1. the wire round trip: `decodeJoint C.geo (encodeJointTower ⟨w2, fs.1, columns⟩ sfx.1) = some (⟨…⟩, sfx.1)` (block:
   `decodeTower … (blockBytes b sfx.1)` returns the encoder's first rung and `sfx.1`);
2. `psB`: the prover's own `bindJOC` / `jcBindBlockOC` (+ `jcContextOC`) fresh block (`listOk_range`);
3. `psF`: the prover's own first-rung twin list ++ its fresh tail positions (`reaskOk_again`); for the prover's twin
   `pt` = three blocks (start prefix, `makeRoundsOC` log via `foldRounds_eq_makeRounds`, absorb ‖ positions); the block
   start's `jcDrawFieldOC t z` and the replay's `jcChFp2OC t` are each the one squeeze `jcSqOC t` then a pure return
   (checked this session: equal logs on every oracle);
4. the source / A / H trees' log offsets (`hlog`) from the stage that committed them (joint stage; `QLBlock`'s
   `blockStageOC`, A/H/M once) and `OpenOk` of the stored openings (`opening_colOk`);
5. the chain lists from the suffix's rungs (`reaskOk_again`, as section 7.1).

### 8.6 Gates and commits

- sb1-c40..c43: checks of `B1TOCJoint` (c40: type of the claim terms fixed; c41 clean; c42 axiom prints of
  `honest_jointVerifyXT`, `rlog_jointVerifyXT_le`, `firstJointOC_reaskOk`, `replayOC_reaskOkL`: `propext`,
  `Classical.choice`, `Quot.sound`; `nonVacuity`: `propext`, `Quot.sound`) and of `B1TOCBlock` (c43 clean). Both
  drafted and checked outside `formal/`, copied in only with no gate running.
- sb1-g17: `zk lean` PASSED (AXIOMS OK 1326 modules / 48850 declarations; log SHA-256
  `fe6307c2d3e590514d007c03e843ea9e9089cc961695174dc265f548996c78d0`); files unchanged across the gate
  (`B1TOCJoint.lean` `5326624d…251a6c`, `B1TOCBlock.lean` `2d5fd9f7…3eb70`); commits `fb316cd37` + `c51ccd724`.
- Merged `claude/seal-priv` at `325f61acd` (privacy A's QL parts 19-21: `QLStSlots`, `QLEpV`, `QLOpenAH`; root import of
  `QLBlockC`): clean, merge commit `83f40bb29`.
- sb1-g18 on the merged tree: `zk lean` PASSED (AXIOMS OK 1329 modules / 48945 declarations; log SHA-256
  `102952115e9366f3982119884ab7002bef7c2c4622c60f5d9713fe473f644097`).

### 8.7 Revised plan and estimate

1. Item 2b, remaining: the frontier decode's list (8.4): `Std.TreeMap` lemmas at `compareNode` (`TransCmp`,
   `LawfulEqCmp`, `get?_insert`), the honest compact wire's reads (`packCandidate` on `plainRecord`s), the
   `Nodes = stored levels` invariant through `readInitOC` / `readLevelsOC`, then `expandOCR_reaskOk` and the decode's
   `hD`; about 500-900 lines.
2. Item 2c (assembly): blocked on privacy A's driver (its emitters/driver interface is not yet posted). Inputs that wait
   on it: 8.5 items 1-5, plus section 7.5 item 2 (`hseg`/`htail`/column premises, `toMO (ofMO ·)`).
3. Step 3 (`FM`/`expSpec` at J): every selector is read off the tagged total program (section 2 item 2), so `FM`
   itself waits on 2c; driver-independent parts: per-site lenses and their `LineInv`/`Exposes` facts for the salted
   leaf, the node pair and the transcript absorb (section 2 item 3), about 300-500 of the 600-1,000 lines.
4. Step 4 (`D2`/`build`/`hdecomp_some` at S, `JNativeL1DataB` at J with `cosetHb = 7`): unchanged, about 800-1,500
   lines; `JNativeL1DataB`'s chain fields (`hcosJ`, `hhonJ`, `hclaimJ`, the block twins) do not need the driver.

## 9. Session 7: the frontier decode (item 2b, the last part)

Merged nothing: no new gated commit on `claude/seal-priv` since `325f61acd`; main line unchanged (`dd9d0a85f`).
Coordinator note (posted to this lane): privacy A decides whether the token-input tree (`QLStart.planeRootOC`) is
committed once (option (a), nothing changes here) or twice through `QLOpen.pcsFromOC` (option (b): the second commit
then needs a `reaskL` twin). Check the log for privacy A's choice before 2c.

### 9.1 The expansion re-asks the commitment (`B1Front.lean`)

- `payB` (honest payload: words, salt), **`payloadLeafOC_payB`** (its leaf IS the commitment's leaf computation
  `leafF`; byte reads by `rdMany_enc`/`rdFp_enc`/`nativeDig_enc`).
- `lvSize` (stored level `l` holds `2^(codeLog - l)` values), `b1LvLeaf`, `b1LvParent` (stored leaves and parents).
- **`NOk lv t`**: every node the expansion's `Std.TreeMap` (at `compareNode`) holds is the stored value; kept by
  `insert` (`node_get?_insert` through `open private`, instances from `PackTotal`), `nOk_insert`.
- **`readInitOC_reaskOk`** (per distinct position its `c` leaf queries at `c·i + j`; always completes on honest
  payloads), **`readParentsOC_reaskOk`** (when both children are in the map they are stored, so the parent query is the
  commitment's node `c·domain + lvlOff lv l + j` and the inserted parent is stored), `sibFold_ok` (the sibling reads),
  `readLevelOC_reaskOk`, **`readLevelsOC_reaskOk`**, `readLevelsOC_len`, `missing_stored`.
- `hcW D positions enc salts lv` (the honest compact wire: positions, payloads of the distinct positions, per level the
  stored values of the missing siblings), `expPs`, **`expandOCR_reaskOk`** (on EVERY run, a refusing one too) and
  **`expandOCR_len`** (log ≤ list; equal when it completes).
- Fixture `nOk_fixture` (the stored leaf at its place); failure `nOk_fail` (the same value at a place the level does not
  hold).

### 9.2 The decode part (`B1FrontDec.lean`)

- `jcDecTowerOC_reaskOk` (framing and tail pure), `firstDecodeOC_reaskOk` (A list then H list),
  **`decode_reaskOk`**: `hD` of `honest_towerVerifyT` with `psD = expPs (A tree, offset offA) ++ expPs (H tree,
  offset offH)`. Its premises are the tree facts already used by `oldColsOC_reaskOk` plus wire facts:
  the tower framing of `bytes` (`rdTake`/`rdU32`/`rdTake`), `decodeHeader Gf first = some (…, header, ps, pA, pH)`, and
  `header ++ pA = hcW (geometry Gf.a) positions encA saltsA lvA` (same for H). No premise carries a conclusion.

### 9.3 What remains for `hD` at assembly (2c input 6, new)

The wire facts of 9.2 at the prover's own bytes: (i) **`packCandidate (geometry s) (cols.flatMap plainRecord) = .ok
(hcW …)`** for honest openings (`OpenOk`). `JHonest.PackTotal.packCandidate_total` proves exactly this shape
(`expectedCompact`) but over `ConsistentTree`, whose `leaf_eq` is the v1 leaf; its proof uses only `col_j`,
`col_canon`, `col_rows`, `col_path`. Plan: a leaf-free copy of that proof over the stored levels (about 250-350 lines,
reusing PackTotal's private helpers via `open private`); then `expectedFrontiers` = `frB` (both are the stored values
of `missingSiblings (selectedAt positions l)`). (ii) the first-rung encode/decode framing round trip (tower magic,
length, `decodeHeader` of `magic ++ w2 ++ fold ++ a ++ h.drop extent` returns `header ++ pA = a`, `header ++ pH = h`;
needs `a.take extent = h.take extent`, the encoder's own guard). The encoder twin (2c) uses the same
`expandOCR_reaskOk` for its two `packOCR`s (`packOCR` = pure candidate, then `expandOCR` on it).

### 9.4 Gates and commits

- sb1-c44..c47: checks of `B1Front` (drafted and checked outside `formal/`); sb1-b8: module build of `B1Front`;
  sb1-c48: check of `B1FrontDec` with axiom prints (`decode_reaskOk`, `expandOCR_reaskOk`, `expandOCR_len`, both
  `nonVacuity`: `propext`, `Classical.choice`, `Quot.sound`).
- Name scan: `lv_zero`, `lv_succ`, `hq_queries` already existed elsewhere (other namespaces); renamed `b1LvLeaf`,
  `b1LvParent`, `b1HqQueries` before the gate. Every other new name is unique in the tree.
- sb1-g19: `zk lean` PASSED (AXIOMS OK 1331 modules / 48996 declarations; log SHA-256
  `d58d4025ce8e35778abaca509697c94e25e09d2ffa73889d73f917d990b11777`); files unchanged across the gate (`B1Front.lean`
  `10a5f3f9…cfe61`, `B1FrontDec.lean` `8c332d14…eee`); commits `d581e426b` + `f4081e8f5`.

### 9.5 Revised plan and estimate

1. Item 2b: DONE except the wire facts of 9.3, which are assembly inputs (2c input 6). The leaf-free
   `packCandidate` lemma (9.3 (i)) does not need the driver: next session, about 250-350 lines.
2. Item 2c (assembly): blocked on privacy A's driver; inputs 8.5 items 1-5, 7.5 item 2, 9.3; check the log for privacy
   A's token-tree choice (9, header).
3. Step 3 (`FM`/`expSpec` at J, per-site lenses): unchanged (8.7 item 3), not started this session.
4. Step 4 (`JNativeL1DataB` at J, `cosetHb = 7`, chain fields): unchanged (8.7 item 4), not started this session.
- Merged main line `3a06909a6` (merge `fd8da28d7`) and `claude/seal-priv` `86d51e3b8` (privacy A's QL parts 22-24:
  `QLOpenB`, `QLInC`, `QLTokTree`; merge `be67a76e7`); root-import conflicts resolved keeping both sides.
- sb1-g20 on the merged tree: `zk lean` PASSED (AXIOMS OK 1335 modules / 49248 declarations; log SHA-256
  `4354dbc12981033a23fa7125a9c011d0932a4e5c2aaa80145a49e570d1dd7433`).

## 10. Session 8: the wire facts of `hD`; the decode of the prover's own rung (2c inputs)

Merged `claude/seal-priv` at `0584d7683` (QLOutC, merge at the session start) and `f5b0f4a23` (privacy A's QL parts
26-29: `QLEmit`, `QLDrive`, `QLEmitOut`, `QLEmitJOut`; merge `26193c62f`, root-import conflict resolved keeping both
sides). Token tree: confirmed against `QLInC` / `QLTokTree` (IN-C opens the stored `lvTok`; no second commit, no reask
twin). Main line unchanged (`3a06909a6`).

### 10.1 The leaf-free pack candidate (`B1Pack.lean`, gate sb1-g21)

- Generic over a payload map `pay` and a node map `tv` (copies of `PackTotal`'s table lemmas with the tree replaced by
  the two maps; no leaf or parent equation): `b1PayTbl`, `b1PathZip`, `b1SibTbl`, `b1FrontFold`, `b1RdRecord`,
  `b1PlainRecord_len`, **`b1PackCand`**.
- At the stored levels (`b1Tv lv l k`, `b1Path_of_openOk`, `b1Front_bytes`): **`packCandidate_hcW`**: the candidate of
  honest openings (`OpenOk`, path length `codeLog`) is `hcW (geometry s) positions enc salts lv`, for ANY `lv`.
- The encoder's success: `packCandidate_of_packR`, `limit_of_packCandidate`, **`firstEncodeR_some`**.
- Fixture `nv_pack` (one record, depth 0, via `b1PackCand`); failure `nv_pack_fail` (position outside the domain).

### 10.2 The block wire facts (`B1PackWire.lean`, gate sb1-g21)

- `hcT`, `hcW_split`, `frB_length`, **`payloadExtent_hcT`** (`payloadExtent` = the tail's length, through
  `TowerBlockExtent.peMiss_selectedAt`), **`decodeHeader_hcW`**, `blockBytes_frame`.
- **`decode_reaskOk_enc`**: `hD` of `honest_towerVerifyT` on `blockBytes b tail`, from the encoder's success
  (`firstEncodeOC … run = some b`), the producer's guard `b.length < 2^32` and honest openings of every `p.cols`
  column at the A and H trees. No wire premise is left (the 9.3 items (i) and (ii) are discharged).
- Fixture `nv_decode` (one position: `decodeHeader_hcW`'s premises met); failure `nv_decode_fail` (wrong magic).

### 10.3 The decode returns the prover's rung (`B1Enc.lean`, gate sb1-g22)

- `expand_of_packR`, `firstEncodeR_packR`, `wColOk_of_wellSized`, `decodeTail_plain`, **`firstDecodeOC_enc`**: on
  honest openings, `(firstDecodeOC lo tags Gf aRoot hRoot b).run G = some p` for the encoder's bytes `b` of `p` (the
  re-run's `d.1` is the prover's rung; 7.5 item 2 "the decoded wire = the prover's first rung").
- Fixture `nv_ws`; failure `nv_ws_fail` (a path one level too long fails the size guard).

### 10.4 Gates and commits

- sb1-c49..c58: checks (drafts outside `formal/`); sb1-b9: module build of `B1Pack`. Axiom prints of
  `packCandidate_hcW`, `firstEncodeR_some`, `decode_reaskOk_enc`, `firstDecodeOC_enc`, the three `nonVacuity`:
  `propext`, `Classical.choice`, `Quot.sound` (`B1Enc.nonVacuity`: `propext`, `Quot.sound`).
- Name scan: `fxCol`, `fxGeo` existed (private, other namespaces); renamed `b1PkCol`, `b1PkGeo`, `b1PkFold`.
- sb1-g21: `zk lean` PASSED (AXIOMS OK 1344 modules / 49416 declarations; log SHA-256
  `7023dd7b57b1327250cb25d2f7c0680a60b754c32e24992b29f217f5cc87a726`); files unchanged across the gate
  (`B1Pack.lean` `aa8fb49c…3ad5b0`, `B1PackWire.lean` `e11e2fe4…f3a4d`); commits `3d28ed27c` + `67b501bbe`.
- sb1-g22: `zk lean` PASSED (AXIOMS OK, 49428 declarations; log SHA-256
  `b8204b6bc8ce93b9fa247e4d067841eb1b217e0e69514db4daf1dd40e2b0c9a1`); file unchanged across the gate (`B1Enc.lean`
  `a6d52989…a40f78b`).

### 10.5 Plan for 2c (the producer twins), in order

The driver (`QLDrive`) is gated, but privacy A's top level (`pOC`, `start`, `attachOC`, the J instance) is not yet;
2c proceeds bottom-up, one producer twin at a time, each `toOC`-equal to its OC and honest on the honest run.
1. **`proveLaterT`** (twin of `QLTowerP.proveLaterOC`, fresh count `c` at its start; next session). The prover's log
   on success: `laterStartOC` = `jcLaterT0OC T root b ⟨root, ⟨sum, []⟩, []⟩` then `jcDrawFieldOC`; then
   `makeRoundsOC` (from `foldInit s coeff data pads r0.2.1 r0.2.2`); then `replayFoldOC` (a REASK:
   `replayFoldOC_reaskOk` at the rounds' block); then `afterSwitchOC` (fresh commit); `jcAbOC` next-root absorb;
   `jcChIdxOC`; then `replayOC` (REASK: `replayOC_reaskOkL` with `pt` = [T0 ‖ ε block] ++ [rounds block] ++
   [absorb ‖ idx block], columns at the data tree's offset). Matching facts, all checked this session by reading:
   `jcLaterT0Ops` reads `p` only through `p.fold.maskSum` (= `sum`); `foldInit`'s point `[]`, sum `r0.2.1`
   (= `sum + ε·target`), transcript `r0.2.2`, coefficients `padded T.src b.weights` are exactly `rpFold`'s
   arguments, so `foldRounds_eq_makeRounds` gives the rounds block. Estimate 400-600 lines.
2. `proveSuffixT` (two `proveLaterT`, the base line twin with `verifyBaseOC_reaskOk`): 200-300.
3. `produceBlockTowerT`: fresh prefix, `proveSuffixT`, `firstEncodeOC` (pure in the twin), then `towerVerifyT` with
   `psD` from `decode_reaskOk_enc`, `psB`/`psX` the prover's own `jcBindBlockOC`/`jcContextOC` blocks
   (`reaskOk_again` with an empty prefix), `psF` the prover's `firstBlockReplayOC` (same arguments once
   `firstDecodeOC_enc` gives `d.1 = p`), the chain lists from the suffix (`reaskOk_again`, 7.1): 400-600.
   Also needed: the tail decode of `encodeSuffix sfx.1` (`TowerBlockTower.decodeTower_encode`'s `TailOk`).
4. The joint producer the same way (8.5), then the stage twins once privacy A posts `pOC`.
Steps 3 and 4 of the lane plan (per-site lenses; `JNativeL1DataB` at J) unchanged; fallback if 2c blocks.

## 11. Session 9: the producer twins' generic layer and the later rung's twin (item 2c, step 1)

Merged `claude/seal-priv` at `f897ae707` (privacy A's QL part 30, `QLAttach`, gated spriv-g38; no root import yet);
clean merge. Main line unchanged (`3a06909a6`, already merged).

### 11.1 Design: stage twins return position information (`B1TOCProd.lean`, gate sb1-g23)

A later stage re-asks points an earlier stage committed (rung 3's replay re-asks the W3 tree that rung 2 committed; the
tower verifier's chain re-asks the rungs' replays). The re-asking twin names them by position, and only the committing
stage knows them (they are counts inside it). So a stage twin returns, next to its result, its position information;
the producer composes stage twins with **`obindC`** (the count-threading stopping bind: `run_obindC`, `rlog_obindC`,
`honest_obindC`). Forgetting the tags also forgets the information: **`fgt f t`** (forget, then map the result);
a stage twin FORGETS TO the stage `S` when `fgt (Option.map Prod.fst) t = S`. Composition lemmas:
`toOC_bindC_eq`, `toOC_obindC_eq`, `fgt_bindC_eq`, `fgt_obindC_eq`, `fgt_bindC_ofOC`, and **`toOC_obindC_fst`** /
**`fgt_obindC_fst`** (a bind after a stage twin that forgets to `S`, whose continuations read only the result,
forgets to `QLBase.obind S K`). This is the route for the assembly theorem: the top twin forgets to `pOC` exactly
(`toOC`), each stage by `fgt`, with no premise. Fixture: a commit stage returning its leaf's position, then a re-ask at
that position (honest at every oracle, one fresh point); failure: a re-ask one past it is not honest.

### 11.2 The later rung's twin (`B1Later.lean`, gate sb1-g23)

- **`maskedFoldT`** (the fold: prefix and rounds fresh, the prover's re-read re-asks the rounds' block read off the
  counts): `toOC_maskedFoldT` (= `proveMaskedFoldOC`), **`honest_maskedFoldT`** (every oracle, no premise),
  **`maskedFoldT_some`** (on success: prefix and rounds returned, result, fresh log = prefix log ++ rounds log).
- `jcLaterT0OC_maskSum`, `laterStartOC_queries`, `laterStartOC_some` (the prefix: `laterT0` then `ε`).
- `afterSwitchOC_some` (the next commitment: its log is its tree's log; stored levels = the tree's run),
  `openAt_openOk` (the prover's stored openings are `OpenOk`).
- **`proveLaterT`** returns `LInfo = (offset of the next tree, the replay's list, start of the replay's fresh tail)`;
  `laterList` = fold block `c…m1-1` ++ absorb-and-positions block `m2…m4-1` ++ the data tree's column re-asks
  (`colsPs`). **`fgt_proveLaterT`**: it forgets to `QLTowerP.proveLaterOC`, no premise.
  **`honest_proveLaterT`**: honest at every oracle given only the data tree's facts (`hdt`: stored levels = the tree's
  run; `hcL`: leaf query count; `h64`; `hlog`: the tree's log at `offD`). Core: `laterReplay_reaskOk` (through
  `B1TOCJoint.replayOC_reaskOkL` with `pt` = the two blocks; the fold block equals the replay's `T0 ‖ ε ‖ rounds` by
  `jcLaterT0OC_maskSum` and `foldRounds_eq_makeRounds`; the absorb reads the fold's end transcript).
  **`proveLaterT_some`** (fresh log = fold ++ next tree ++ absorb ++ positions ++ the replay's fresh tail; the info's
  offset and tail start; the next tree's stored levels; the replay's result), **`proveLaterT_nextLog`** (the next
  tree's log sits at the info's offset: the next rung's `hlog`), **`rlog_proveLaterT_le`** (fresh points ≤
  `laterPB lo.bd T`, via the generic `rlog_length_le_fgt`).
- Fixture `nl_fits` (fold block `0`, commitment `1`, absorb block `2, 3` fit `[7, 9, 10]` in `[7, 8, 9, 10]`);
  failure `nl_block_fails` (one block `0, 1, 2`).
- No premise carries a conclusion; no finding against the target.

### 11.3 Gates and commits

- sb1-c59..c76: checks of `B1TOCProd` and `B1Later` (drafts outside `formal/`); sb1-b10: module build of `B1TOCProd`.
  Axiom prints: `honest_proveLaterT`, `fgt_proveLaterT`, `proveLaterT_nextLog`, `rlog_proveLaterT_le`,
  `B1TOCProd.nonVacuity`: `propext`, `Classical.choice`, `Quot.sound`; `B1Later.nonVacuity`, `fgt_obindC_fst`:
  `propext`, `Quot.sound`.
- Name scan: all 57 new names unique in the tree (only the per-module `nonVacuitySpec` / `nonVacuity` repeat).
- sb1-g23: `zk lean` PASSED (log SHA-256 `517c02f42c6000642fb4ef306a5aecc522546b2aa30dc6dd302947928f888f43`); files
  unchanged across the gate (`B1TOCProd.lean` `abde8799…2c48d6`, `B1Later.lean` `5c4ef02a…2254fb`); commit `7be17450b`.
- sb1-g24 (root import lines): `zk lean` PASSED (log SHA-256
  `7fd8b1f36886942fb01361313bd8d47a9114f218b2deac076c18b5c01b83ba30`); commit `0d5b45cb1`.

### 11.4 Revised plan and estimate (2c, in order)

1. **`proveBaseLineT`** (BASE line: mask commit fresh, transcript fresh, `verifyBaseOC` re-asked by
   `B1TOCBase.verifyBaseOC_reaskOk` at the transcript block and the data/mask trees; info: mask tree offset, the
   check's list) and **`proveSuffixT`** (rung 2 at `offD`, rung 3 at rung 2's `LInfo.1` with `proveLaterT_nextLog`
   and `proveLaterT_some`'s tree fact as its `hlog`/`hdt`, then BASE): 250-400 lines. Leaf count `cL` for the next
   rungs: a premise `∀ s enc salts, ∀ i < s.domain, |leafF …| = cL` (v2: one query per leaf when it fits; to be
   discharged at J from the fit bound).
2. The chain lists for the tower verifier: `ReaskOk` of each rung's `LInfo` list at the log after the rung (from
   `laterReplay_reaskOk` at `proveLaterT_some`'s parts) plus `B1TOCChain.reaskOk_again` with the tail at
   `LInfo.2.2`: 100-200 lines.
3. `produceBlockTowerT`, the joint producer, then the stage twins against privacy A's `start`, `attachOC`, and
   `pOC`/`hrun`/`hbd` when they land (unchanged from 10.5 items 3-4).
4. Fallbacks if 2c blocks: steps 4 and 3 (unchanged).

## 12. Session 10: the BASE line and suffix twins; the tower verifier's chain lists (item 2c, steps 1-2)

Merged `claude/seal-priv` at `871ed14c7` (privacy A's QL parts 31-35: `QLStageB`, `QLEmitB`, `QLJInst`, `QLDriveB`,
`QLTrace`, gated spriv-g39..g43); root-import conflict resolved keeping both sides with the duplicate
`JDeployedConstsJ` line removed (merge `d910c46e1`). Main line unchanged (`3a06909a6`, already merged).

### 12.1 The leaf count at J v2 (`B1Suffix.lean`, gate sb1-g25)

- **`LeafCnt lo G cL N`**: every leaf over at most `N` committed rows asks `cL` queries. **`leafCnt_v2`**: at
  `lrV2OC` (D109, one salted query) `LeafCnt lrV2OC G 1 N` whenever `32 + 8·N ≤ L` (salt 32 bytes, 8 bytes per row).
  At J, `L ≥ 2^20`, so any `N ≤ 131068` works; the rungs' row counts (`Shp.lanes`) are far below. This replaces the
  11.4 plan's universally quantified leaf-count premise (which is false at `lrV2OC` for oversized inputs) by a
  satisfiable one constructed at J.
- `commitRowsWithOC_rows`, **`commitSourceOC_some`** (log = tree's log, stored levels = tree's run, shape = target,
  `lanes` rows), `afterSwitchOC_rows`, `proveLaterT_next`, `baseCols_openOk`.

### 12.2 The BASE line and suffix twins (`B1Suffix.lean`, gate sb1-g25, commit `7274402c8`)

- **`proveBaseLineT`** (mask commitment and transcript fresh; the re-run `verifyBaseOC` re-asks the transcript block
  `m1…m5-1` and the data/mask columns, `baseList`; returns `LInfo` = (mask tree offset, list, tail start)),
  **`fgt_proveBaseLineT`** (forgets to `proveBaseLineOC`, no premise), **`honest_proveBaseLineT`** (data tree's
  `hdt`/`hcL`/`hlog`, `LeafCnt` and the mask lanes `≤ N`), `rlog_proveBaseLineT_le` (≤ `basePB`).
- **`proveSuffixT`** (returns `SInfo := LInfo × LInfo × LInfo`; rung 3's data offset is rung 2's `LInfo.1`, BASE's
  is rung 3's), **`fgt_proveSuffixT`** (forgets to `proveSuffixOC`, no premise), **`honest_proveSuffixT`** (W2
  tree's facts, `LeafCnt lo G cL N`, W3/W4/BASE-mask lanes `≤ N`, `64 ≤ L`), `rlog_proveSuffixT_le` (≤ `suffixPB`).
- Fixture `nv_leaf` (`L = 64`, four rows fit); failure `nv_leaf_fails` (five rows: the leaf asks no query).

### 12.3 The chain lists (`B1SuffixChain.lean`, gate sb1-g26)

- `reaskOk_of_honest` (converse of `honest_reaskL`), `honest_obindC_some`, `honest_bindC_path`, **`chainOk_of`**.
- `proveLaterT_replayOk` (+ next root = next commitment's root), **`proveLaterT_chainOk`**;
  `proveBaseLineT_baseOk`, **`proveBaseLineT_chainOk`**.
- `chainL i n := i.2.1 ++ (range n).map (i.2.2 + ·)` and **`honest_laterChainT_suffix`**: after an honest successful
  `proveSuffixT` (result `sx`), at every log extending the log after it, `laterChainT … w2.oracle.root b2 sx.1.1
  (chainL sx.2.1 (replayB bd ⟨w2,w3⟩)) (fun _ => chainL sx.2.2.1 (replayB bd ⟨w3,w4⟩)) (fun _ => chainL sx.2.2.2
  (baseB bd w4))` is honest and has no fresh point on any oracle. This is 2c input "chain lists" for
  `honest_towerVerifyT`.
- Fixture: an honest one-query re-ask names its point; failure: the same list at another log does not.

No premise carries a conclusion; no finding against the target (`εzk = q·2^-128 + R·2^-120` unchanged).

### 12.4 Gates and commits

- sb1-c77..c90: checks (drafts outside `formal/`). Axiom prints of `honest_proveSuffixT`, `fgt_proveSuffixT`,
  `rlog_proveSuffixT_le`, `honest_proveBaseLineT`, `honest_laterChainT_suffix`, `proveBaseLineT_chainOk`, both
  `nonVacuity`: `propext`, `Classical.choice`, `Quot.sound`. Peak RSS of a check: about 4 GiB.
- Name scan: all new names unique in the tree (the fixture names `nvA`, `nv_ok`, `nv_fail` existed elsewhere and were
  renamed `b1scA`, `b1sc_ok`, `b1sc_fail`).
- sb1-g25: `zk lean` PASSED (log SHA-256 `40419fc886e9a9b476885a3446f62aab56e484fc4508e6ba1b0d67bb84fd5c6e`); file
  unchanged across the gate (`B1Suffix.lean` `0874f54e…1de229f`); commit `7274402c8`.
- sb1-g26: `zk lean` PASSED (log SHA-256 `b12ebba3e6e9d72a2aa82be3994f32ac765af092bef5a939bbdadf7785d25e00`); file
  unchanged across the gate (`B1SuffixChain.lean` `d738e584…4b6400c64c`); commit `a8c97fbc8`.
- sb1-g27 (root import lines for `B1Suffix`, `B1SuffixChain`): `zk lean` PASSED (log SHA-256
  `719c1571fd6fc9bb9d4d6a6d3631ef3a6bdf13e1c9bcdba8ac6171daed84fd1b`); commit `fa2df3093`.

### 12.5 Revised plan and estimate (2c, in order)

1. **`produceBlockTowerT`** (twin of `QLTowerB.produceBlockTowerOC`, about 20 binds): the bind, context, fold, W2
   commitment, absorb, positions fresh; `firstBlockReplayOC` re-asked (`B1TOCBlock.firstBlockReplayOC_reaskOk` at the
   prover's blocks, as `laterReplay_reaskOk` for the later rung); `proveSuffixT` at the W2 tree's offset; then
   `towerVerifyT` with `psD` from `B1PackWire.decode_reaskOk_enc` + `B1Enc.firstDecodeOC_enc` (the decoded first rung
   is the prover's), `psB`/`psX` the prover's own bind/context blocks (`reaskOk_again`, empty prefix), `psF` the
   prover's first-rung replay list plus its tail, and `h₁`/`h₂`/`h₃` from `proveLaterT_chainOk` /
   `proveBaseLineT_chainOk` (the proof of `honest_laterChainT_suffix` already derives all three; factor them out as a
   lemma in the step-3 file). Still needed: the tail decode of the encoded suffix (`TowerBlockTower.decodeTower_encode`,
   `TailOk`) so that `d.2 = sx.1.1` and `d.1.w2Root = w2.oracle.root`. Estimate 500-700 lines, two files.
2. The joint producer the same way (8.5).
3. The stage twins against privacy A's `startOC`/`traceOC`, the stage OCs and `attachOC` (merged at `871ed14c7`).
4. The b1 assembly theorem once privacy A posts `pOC` (the tagged twin forgets to `pOC`; fresh points ≤ R).
5. Fallbacks if 2c blocks: steps 4 (`JNativeL1DataB` at J) and 3 (per-site lenses), unchanged.

## 13. Session 11: the block tower producer's twin (item 2c, step 3)

Merged `claude/seal-priv` at `305794e4d` (privacy A's QL parts 36-37: `QLVDec`, `QLVStage`, gated spriv-g44); the
root-import conflict resolved keeping both sides with the duplicate `JDeployedConstsJ` line removed (merge
`c9bb090f3`). Main line unchanged (`3a06909a6`, already merged).

### 13.1 The suffix is read back; the chain re-asks it (`B1BlockTail.lean`)

- `colOk_of_authR`, **`laterOk_of_replayR`**, **`baseOk_of_verifyBaseR`**: a later rung or BASE line the
  leaf-generic verifier accepts is one the wire reader reads back (twins of `TowerWire.laterOk_of_replay` /
  `baseOk_of_verifyBase`).
- **`suffixT_tail`**: after an honest successful `proveSuffixT`, its tail is `TailOk`, and at every longer log the
  tower verifier's three chain parts re-ask the prover's suffix by `chainL` of the three infos (the `h₁`/`h₂`/`h₃`
  facts, factored out of `honest_laterChainT_suffix` as planned in 12.5).
- **`decodeTower_blockBytes`**: the re-run's decode of `blockBytes b tail` returns `(p, tail)` (from
  `B1Enc.firstDecodeOC_enc` and `TowerBlockTower.decodeTower_encode`; premise: the later depths at most 64).
- Fixture: an empty later rung is read back at zero rounds; failure: not at one round.

### 13.2 The re-asked parts (`B1BlockPre.lean`)

- `jcFoldRoundsOC_coeff` (the rounds' log and transcript ignore the coefficient list: the first-block replay folds with
  `[]`, the prover with the padded weights), `chFp2_draw_queries`, `chFp2_of_draw`, `blockStartOC_queries`,
  `blockStartOC_some`.
- `encSide`, `packSide_reaskOk`, **`firstEncodeOC_reaskOk`**: on honest openings the ENCODER's frontier packs re-ask
  the A and H commitments (the same `expPs` list as the decode). This was not in the 12.5 plan ("pure in the twin"
  there was wrong: the packs expand, so they query; fresh they would duplicate the A and H tree points).
- `blockCols_some`, `zip_map_pos`; `blockList`, **`blockReplay_reaskOk`** (the replay re-asks the fold block, the
  absorb-and-positions block and the A and H columns); `reaskOk_fresh_block`.
- **`honest_towerVerifyT_path`**: `honest_towerVerifyT` with `h₂`/`h₃` needed only on the path taken. The gated
  `honest_towerVerifyT` quantifies `h₂` over EVERY first-rung batch `b2`, which the prover's lists cannot meet (a
  different `b2` changes the chain's queries); the variant ties `b2` to the replay's run. Not a finding against the
  target: a stronger-than-needed premise in a gated lemma, replaced by a new lemma.

### 13.3 The block producer's twin (`B1Block.lean`)

- `encL`, `BInfo` (the re-run's decode, bind, context and replay lists, the suffix's infos, the re-run's fresh-tail
  start), `blockTailT` (replay, suffix, encoder, verifier re-run), **`produceBlockTowerT`**.
- **`fgt_produceBlockTowerT`**: it forgets to `QLTowerB.produceBlockTowerOC`, no premise.
- **`honest_produceBlockTowerT`**: honest at every oracle given: the A and H trees' stored levels, row counts and logs
  at `offA`/`offH` (the block stage's commitments, to be supplied by the stage twin), `LeafCnt lo Gr cL N` with the
  A, H, W2, W3, W4 and BASE-mask row counts at most `N` (at J v2 `leafCnt_v2`), `64 ≤ L`, and the later depths at most
  64. No premise carries a conclusion; each is a public geometry fact or the block stage's own commitment facts.
- **`rlog_produceBlockTowerT_le`**: fresh points at most `QLTowerB.blockPB lo.bd G C claims`.
- Fixture `b1bk_fits` (the replay list with the W2 commitment between its two transcript blocks fits); failure
  `b1bk_fails`.

No finding against the target (`εzk = q·2^-128 + R·2^-120` unchanged).

### 13.4 The joint producer's twin (`B1Joint.lean`, gate sb1-g29, commit `5a655650d`)

- `laterOk_of_firstJointR` (an accepted first joint rung is read back), `jointStartOC_queries`, `jointStartOC_some`,
  `jointList`, **`jointReplay_reaskOk`**.
- `JInfo`, `jointTailT`, **`produceJointTowerT`**, **`fgt_produceJointTowerT`** (forgets to
  `QLTowerB.produceJointTowerOC`, no premise), **`honest_produceJointTowerT`** (premises: the joint source tree's
  stored levels, row count and log at `offS`; `LeafCnt` with the source, W2, W3, W4 and mask lanes at most `N`;
  `64 ≤ L`; the joint geometry's depths at most 64), **`rlog_produceJointTowerT_le`** (at most `jointPB`).
- The joint wire's decode is pure: `TowerWire.decodeJoint_encode` with the first rung's `LaterOk` (from the prover's own
  re-run) and the suffix's `TailOk` (`suffixT_tail`). `honest_jointVerifyXT`'s chain premises are already path-tied.

### 13.5 Stage twins, part 1 (`B1Stage.lean`, gate sb1-g30)

- **`startT`** (twin of `QLTrace.startOC`; returns the committed joint source and its offset), `fgt_startT`,
  `honest_startT`, **`startT_some`** (fresh log = the source tree's log; stored levels = the tree's run; shape and row
  count): this supplies `honest_attachT`'s source premises at the start's offset.
- **`towerOpenT`** (twin of `QLBlock.towerOpenOC`, returns `BInfo`), `fgt_towerOpenT`, **`honest_towerOpenT`** (A and H
  committed earlier: the block stage's `nwCommitAOC`/`nwCommitHOC`), `rlog_towerOpenT_le` (at most `blockPBn`).
- **`attachT`** (twin of `QLAttach.attachOC`), `fgt_attachT`, **`honest_attachT`**, `rlog_attachT_le` (at most
  `jointPB`).
- Fixture: a refused opener asks nothing, carries no information; failure: its result is not bytes.

### 13.6 Gates and commits

- sb1-c91..c107: checks (drafts outside `formal/`); sb1-b11, sb1-b12: module builds of `B1BlockTail`, `B1BlockPre`.
  Axiom prints of every headline theorem and every `nonVacuity`: within `propext`, `Classical.choice`, `Quot.sound`.
  Peak RSS of a check: about 4.1 GiB.
- Name scan: all new names unique in the tree.
- sb1-g28: `zk lean` PASSED (log SHA-256 `93a2878813108ab23e47e4fe5dc848b09b1e7e153bad241d5e00c8f57cf7520f`); files
  unchanged across the gate (`B1BlockTail.lean` `b6db4030…81082f43`, `B1BlockPre.lean` `18914351…7e3e45fd`,
  `B1Block.lean` `690b1462…94fe9bdd`); commit `b20173db6`.
- sb1-g29: `zk lean` PASSED (log SHA-256 `1a0f8011aac36b7ec3a0f898a89706c755b3cc80e72a390b23fe36d8a943885d`); file
  unchanged (`B1Joint.lean` `ace5939b…a2ff8266`); commit `5a655650d`.

- sb1-g30 (`B1Stage` and the root import lines for the five new modules): `zk lean` PASSED (log SHA-256
  `7bb3ce46c723e86e7730ecee20aac109c201fe400244cee35e2ec1e9bd9b9afe`); files unchanged across the gate; commits
  `36c1ff07c` (`B1Stage.lean`) and `dc5f84410` (root imports).

### 13.7 Revised plan and estimate (2c, in order)

1. **Stage twins, part 2** (privacy A's stage OCs, merged): the block stage (`nwCommitAOC`/`nwCommitHOC` fresh, whose
   tree facts at their offsets are `honest_towerOpenT`'s premises via `commitSourceOC_some`/`commitHOC`; the slot loop;
   `towerStepOC` re-asks `towerVerifyOC` on the same bytes with `BInfo`'s lists plus the terminal absorb's two points
   from `BInfo.2.2`, given that the step's claims and values are the producer's), then IN-C, OUT-C, the emitters and
   `traceOC`; the driver's twin threads the infos with `obindC`. Estimate 800-1,500 lines.
2. **The assembly theorem** once privacy A posts `pOC` (the tagged twin forgets to `pOC`; fresh points ≤ R): blocked.
3. Fallbacks while 2c is blocked: step 4 (`JNativeL1DataB` at J) and step 3 (per-site lenses), unchanged.

## 14. Session 12: the slot twins, the slot loops, the tower step: drafted, NOT CHECKED (disk pause)

Merged `claude/seal-priv` at `32e13dc4a` (privacy A's QL parts 38-43: `QLVStageB`, `QLVAcc`, `QLVComp`, `QLVerify`,
`QLVerifyB`, `QLVerifyC`, gated spriv-g45..g49); root-import conflict resolved keeping both sides with the duplicate
`JDeployedConstsJ` line removed (merge `afd035f8f`, not yet gated: no check could run). Main line unchanged
(`3a06909a6`, already merged).

**Status: nothing in 14.2-14.4 has been checked by Lean.** Every guarded check this session was refused: the guard's
disk floor is 40 GiB and `/System/Volumes/VM` stayed at 39.4-39.5 GiB (sb1-c111 refused after a 30-minute wait;
sb1-c112 queued). Only sb1-c108..c110 ran (the first 140 lines of `B1Slot.lean`: `scChal_scProve`, `scLoop_prefix`,
`reaskOk_blk` compiled clean at c110). The coordinator paused the lane (disk pause, drafts capped); nothing was written
under `formal/`, nothing deleted. The descriptions below are of the DRAFTS: their statements are the intended ones, not
proved results.

### 14.1 Finding (design, not against the target): the slot prover re-asks inside itself

The honest slot prover (`QLSlot.jStSlotProveOC`) asks the routing draws, then `slotProveOC` asks the SAME draws again
(same transcript), and after the sumcheck rounds (`scProveOC`) it re-derives the rounds' challenges (`scChalOC`: the
same absorbs and squeezes again). Tagged fresh, each would be a deterministic duplicate fresh point. Both are tagged
re-asks. The block verifier's slot loop (`SrcRep.jcSlotsLoopOC`) re-asks the prover's slots too; when its sumcheck
refuses, its `pb-term` absorb is at a transcript the prover never reached, so that one query is fresh (the stage then
refuses). The tags follow the verifier's own path (`tagIf` on the sumcheck's verdict), never a query value.

### 14.2 One slot (`B1Slot.lean`)

- `scChal_scProve` (the re-derivation asks exactly the rounds' log, same end transcript), `scLoop_prefix` (the
  verifier's sumcheck on the prover's words asks a prefix of that log; all of it, same end, when it accepts),
  `reaskOk_blk` (a block `o, o + 1, …` of any length re-asks a computation whose log is a prefix of the held log).
- `SlotI` (start of the slot's fresh block, position of its `pb-term`), `spineRest`, `slotSpine`, `slotTerm`.
- **`slotProveT`**, **`jStSlotProveT`** (twins), `fgt_slotProveT`, **`fgt_jStSlotProveT`** (forget to the OCs, no
  premise), `honest_slotProveT`, **`honest_jStSlotProveT`** (every oracle, no premise), `slotFin_ok`, `jStTail_ok`,
  `slotProveT_some`, **`jStSlotProveT_some`** (fresh log = spine ++ `pb-term`, info = (start, start + |spine|), the
  returned transcript = after `pb-term`).
- **`vSlotT`** (the verifier slot: spine part re-asked at the info's block; `pb-term` re-asked at the info's position
  when the sumcheck accepted, fresh otherwise), **`toOC_vSlotT`** (= `jcSlotStepOC`), `vFirst_prefix`,
  **`honest_vSlotT`**, `jcSlotStepX_ok`, `jcJSlotStepX_ok`, **`vSlotT_ok`** (an accepted step ends at the prover's
  transcript after `pb-term`).

### 14.3 The loops (`B1SlotLoop.lean`)

- `liftI`, `fgt_bindC_liftI`, `liftI_ok`, **`ebindC`** (count-threading `Except` bind), `fgt_ebindC`, `run_ebindC`,
  `rlog_ebindC`, `honest_ebindC`.
- **`ownedSlotT`**, **`advanceT`**, **`proveLoopT`** (one `SlotI` per slot), `fgt_ownedSlotT`, `fgt_advanceT`,
  **`fgt_proveLoopT`** (forgets to `proveLoopOC`, no premise), **`honest_proveLoopT`** (every oracle, no premise).
- **`SlotsOk`** (each slot's spine and `pb-term` held at its info's positions, slot after slot), `slotsOk_mono`,
  `slotsEnd`, `advanceT_some`, **`proveLoopT_some`** (on success the slots are `SlotsOk` at the log after the loop
  and the cursor ends at `slotsEnd`).
- **`vLoopT`**, **`toOC_vLoopT`** (= `jcSlotsLoopOC`), **`honest_vLoopT`** (given `SlotsOk`).

### 14.4 The tower step (`B1BlockEnd.lean`)

- **`againOf T c`** (a twin asked again: its `j`-th fresh query re-asks `c + j`), `toOC_againOf`, `rlog_againOf` (no
  fresh point), **`honest_againOf`** (honest at every log extending the log after T's first honest run). Generic: any
  later re-run of a computation the prover's twin already ran honestly needs no new list.
- `nav_obindC`, `nav_bindC`; `verifyOfInfo` (the block verifier's twin rebuilt from `BInfo`);
  **`produceBlockTowerT_end`** (on an honest successful producer run, its verifier re-run rebuilt from the returned
  bytes and `BInfo` was honest at a log of length `BInfo.2.2`, its fresh points following inside the log after the
  producer).
- **`towerStepT`**, `toOC_towerStepT` (= `towerStepOC`), `rlog_towerStepT` (no fresh point), **`honest_towerStepT`**.

No premise carries a conclusion; no finding against the target (`εzk = q·2^-128 + R·2^-120` unchanged).

### 14.5 Unchecked drafts, in check order (all in the session scratchpad's `sb1/` subdirectory, outside `formal/`)

| order | file | lines | SHA-256 (first 16) | depends on | state |
|---|---|---|---|---|---|
| 1 | `B1Slot.lean` | 659 | `eb828f4237ee24c5` | `B1TOCProd`, `B1TOCBase`, `QLSlot` (all gated) | lines 1-140 checked (c110); rest unchecked |
| 2 | `B1SlotLoop.lean` | 467 | `a85d670360a72bb9` | `B1Slot` | unchecked |
| 3 | `B1BlockEnd.lean` | 307 | `63360870be9b0fca` | `B1Stage` (gated) | unchecked |
| 4 | `sib_part.lean` | 39 | `cb1b5627d9b1dbfb` | `QLTree`, `B1TOCAuth.sibI` | unchecked fragment (`readPath_sib`, for `MaskColOk`); goes into the stage file |
| 5 | `B1BlkStage.lean` | 226 | `1311c964c2e3c50f` | `B1SlotLoop`, `B1BlockEnd`, `B1TOCMask`, `QLBlock` | unchecked; definition plus a PARTIAL `toOC_blockStageT` ending in a `sorry` placeholder: never to be copied into `formal/` as is |

`B1Slot` and `B1BlockEnd` are independent and can be checked in parallel; `B1SlotLoop` needs `B1Slot` built (module
build), `B1BlkStage` needs both. Expected first-check fixes: beta-redexes after `refine … fun … => ?_` (add
`beta_reduce` before `rcases`/`by_cases` on the match discriminant), `rw` instance order in `slotProveT_some`, and
the `nav_obindC` chain in `produceBlockTowerT_end` (15 steps through `produceBlockTowerT`/`blockTailT`).

### 14.6 Revised plan and estimate (2c, in order)

0. **On relaunch**: check drafts 1-3 (fix, name-scan, gate as sb1-g31, commit, root imports), and gate the merge
   `afd035f8f` with them.
1. **The block stage's twin** (`B1BlkStage.lean`, draft outside `formal/`): definition written (commits, the mask tree,
   the transcript and draws fresh; `proveLoopT`; `vLoopT` at the prover's infos; the mask opener fresh; the mask check
   re-asking the opener's block read off the counts plus `mColsPs` at the mask tree; `towerOpenT`; `towerStepT` at the
   opener's `BInfo`). Remaining: `toOC_blockStageT`; honesty, whose inputs are `proveLoopT_some` + `honest_vLoopT`
   (slots), `maskVerifyOC_reaskOk` with two new facts (the opener asks `mvPQ` of its own opening; its columns are
   `MaskColOk`: the stored levels' sizes bound the siblings), `honest_towerOpenT` with the A/H commitments' tree facts
   (`commitSourceOC_some`; a `commitHOC` twin of it), and `honest_towerStepT` from `produceBlockTowerT_end` +
   `openingInput` (the step's claims, values and transcript are the opener's). Estimate 500-700 lines.
2. Then IN-C, OUT-C (they use the same slot loops: `proveLoopT`, a verifier-loop twin), the emitters, `traceOC`, the
   driver: estimate 600-1,000 lines.
3. The assembly theorem once privacy A posts `pOC`.
4. Fallbacks unchanged (step 4 `JNativeL1DataB` at J; step 3 per-site lenses).
