# D102 (a): the Lean component library

Status: DESIGN NOTE, source-only (2026-12-03). Nothing here was built. Every count is COUNTED from the files in
`formal/ZK60Formal/`, checked out at `b5e65e970`, unless it is marked ESTIMATE. Paths below are relative to that directory.

**The direction (D102):** build the Lean work as reusable components. The shared machinery is proved once, and a
new ZKP is a composition and an instance of components, not a new proof.

**The acceptance criterion (the owner's clarification of D102):** "organized so that we can largely reuse all the
Lean for any new ZKP, as much as possible; a lot of work at first, then much easier". So this note optimizes for
how much later work is reused, not for the smallest migration. Section 5 sets measurable targets for three kinds of
new ZKP. Where generality and migration cost trade off, the note shows both options and recommends the more
reusable one.

## 1. Inventory: what is proved more than once today

**The tree.** 782 top-level modules, 414,856 lines and 12,227 theorems. `ThirdParty/` adds another 15 files and
2,882 lines.

**Import closures** (from the `import ZK60Formal.*` lines):

| Closure | Modules | Lines |
|---|---|---|
| R13 (roots `HonestShieldTop`, `HonestShieldZKProgInst`) | 586 | 286,242 |
| W16R2 (roots `HonestShieldU1ZKProgInst`, `HonestShieldU1Top`, `RunStgShieldU1Run`, `BlockW16U1Done`) | 649 | 358,402 |
| J (every `J*` and `B6b*` module) | 540 | 225,677 |

- The R13 closure lies entirely inside the W16R2 closure.
- W16R2 added **63 modules and 72,160 lines** to R13 (20.1% of its closure).
- J so far adds **47 modules and 22,088 lines** that are not in W16R2's closure. Its honest prover, zero-knowledge
  and readings lanes (J8 to J10) are still to come.
- The 8B profile (J31) has no Lean yet (`formal/README.md:22-23`).

### 1.1 Copies by renaming: R13 against W16R2

I compared 33 modules pairwise. Each pair is one R13 module `X` and its W16R2 twin `XU1`, `BlockW16U1*` or
`LayoutW16`. Before the line diff I erased the profile tokens (`shdP`, `shdU1`, `U1`, `R13`, `W16`, and so on). On the
W16R2 side, **21,463 of 42,080 non-blank lines (51%) and 594 of 1,389 theorem names match R13**. The matches
concentrate in two layers:

| Layer | R13 | W16R2 | W16R2 lines equal to R13 | Theorem names in common |
|---|---|---|---|---|
| Honest prover and refusal cover (`HonestShield*` / `HonestShieldU1*`, 10 pairs) | 22 modules, 32,625 lines | 10 modules, 16,321 lines | 9,311 | 362 of 610 |
| Zero knowledge (`HonestShieldZK*` / `HonestShieldU1ZK*`, 13 pairs) | 20 modules, 37,886 lines | 14 modules, 25,463 lines | 11,296 | 202 of 577 |

Worked example: the two top files are the same proof with a different prefix.
- `shdP_honest_productionReadyL` (`HonestShieldTop.lean:1228`) and `shdU1_honest_productionReadyL`
  (`HonestShieldU1Top.lean:1168`) match on 89% of non-blank lines.
- So do `_proverMatch` (`HonestShieldTop.lean:918` / `HonestShieldU1Top.lean:874`) and `_hcover` (`:967` / `:923`).
- `HonestShieldU1ZKFixedSegs` matches its R13 twin on 82% (2,988 lines), `HonestShieldU1RunRefusal` on 85%, and
  `HonestShieldU1RunProg` on 89%.

Where W16R2 did reuse R13, it went through hand-written transports, not an interface:
- coins are mapped into R13's coin type "so ALL `Q = 256` R13 row bridges apply verbatim"
  (`HonestShieldU1ZKProgHelpers.lean:88`, `:450-479`);
- "the exact same 23-slot shape list by `rfl`" (`HonestShieldU1ZKBase.lean:401`);
- `RunStgShieldU1InAlg.lean:9` and `RunStgShieldU1OutAlg.lean:9` reuse the stage algebra and add only
  "boundary-coupled twins".

### 1.2 The same block facts at three configurations

`BlockW16U1*` (16 modules, 10,383 lines, 371 theorems) says it "mirrors" the development-rung `Block*` files:
- `BlockW16U1LookBase.lean:6`, `BlockW16U1LookCov.lean:6`, `BlockW16U1HostQkv.lean:6`;
- `BlockW16U1HostSzc.lean:4-9`, which gives the port's constant changes (`wrho`, `score`, `lt`, `lh`, plane indices).

`BlockR13*` (54 modules, 16,763 lines) is the same layer at R13. Textual overlap between the copies is only 5% to 38%
(`BlockHostSzc` → `BlockW16U1HostSzc` 34%, `BlockLookCov` → `BlockW16U1LookCov` 21%). They are re-evaluations of one
slot IR at new constants, not renamed copies. So the duplicated thing is the *method* (evaluate the IR at a
configuration, then read the relation off), not the text.

### 1.3 J restates whatever reads fixed transcript offsets

J's block runs W16R2's slot loop, but its header has 16 operations instead of 10. Its roots sit at
`hdrLen + 0/6/10` instead of `+0/3/7`. As a result:
- `JBlockFS.lean:4-12` restates W16R2's `tSeen_trace`, `blockWinX_slotsWin`, `block_sumchecks_fs_knowledge_pos`,
  `blockSlots_fin_canon` and `blockSlots_terminal`, "with the PROOFS of W16R2's lemmas carried over";
- `JBlockRel.lean:5-14` does the same for the define and LogUp windows (`hdrLen + 4` against `hdrLen + 7`).

That is 1,847 lines (778 + 1,069). The cause is general: **73 modules (721 lines) write a transcript position as
`hdrLen + <literal>`**. Every new header layout re-opens those modules. The first-rung lane's open item (a), the
"fixed-offset reading" (milestone 5), is the same problem.

The pairs that are not copies have structural, not textual, overlap of 1% to 3%:
- `JRunSound` against `RunStgShieldU1Run` ("the `RunStgShieldU1Run` analogue", `JRunSound.lean:3`);
- `JBlockM` against `ExtractW16Block`;
- `JRunInst` against `RunBlkU1Spec`.

They are the same proof shape written again against a new predicate.

### 1.4 Foundations stated several times in strengthening versions

**Round-by-round notions (6):**
- `RbrSound` (`FSRbr.lean:182`)
- `RbrWide` (`FSWideRbr.lean:417`)
- `RbrWideT` (`FSPathRbr.lean:40`)
- `Composed` (`FSCompose.lean:99`)
- `ZComposed` (`FSPath.lean:84`)
- `CodeRbr` (`ExecComposeFS.lean:480`). The largest-doomed argument "is re-proved on chains"
  (`ExecComposeFS.lean:62`; finding L8-2).

**Schedule structures (4):** `SubProt` (`FSCompose.lean:253`), `SubProtP` (`FSPathSched.lean:42`), `CSub`
(`ExecComposeFS.lean:437`), `Tree` (`FSTreeRbr.lean:222`).

**The wide-digest hit lemma (3 versions):** `wideHit_prob_le` (`FSWide.lean:180`), `wideHit_prob_le_pos`
(`FSPathWide.lean:60`), `wideHitP_prob_le` (`FSTree.lean:72`).

**Chain-soundness theorems (7):**
- `chain_sound` (`FSChain.lean:448`)
- `chain_sound_wide` (`FSWide.lean:567`)
- `chain_sound_wide_seq` (`FSPathWide.lean:523`)
- `fs_chain_sound_of_rbr_wide` (`FSWideRbr.lean:712`)
- `fs_chain_sound_of_rbrWideT` (`FSPathRbr.lean:444`)
- `fs_code_chain_sound_sched` (`ExecComposeFS.lean:821`)
- `fs_tree_sound` (`FSTreeRbr.lean:383`)

Each version generalizes the one before. None is a wrong copy, but every consumer has to pick one, and the three
transfers between them (`rbrWide_of_rbrSound`, `FSComposeBlock.lean:82`; `rbrWide_toCode`, `ExecOpeningFS.lean:117`;
`RbrWide.comap`, `FSCompose.lean:68`) are glue that a single notion would not need.

**The coin shift, written out 6 times.** Six shift lemmas each prove "some `Δ` absorbs the data difference", then
copy the same ten-line law and joint-law proofs (`choose Δ`, `funext`, `map_uniform_shift_snd` /
`map_uniform_add_right`):
- `mOpenView_shift` (`HidingMOpening.lean:302`)
- `cfsView_shift` and `cfsViewMasked_shift` (`HidingSumcheckJoint.lean:442`, `:515`)
- `rungColumns_shift` and `baseView_shift` (`B6bRungHiding.lean:224`, `:276`)
- `laterView_shift` (`B6bTowerHiding.lean:446`)

Compare `B6bRungHiding.lean:245-260` with `HidingSumcheckJoint.lean:576-588`: the bodies are identical up to names.

**The pad-block surjectivity, proved 3 times:** `padBlock_surjective` (`HidingRows.lean:116`),
`mPadBlock_surjective` (`HidingM.lean:131`), `exists_pad_absorb` (`B6bRungHiding.lean:176`).

### 1.5 Totals

| Duplication | Modules | Lines | Theorems |
|---|---|---|---|
| Renamed copies, R13/W16R2 (§1.1; W16R2 side) | 33 | 44,650 (21,463 equal lines) | 1,389 (594 same names) |
| Same method at three block configurations (§1.2) | 70 (`BlockR13*` 54 + `BlockW16U1*` 16) | 27,146 | 1,107 |
| Re-statements forced by fixed offsets (§1.3) | 2 in J; 73 hold the pattern | 1,847; 721 pattern lines | 43 |
| Strengthening re-statements, FS layer (§1.4) | 21 (`FS*` + `ExecComposeFS`) | 11,250 | 20 named versions |
| Coin-shift and pad-block re-proofs (§1.4) | 7 | about 400 copied proof lines | 9 shift/surjectivity + 12 law forms |

**Projected next copy:** J8 to J10 written the W16R2 way would add about 43,661 lines. That is W16R2's honest prover
(16,321), zero knowledge (25,463) and export check (1,877) (ESTIMATE, from the J port plan's §2 table,
`ZK60_LEAN_J_PORT_PLAN.md:65-70`).

## 2. What is already generic, and what is hard-coded

**Generic: keep these, they become the library's spine.**
- **Statements and assembly.** `IntModel`, `Arith`, `Protocol`, `ProductionReadyL` (`Statements.lean:101`, `:115`,
  `:125`, `:351`), plus:
  - `productionReady_of` (`Assembly.lean:404`)
  - `knowledgeSound_of_extract` (`Assembly.lean:331`)
  - `complete_of_checks`, `εc = Σ εᵢ` (`CompleteSub.lean:688`)
  - `zeroKnowledge_of_hybrid` (`ZKHybrid.lean:652`)
- **Sub-protocol soundness, generic in sizes and field:**
  - `sumcheck_sound` (`SoundSumcheck.lean:329`)
  - `opening_sound` with RS instances at δ/3 and δ/2 (`SoundOpening.lean:129`, `:224`, `:238`)
  - `groups_sound` (`SoundGroups.lean:231`)
  - `logup_block_bound` (`SoundLogUpBlock.lean:304`)
  - `fs_opening_knowledge` (`FSOpening.lean:644`)
  - `fs_logup_chain_sound` (`FSLogUp.lean:266`)
- **Hiding lemmas, parametric in `Q`, `k`, `N` and the field:**
  - `openingView_law_eq` (`HidingOpening.lean:285`)
  - `cfsView_joint_law_eq` (`HidingSumcheckJoint.lean:576`)
  - `mask_open_law_eq` (`HidingMOpening.lean:584`)
  - `block_view_law_eq`, the layer composition (`HidingBlock.lean:56`)
- **The B6b tower:**
  - `TowerGeom` / `Rung` (`B6bTowerGeom.lean:35`, `:54`)
  - `TowerIface` (`B6bTowerIface.lean:34`)
  - the later rungs' soundness, generic in the code and the fold arity, summed over `List Rung`
    (`laterErr_sum_le`, `B6bTowerSound.lean:1039`; `TowerGeom.provedLater_le_allowance`, `:1097`). The installed
    block tower and J's tower are instances (`:1076`, `:1086`). **This is the model the rest of the library should
    follow.**
- **Executable foundations, profile-free:** `Exec{Field,Blake3,Transcript,Merkle,Mle,Sumcheck,Cfs}`, `ExecSumcheckFS`,
  `ExecComposeFS`.
- **Record-of-functions interfaces that already exist:**
  - `BlockParams`, the block verifier's sub-checks as fields (`ExecBlockVerify.lean:178`)
  - `RunV`, the run as segments (`ProtocolClassify.lean:402`)
  - `ZKShape`, the ZK budget from four counts (`ZKW16Shape.lean:42`; `zk_within_target_of_shape`, `:189`)
  - `RkGeo` (`RunKindsData.lean:50`) and `OpenGeom` (`ExecOpeningBlock.lean:186`)
- **The circuit layer, generic in `BlockShape` and the public data:** `block_circuitIff` (`CircuitBlock.lean:822`),
  `tokenRun_circuitIff` and `classifyRun_circuitIff` (`CircuitTokenRun.lean:274`, `:364`).
- **The generic foundation layer as a whole** (`Sound*`, `Hiding*`, `FS*`, `Statements`, `Assembly`, `CompleteSub`,
  `ZKHybrid`, `Goldilocks` and the `Exec*` foundations): **61 modules, 27,172 lines, 1,118 theorems**, only 6.5% of the
  tree.

**Hard-coded: this is what blocks reuse.**

| Hard-coded choice | Where | Consequence |
|---|---|---|
| Transcript positions as `hdrLen + k` literals | 73 modules, 721 lines | Every new header layout restates its readers (§1.3) |
| The run's shape: IN-C, `L` blocks, OUT-C | `RunV` fields `inC`/`blk`/`outC` (`ProtocolClassify.lean:402-410`) | The 8B next-token run (stages IN/OUT) and J's extra J-root segment do not fit without new structures |
| The installed export as a constant | 56 modules name `shieldExportU1` / `cfgShieldU1` / `export_u1` (640 lines); 34 modules name `w16r2Prm` / `w16r2Fams` (543 lines); A=2504, H=2606, Q=280, depth 15 (`HonestShieldU1Top.lean:3-5`) | The honest and ZK layers are proved per export |
| The 8B parameters as a type | `Kind8B` / `Tag8B` in 6 modules (`FSComposeBlock`, `FSPathBlock`, `FSTreeD55`) | Reusable only at T128 W16R2 |
| Tower hiding with three rungs spelled out | `towerView_law_eq` takes 18 ℕ parameters, one set per rung (`B6bTowerHiding.lean:731`; `lowerView_law_eq`, `:696`) | A 4-rung tower needs a new theorem, although soundness is already over `List Rung` |
| Lookups as committed helper columns | Mentioned at least 10 times in each of 166 modules (173,896 lines), down to the honest/ZK view counts | Swapping the lookup argument (D95 candidate A) touches all layers |
| Weights public | `Weights := Unit` (`formal/README.md:356-357`) | P3 needs a statement change |
| No type classes | One `class` in the tree (`RunShapeExec.lean:30`); everything is explicit structures and parameters | Good for elaboration cost (§6), but composition is done by hand |

## 3. The proposed component library (`ZK60.Lib`, new directory `Lib/`)

**Principle.** A component is a **bundled structure**: its data, its verifier predicate, its honest prover, and the
proofs of its four exported properties. A composition is a **function from components to a component**. A profile is
a **record of parameters plus one composition expression**, and its `ProductionReadyL` is obtained by applying the
generic assembly theorem to it.

**Type classes are used only for ambient algebra** (`Field`, `Fintype`, `DecidableEq`). They are not used for the
component hierarchy.

- *Option T (type classes):* `class SoundComponent extends Component` and so on. Shorter call sites, but
  instance-search depth grows with each layer of composition, `extends` diamonds appear (a masked sumcheck is both a
  sumcheck and a hiding component), and the L8-7 pitfall (two decision instances for one predicate,
  `ZK60_LEAN_ASSEMBLY_20261106.md:1344-1348`) multiplies.
- *Option S (structures):* explicit values, combinators that take components as arguments. Same generality, predictable
  elaboration, and it matches the tree's existing style (§2, last row).
- **Recommendation: S.** It gives up no generality.

### 3.1 Interfaces (signatures only)

```lean
namespace ZK60.Lib
open scoped ENNReal

/-- The transcript layout as DATA: a list of operations; every position is computed, never written as a literal. -/
structure Schedule (Op : Type) where
  ops : List Op
def Schedule.pos {Op} (s : Schedule Op) (p : Op → Bool) (k : ℕ) : ℕ   -- k-th op satisfying p (body omitted)

/-- A public-coin sub-protocol on the code's chain (generalizes SubProt / SubProtP / CSub / Tree). -/
structure IOPComponent (Stmt Msg D : Type) [Fintype D] [Nonempty D] where
  rounds   : ℕ
  width    : ℕ → ℕ                                  -- squeezes per round (vector challenges, FSWide)
  hasMsg   : ℕ → Bool
  ops      : Stmt → Schedule TItem                  -- what it absorbs and squeezes, in order
  accepts  : Stmt → List (Msg × List D) → Prop      -- the verifier predicate
  lang     : Stmt → Prop                            -- the claim it certifies
  state    : Stmt → List (Msg × List D) → Prop      -- RBR state (message-aware, as RbrWideT)
  err      : Stmt → List (Msg × List D) → Msg → ℝ≥0∞
  rbr      : RbrWideT rounds width state err        -- SOUNDNESS: proved once per component
  release  : Stmt → List (Msg × List D) → Prop      -- the claim handed to the next component (FSPath zones)
  honest   : Stmt → Wit → Coins → List Msg          -- the honest prover
  complete : ∀ x w c, lang x → accepts x (transcriptOf (honest x w c)) ∨ refuses x w c
  refusal  : RefusalClass                           -- challenge-only / data-dependent with count (HidingRefusal)

/-- A commitment (Ligero PCS, the mask M, the B6b tower, a salted column tree): binding, extraction, hiding. -/
structure CommitComponent (Msg Root Claims Proof Coins View Pub : Type) [AddCommGroup Coins] [Fintype Coins] where
  commit      : Msg → Coins → Root
  verify      : Root → Claims → Proof → Tr → Except String Tr       -- executable, against the Rust
  verify_iff  : ∀ r c p t, (verify r c p t).isOk ↔ ModelAccepts r c p t
  extract     : List (Q × D) → Option Msg                            -- straight-line, from the commit log
  extractErr  : ℕ → ℝ≥0∞                                             -- in the query count
  extractOk   : ExtractSound verify extract extractErr
  bindingErr  : ℕ → ℝ≥0∞
  view        : Msg → Coins → View
  pub         : Msg → Pub                                            -- what the opening is allowed to reveal
  hides       : CoinShift view pub                                   -- ZK by a coin shift (below)

/-- The coin shift, stated once (generalizes the six shift lemmas of §1.4). -/
structure CoinShift {Data Coins V Pub : Type} [AddCommGroup Coins] (view : Data → Coins → V) (pub : Data → Pub) : Prop where
  shift : ∀ d d', pub d = pub d' → ∃ Δ : Coins, ∀ c, view d c = view d' (c + Δ)

theorem CoinShift.law_eq       [Fintype Coins] [Nonempty Coins] (h : CoinShift view pub) (hp : pub d = pub d') :
  (PMF.uniformOfFintype Coins).map (view d) = (PMF.uniformOfFintype Coins).map (view d')
theorem CoinShift.joint_law_eq [Fintype Ω] [Nonempty Ω] (h : CoinShift view pub) (Y : Ω → β) (D : Ω → Data)
  (D' : β → Data) (hp : ∀ ω, pub (D ω) = pub (D' (Y ω))) :
  (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D p.1) p.2))
    = (PMF.uniformOfFintype (Ω × Coins)).map (fun p => (Y p.1, view (D' (Y p.1)) p.2))

/-- A profile: a model, its arithmetization, the geometry, the segments (each a composition), the leakage. -/
structure Profile where
  model   : IntModel
  arith   : Arith model
  geom    : Geometry                 -- tower rungs (List Rung), fold arity, Q/pads/checks, depths, slot list
  segs    : List Segment             -- NOT fixed to IN-C / blocks / OUT-C
  leak    : model.Input → Leak
  circ    : CircuitIff model arith   -- reused from Circuit* when the architecture is the same

theorem Profile.productionReadyL (P : Profile) (h : P.Obligations) :
  ProductionReadyL P.model P.arith P.protocol P.leak P.εc P.εs P.εb P.εzk
```

`Profile.Obligations` is the short list of facts that stay per profile:
- the geometry's `Valid` (numeric, by `norm_num` on the instance);
- the slot IR facts (§4, step 8);
- the readings that tie each component's executable verifier to the Rust (D102 note (c)).

### 3.2 Composition

- **Sequential, on one transcript.** `seq : IOPComponent → IOPComponent → IOPComponent` concatenates schedules and
  hands the first component's `release` to the second's `lang`.
  - Soundness comes from the path-wise theorem (`fs_chain_sound_of_zpath` / `fs_chain_sound_schedP_path`), so the
    query-free error is the **sum along the hand-off path**. The rate per query is the maximum.
  - That is one theorem, proved once, replacing the seven chain theorems of §1.4 (they stay as corollaries).
- **Trees (D55 forks and joins, J's nested transcript).** `fork : List IOPComponent → (join : IOPComponent) →
  IOPComponent`, on `fs_tree_sound` (`FSTreeRbr.lean:383`).
- **Parallel openings.**
  - `par : CommitComponent → CommitComponent → CommitComponent`. Its coins are the product, so hiding is
    `CoinShift` of the product (both shifts at once).
  - Binding and extraction errors add (a union bound).
  - The view decomposition that `HonestShield*ZKViewBridge` does by hand becomes `par` plus `CoinShift.joint_law_eq`.
- **Error budget as data.** Each component exports `err` as a term. The profile's budget is a `List.sum` of terms
  evaluated once on the instance. `ZKShape`'s four counts are computed from the components' leaves, nodes and chain
  points, not counted by hand.
- **The run.** `run : List Segment → Component`.
  - Segment boundaries are equalities of committed planes (the current boundary links).
  - IN-C/OUT-C, IN/OUT, J's root segment and the 8B token stages are all just segments.
  - The honest prover, the refusal cover and the hybrid ZK argument are proved **once over `List Segment`**. That is
    the generic form of the 70,511-line R13 and 41,784-line W16R2 honest-plus-ZK layers.

### 3.3 Generality choices that raise reuse

Each item is a parameter or an interface, never a fixed definition.

1. **Transcript positions** come from `Schedule.pos`, not `hdrLen + k`.
2. **The run** is `List Segment`.
3. **The tower** is `List Rung`, and hiding is proved by induction on it, like soundness. Fold arity is a parameter
   (the J plan already requires it, `ZK60_LEAN_J_PORT_PLAN.md:150-152`).
4. **Lookups are an interface** whose only conclusion is "every looked-up tuple lies in the table" with an error. That
   is the only form `BlockSat` consumes (`formal/README.md:362-364`). Committed helper columns are one implementation.
5. **Commitment row layouts** (A/H/M rows, pads, checks) are *outputs* of the composition, not constants.
6. **Coins** are flat vectors `Fin n → F`, with an equivalence to the structured form. They are never a type indexed by
   the geometry (see §6).
7. **Leakage `Λ` and the public part** are fields of `Profile`, so a statement variant (P3: weights hidden) is a new
   `leak`/`pub` and a new commitment for the weights, not a new run proof.

## 4. Migration plan (every merged theorem keeps building at every step)

**The rule.** An existing theorem is never edited in place. It is re-proved as a one-line corollary of the
instance, under its old name, and its own proof file is deleted only after `#print axioms` and the name scan pass.
Old names stay as aliases for at least one release.

| Step | What | Size (ESTIMATE unless COUNTED) | Unblocks | Risk |
|---|---|---|---|---|
| 0 | **Finish the first-rung milestone 5** on `claude/lean-first-rung-m5` (`B6bFirst*`) unchanged, and merge it. One brief addition at no cost: write each transcript offset it reads as a named `def`, not a literal, so step 4 can replace it | In progress: 9 modules, 2,609 lines, 109 theorems merged (COUNTED) | Step 3 | Low |
| 1 | **`Lib/` core:** `Schedule`, `IOPComponent`, `CommitComponent`, `CoinShift` with its two law theorems, `seq`, `par`, `fork`, error terms. Additive only | 8–12 modules, 3–5k lines, 150–250 theorems | Everything | Low |
| 2 | **Foundation adapters:** the existing lemmas become component instances, with proofs unchanged. Instances: sumcheck (plain, CFS-masked, extended), zero-check, batching, LogUp (fold, α), Ligero opening (δ/3, δ/2), `M`, the salted Merkle column commitment, the transcript chain, refusal classes. Re-derive the 6 shift lemmas' law forms from `CoinShift` | 10–14 modules, 3–6k lines; retires about 400 copied lines | Composition of real profiles | Low |
| 3 | **FS unification:** one chain theorem on `Schedule` (path-sum, trees). The 7 chain theorems, 6 round-by-round notions and 4 schedules of §1.4 become corollaries or aliases | 1–2k new lines; 2–3k retired of 11,250 | Step 4 | Medium: the corollary statements must match exactly (§6, no `rfl` across folds) |
| 4 | **The tower as a component:** hiding by induction on `List Rung`, replacing the 18-parameter `towerView_law_eq`. Fold the first rung (step 0) in as `TowerGeom.first`; `B6bTowerSound`'s later rungs are already in this form | 2–4k new lines; re-derives `B6bTower*` and `B6bFirst*` (17 modules, 7,385 lines) | Any tower shape (§5 (i)) | Medium: dependent coin types per rung (§6) |
| 5 | **The block-verifier component on `Schedule`:** W16R2's `ExecBlockFS`/`ExtractW16*`/`CountW16Slots` and J's `JBlockFS`/`JBlockRel` become two instances of one layer. Clears the `hdrLen + k` pattern from 73 modules | 3–5k new lines; retires J's 1,847 restated lines and most of the 721 offset lines | J's and J31's blocks as instances | Medium-high: 73 modules touched; do it W16R2 first, then J |
| 6 | **The run component and the generic honest/ZK layer over `List Segment`.** W16R2 is the first instance; R13 is re-derived second, while its own files still build | 25–40k new generic lines; the instances 3–6k each. Retires about 100k lines (R13 70,511 + W16R2 41,784, minus the instances) | J8/J9 without a third copy; every later profile | **High:** the largest step. Spike first: one segment (`HonestShieldU1SegRefusal`, 2,078 lines) as an instance |
| 7 | **J8 to J10 as instances** of step 6 | 6–10k lines, against about 43,661 by copying | J's `ProductionReadyL` | Medium |
| 8 | **The slot-IR layer by reflection (optional, gated by a spike):** one Boolean checker over the symbolic slot IR, proved sound once, run by `decide` per configuration. Replaces the per-configuration evaluations | 3–6k new lines; retires up to `BlockR13*` + `BlockW16U1*` (27,146 lines) | Block-shape changes at almost no cost | **High:** the kernel cost of `decide` (§6). The checker must work on the IR, never on cube values such as `valsXS_u1` |
| 9 | **J31 (8B) built only as an instance**: the library's acceptance test | §5 (iii) | The 8B production statement | Medium |

**Progress, 2026-12-04 (merged into the main line; each piece gated, independently reviewed, and built merged):**
- Steps 1 and 2: done (step 2's adapters complete except the deferred ArkLib adapter; last merge `391e093b1`).
- Step 3: done (`e3ffb1818` for 3.1 `Lib/FSChainHit` and 3.2 `Lib/FSChain`; `aa1107ddd` merged into `2a2d042d7` for 3.3 the 7 chain theorems and 6 round-by-round notions as corollaries, and 3.4 the per-round tree on the codec chain). Caveat recorded for 3.4: its query-free term sums the round errors along every verifier chain, not only the hand-off path.
- Step 4: done, merged `ed17202a9`: `Lib/TowerHiding`, `B6bTowerChain` (hiding by induction over any number of rungs, first rung included), `B6bTowerComponent`; the 18-parameter `towerView_law_eq` is now a one-term corollary.
- Step 5: done (`966a0ee1b` for 5.1 `Lib/BlockVerifier`; `135c57ab2` merged into `2a2d042d7` for 5.2–5.5: the block verifier's slot, terminal, define and LogUp windows generic in the root header, with spacing as a separate `RootHdr.Spaced` predicate; 351 legacy signatures unchanged).
- Step 6: done, merged `2a2d042d7` (formal tree `d09d6a21b`): spike (`54e526ae7`), frozen `Lib/SegmentRun/Trace` (`0d707cd61`), honest lane (`Lib/SegmentRun/Honest`, `W16R2Honest` with packed-site bridge, `R13Honest`; `753995d4f`), privacy lane (`Lib/SegmentRun/Privacy`, `W16R2Privacy`, `R13Privacy` with no end-to-end ZK premise; `18b73931e`), and `Lib/SegmentRun/RunAssembly` deriving the four legacy W16R2 and R13 `classifyOpenP` and `productionReadyL` endpoints from the honest and privacy lanes.
- Step 7 (J8–J10 and J7 soundness closure): in progress. Frozen data-only `Lib/SegmentRun/JRunInterface` (`9294310c`) merged; merged parallel foundations across all Step-7 lanes: J8 honest & concrete 28-segment producer + tower + native wiring + sample/refusal + readback/replay stack (`Lib/SegmentRun/JHonest`, `CensusFold`, `StageSlot`, `StageFold`, `OutWire`, `ScheduledTrace`, `RetainedFrontier`, `InWire`, `Bookends`, `OwnedSlot`, `OwnedSchedule`, `BlockWire`, `ProverFold`, `WideExec`, `WireRun`, `OwnedEndpoints`, `OwnedBlock`, `InstalledProducer`, `ProverCommit`, `ProverTower`, `BlockFirstWire`, `ProverBlockTower`, `TowerBackend`, `BlockSources`, `ConcreteSlots`, `OpeningBackends`, `NativeWiring`, `WireVerify`, `ShieldSample`, `NativeRefusal`, `ReadbackCensus`, `ReadbackBlock`, `ReadbackEndpoints`, `RunReplay`, `EmittedBlockStep`, `RetainedFrontierOC`; `8e2a5bcf3`, `0eb51f3e4`, `dd02399bc`, `6341de7f6`, `c19401ecf`, `b973ddcb8`, `27ca85d07`, `1c6fcaa95`, `2bc97d1d9`, `c3d2ff7a6`, `c1ff3528b`, `9a07e42a3`, `8fd2eb8e8`, `e2a61bba0`, `7adad14ce`), J9 privacy conditional framework + shared-filler Level-1/two-level, `ScheduledTrace` bridge, sampler boundary, direct `JNativeFSWitness`/`OwnedSchedule` bridge, `InstalledProducer` custody/receipt bridge, exact receipt-law equivalence, `WireVerify.shieldReceipt` release-law/two-level bridge, `ShieldSample.receiptFromAdmissible` custody/mass/hHV bridge, verdict-conditioned `JVerdictNativeFSWitness`/`jShieldProtocol`, and unified `jInstallIdealL1Draws` joint-custody/26-block-packing/W2-switch bridge + M12–M18 full 194-tree tower/salted-coins/point-counting/causal-FS/production-ready/Rust-execution-ordered interleaved-DAG stack (`Lib/SegmentRun/JPrivacy`, `Leakage`, `Schedule`, `TowerView`, `TerminalBridge`, `Level1View`, `NativeSourceAndTrace`, `SamplerBoundary`, `NativeScheduleBridge`, `InstalledProducerBridge`, `InstalledReceiptLaw`, `ShieldReleaseBridge`, `ShieldSampleBridge`, `ShieldProtocolBridge`, `IdealL1DrawsBridge`, `IdealFullTowerDrawsBridge`, `CompleteNativeCoinsBridge`, `FullSaltedCoinsCountBridge`, `JPointCountingBridge`, `CausalFSCollisionBridge`, `JProductionReadyBridge`, `J194TreeMerkleGraphBridge`; `6ff19b07c`, `06a49f85a`, `39b0cc798`, `399898b36`, `b6011f742`, `36d7a9c5f`, `1652ed7f3`, `5034fff41`, `61e6286d0`, `a497f2b72`, `35b78bced`, `1846086d4`), J7 soundness closure C1–C2 + OC-adversary `Adv` + replay `Replay`/`ReplayDec`/`BlkRep`/`SlotRep`/`SrcRep`/`TermPrim`/`TermRung`/`TermReplay`/`TermBase`/`TermRep`/`RunBlk`/`InstGeo`/`InstDef`/`HdrSq`/`HdrRep`/`RunBlk4`/`SlotN`/`RunBlk4N`/`InCnt`/`RepInstH`/`RunBlk4NH`/`RunBrM4H`/`Budget97`/`WitCore`/`SharpFS`/`SharpM`/`ExpandJ`/`AsmJ`/`AsmJR`/`AsmJF`/`RunFS`/`PosOC`/`RunPub`/`DecOC`/`DecIO`/`RepOC`/`SigAd`/`AccT`/`AsmInst`/`RelInst`/`ForestJ`/`AlJ`/`ChgJ`/`RelInstR`/`RelInstB`/`VPos`/`RepInstG`/`RepInstP`/`KeysQ`/`SrcSkip`/`TermPos`/`TailKs`/`TailRep`/`BlkFull`/`TailRepG`/`VSing`/`VInJ`/`VSingG`/`VPathJ`/`FinJ`/`WinRun`/`WinCs`/`WinM`/`WinF`/`WinAg`/`WinFz`/`WinSc`/`WinSq`/`WinNest`/`WinGd`/`WinSt`/`WinStP`/`WinStS`/`WinBF`/`WinCv`/`WinBU`/`WinCvR`/`WinCvS`/`WinCap`/`WinCvSt`/`WinCvH`/`WinCapJ`/`WinCapLS`/`WinStU`/`WinCvStU`/`WinStR`/`WinStL`/`WinCvStL`/`WinStJ`/`CBStW`/`CBBind`/`CBOpen`/`CBIO`/`CBRun`/`CBBR`/`CBBRB`/`CBForest`/`CBHdr`/`CBHdrJ` + 4-cut `FourCut/Base`/`Def`/`Sc`/`Run`/`Pfx`/`End`/`ScN`/`EndN`/`First4`/`AlgJ4`/`HbrJ4`/`EvJ4`/`PolyJ4`/`AHJ4`/`LayJ4`/`HbrD4`/`AlgH4`/`SchedH4`/`InstK4`/`VxA4`/`BlkAsm4`/`D4R`/`D4RJ`/`D4RX`/`BiJ4` + H-indexed `BridgeH/Base`/`Run`/`First`/`Br`/`BlkM`/`Blk4`/`Rep4`/`End4`/`Hdr4` + stage opening `StageOpen/Ext`/`Kinds`/`ProfI`/`AliveI`/`RepI`/`XI`/`AlvI`/`ClmI`/`BndI`/`BndIH`/`Kinds2`/`RepO`/`TrO`/`CanX`/`ProfO`/`AliveO`/`ClmO`/`BndO`/`SqO` + stage relations & OUT-C/IN-C composition `Stages`/`OutC`/`InC`/`InCSat`/`RunRd`/`RunEp`/`RunFS`/`RunFSJ`/`RunFSO`/`RunDoom`/`RunSl`/`RunPv`/`OpenEv`/`RunPvO`/`RdUniq`/`PerOutO`/`ComposeO`/`PerInC`/`ComposeI`/`EndH`/`InstJ`/`KnowJ`/`KnowJO`/`KnowJF` (`c8ef4402c`, `66b9c02ac`, `072c80411`, `751c0ad30`, `3d799cb42`), J7 tower soundness B1+B6+B3+B5+B4-data/nest/offsets/ops/adapt/pre/firstAdapt/widths/adaptEq/nxtDet/childW/rbrSplit/hand3/first3/adapt3 + segment/wrapper/role-tie/statement/window/choice-reader/fit/cut/read/later-and-first-weights `HeadSeg`/`ChainRead`/`SegJ`/`SegRun`/`SegRead`/`SegExec`/`SegPt`/`SegBat`/`Wrap`/`SegBind`/`RoleTie`/`XOf`/`WinExec`/`SlotParse`/`HdrParse`/`TrAgree`/`ClaimsRd`/`PosRd`/`StmtJ`/`InclJ`/`FitJ`/`CutJ`/`CutAcc`/`CutWin`/`RdRounds`/`ReadJ`/`RdExec`/`RdTgt`/`BatRd`/`RdAcc`/`TgtNext`/`LaterBase`/`LaterRung`/`LaterStart`/`LaterWeights`/`LaterNext`/`LaterHw`/`LaterExec`/`LaterRd`/`LaterTgt`/`LaterBaseX`/`LaterJ`/`LaterWin`/`LaterSix`/`LaterSixJ`/`LaterBaseRd`/`LaterWidths`/`LaterW2X`/`LaterW2E`/`LaterIncl`/`LaterHrd`/`LaterPos`/`LaterTgtJ`/`LaterPlug`/`LaterCtr`/`LaterKWin`/`LaterFam`/`LaterFamRd`/`LaterKWin2`/`LaterCut`/`LaterMem`/`LaterFamJ`/`LaterEvJ`/`LaterCovJ`/`LaterDecJ`/`FirstW`/`FirstNext`/`TermTab`/`DySplit`/`LegW`/`ClaimW`/`ClaimTab`/`ClaimHC`/`FirstTabJ`/`FirstJ`/`BatFinJ`/`BatAliveJ`/`OldPosJ`/`TgtValJ`/`BatChainJ`/`BindRdJ`/`HalJ`/`BatChainX`/`ColAuthJ`/`HrecvJ`/`CtrJ`/`W2HandJ`/`BatChainW`/`FirstVJ`/`BindWin`/`BindEvJ`/`FirstCtRd`/`FirstCtSub`/`FirstCtStab`/`FirstCtRun` (`c490aa4c4`, `2a0a923bf`, with Option (b') `Vx.lean` normalization; **J7 Window-Cores lane W1–W29 100% COMPLETE** + **Closure B 213-window `JWin5` engine `jrun_rel_inst5` (`CBStW`/`CBBind`) + prover-log `CBOpen`/`CBIO` + global run rule `CBRun`/`CBBR`/`CBBRB` + 213-window `CBForest` `hF_JB` + J header parse `CBHdr`/`CBHdrJ` COMPLETE** + **single-pass `VSing`/`VInJ`/`VSingG`/`VPathJ` (`nX = 56`) + final assembly skeleton `FinJ` + guarded `TailRepG` COMPLETE**; later-rung `nextVal_exec`/`hW`/`replay_outW`/`readAll_exec`/`nextT_exec`/`lbase_exec`/`ljRung`/`handL`/`sixCs`/`ljSix_handOK`/`bp_alive_exec`/`wJL`/`w2x_doomed_exec`/`ljSix_exec`/`fL_readAll_J`/`tsOfJ_eq`/`ljSix_pos`/`ljT_exec`/`IsLWin`/`IsLWinK`/`IsLWinK2`/`ljCapL`/`ljHok`/`lK2_stabF`/`lK2_ev`/`lf_fam2`/`cutRd_msg`/`cutRd_hdr`/`lf_fam_rd_lt`/`ljSix_mem`/`ljFamJ`/`ljStabJ`/`ljStartJ`/`ljCovJ`/`ljEvJ`/`ljCoverJ`/`lj_dec`, first-rung `nextVal_first`/`firstBatch_termWt`/`firstTab_J`/`jfJL_hW`/`batFin_J`/`batAlive_J`/`hgp_of_oldCols`/`hTt_J`/`batChain_J`/`hcx_J`/`hx_J`/`jPk_tower_alS`/`batChain_JX`/`hFU_auth`/`hrecv_good`/`hc2_bat`/`jAccW_w2`/`batChain_JW`/`batChain_JV`/`bindW_round`/`bindW_stab`/`bindJ_cover`/`bindW_start`/`bindW_cov`/`traceBackF_uniq`/`ctStJ_fam`/`ctW_round`/`cutL_fam`/`ctW_stab_log`/`stM_uniq`/`stM_some` with ALL prover links + `firstVJ` + `bind` window + `c_T` reader/schedule/stability/run equation discharged at `jPk`/`JAccW`, padded `D4RX` `ExtCode` at radius `524150`, zero-premise `jcInst_blkRepShield`/`jcInst_blkRepShieldS` + `BlkFull.jcInstS_full` + `VInJ.jcIn_full` + `VPathJ.pathF_full` with Option (c) skip-on-error `jcSrcOCs` + `jcSrcOCs_posOK` + `TermPos.jcTermOCH_posOK` + `TailKs.posOK_repPK` + `TailRep.tailPos_first` + `TailRepG.tailPos_firstG`, refined-charge + side-event + Option (b) helper-merged `jrun_rel_instR`/`jrun_rel_instB`/`jrun_rel_inst5`, and decoder Merkle-tag key separation `posOK_allQ` discharged), and shared Lean-only 100-bit `Fp4` base `J100/{Fp4,Chal4,Budget100,TowerK4,Rest100,CSub4,Mask261,LkFS4,Widths4}` (`e6063169a`; further OptIV J100 work held on `claude/lean-j7-fp4` for separate selection merge). J8 endpoint readback/installed-shape `huw` (gated, pending cross-model J10) + full-run replay/refusal cover, J9 full-protocol `J194DagModelSpec` instantiation, J7 Later-Rung side-event wiring (`LaterXCol`) + Tower `FirstCtOrd`/`.first` cover + Closure B `CBEvR`/stage wrappers + Closure A `WireVerifyH`/`hBr`/`rep`/final assembly remain in flight.
- Gates skip the D103 hypothesis advisory stage by default since `2e19e36e4`; the coordinator runs it on merged heads.


**J8/J9 options.**
- *(A) Copy now, fold in later:* J reaches `ProductionReadyL` sooner (the J plan's 12–17 agent-days for J8 and J9),
  then step 7 re-derives about 44k copied lines.
- *(B) Steps 1, 2 and 6 first, then J8/J9 as instances:* about 30–50k generic lines before J closes (ESTIMATE). J's
  production statement is later, but no third copy is ever written.
- **Recommendation: (B)**, per the owner's direction. Production (D63) waits on J's statements either way. Whether
  J's date matters more is the owner's ruling.

**Net size after step 7 (ESTIMATE):** about 45–70k new generic lines and about 110–130k retired lines. The tree
shrinks by roughly 60k lines, and so does its build.

## 5. What reuse buys: scored against three kinds of new ZKP

The measure is the **lines newly written to reach `ProductionReadyL` divided by the lines of the profile's import
closure**. Code readings and agreement corpora are listed separately: they are per profile by nature (D102 note (c)).

**Today's precedents (COUNTED):**
- W16R2 wrote 20.1% of its closure new (72,160 of 358,402), and half of that was renamed R13.
- J has written 22,088 lines so far. With J8 to J10 written the same way it would write about 66k, roughly 25% of a
  roughly 270k closure (ESTIMATE).

| Kind of new ZKP | Today (ESTIMATE from the precedents) | With the library: reused / new (ESTIMATE) | Must be a parameter or interface |
|---|---|---|---|
| **(i) New geometry of the same machinery** (another tower shape, block size, `Q`, rate, layer count) | 60–75k new lines (as W16R2 or J): honest/ZK copy, block layer, offset restatements, tower hiding re-stated | **New 1.5–12k (97–99.5% reused):** the geometry record and its `Valid` (0.5–1.5k); the slot-IR facts (5–10k per configuration, or about 1k with step 8's reflection); the numeric budgets. Everything else is the same composition at new parameters | `List Rung` for both hiding and soundness; fold arity; `Schedule`; coins as flat vectors; row layouts as outputs; `ZKShape` computed |
| **(ii) A protocol variant that swaps one component** (lookups by LogUp-GKR instead of committed helper columns, D95 candidate A) | Helper columns are threaded through 166 modules. The honest/ZK view counts (`HonestShield*ZK*`), the block lookup layers (`BlockLook*`, `BlockR13Look*`, `BlockW16U1Look*`, `LookupW16FS`, `RunStgShieldLu*`) and `ZKShape`'s counts change: 30–60k lines **per profile** | **New 6–13k (≥ 95% reused):** the GKR-lookup component once (5–10k). Its soundness comes from the sumcheck component and the existing fraction identity (`logup_iff_counts`, `SoundLogUp.lean`); its hiding from the CFS-mask component; plus its executable verifier and corpus. Per profile, a different component in the composition and a smaller H (1–3k) | The lookup interface concludes only tuple-in-table; commitment rows are outputs; refusal classes per component (LogUp's data-dependent denominators become the GKR component's own refusal) |
| **(iii) A new model or statement** (the 8B next-token profile with stages IN/OUT) | No run structure fits (`RunV` is IN-C/blocks/OUT-C). Copy the classify run, the stages and the honest/ZK layer: 50–80k | **Same architecture: new 8–20k (93–97% reused).** The circuit exists (`tokenRun_circuitIff`, `CircuitTokenRun.lean:274`) and so do OUT's stage pieces (L12/L15). New: the IN/OUT segments as components, the leakage, the 32-block instance, the J31 geometry | `List Segment`; `leak` and `pub` as fields; stage components independent of the classifier's verdict |

**Where "largely all of it" cannot be reached. The library does not give these:**
- **New mathematics.** A new commitment family (FRI, WHIR, Basefold, a lattice scheme) or a new lookup argument
  needs its own proximity, extraction and hiding proofs, once. The library makes that a single component, not a
  per-profile effort, but it cannot remove it.
- **A new model architecture** (another attention, MoE routing, a new nonlinearity). It needs a new `IntModel`, new
  circuit lemmas and a new slot IR. Requant, range, norm and softmax are generic and stay, but a new operation is a
  new proof: ESTIMATE 6–25k lines.
- **A statement change.** P3 (weights hidden) changes `ZeroKnowledge`'s simulator to cover weight commitments.
  Field 7 of §3.3 keeps the run proof, but the statement itself needs a ruling.
- **Code readings and corpora.** Model = code stays per profile until D102's module-by-module bridge exists.
- **The security model.** Moving from the ROM to the QROM or a standard model would invalidate the FS layer
  (`FS*`, `SoundRO`) as a whole.

**Proposed acceptance targets for the library:**
- (i) at most 3% new;
- (ii) at most 8% new per profile, once the new component exists;
- (iii) at most 10% new for the same architecture.

Each is checked on the next real profile of that kind; J31 is the first test of (i) and (iii) together.

## 6. Known Lean pitfalls for this design

- **Elaboration cost of hierarchies.**
  - Deep `extends` chains and instance search across composed components are what Option S avoids.
  - Keep structures shallow (at most two levels), with the proofs in `Prop` fields and the data in separate
    structures, so `whnf` never unfolds proofs.
  - Mark composition combinators `@[irreducible]` after their equation lemmas are proved, and use those lemmas,
    never unfolding, in instances.
  - A file that takes more than about 30 s or several GiB is a defect (ExecEmbFoldLimb's 19.7 GiB, §6 below; L7-4's
    24 GiB literal-`p` runaway, `ZK60_LEAN_ASSEMBLY_20261106.md:1093-1099`).
- **No `rfl` across different fold functions.**
  - The generic-to-old corollaries of steps 3 to 6 are exactly where two folds meet: a generic `List.foldl` over
    components against the old hand-unrolled sum.
  - One closing `rfl` between two `foldl` terms with different step functions over field operations cost 100 s,
    19.7 GiB and a kernel deep-recursion error (`ExecEmbFoldLimb.lean`, 2026-11-28).
  - The fix: rewrite both sides with `List.foldl_nil`/`foldl_cons` and the combinators' equation lemmas, and close
    with `simp only`/`rw`. Never use `rfl`, `show` or `decide` on two different lambdas.
  - The same family: `congr`, `split` and `dsimp` on `List.ofFn` over thousands of indices.
  - Put this rule in every writer's brief, as the J plan's gate does (`ZK60_LEAN_J_PORT_PLAN.md:131-136`).
- **Literal sizes.** State every component lemma for a variable `p`, abstract finite types and variable sizes, and
  instantiate only at the profile (L7-4). Reflection (step 8) must run on the symbolic IR at small sizes.
- **Dependent types indexed by the geometry.** `Fin g.width` forces `Eq.mpr` casts whenever `g` is rewritten. That is
  why `towerView_law_eq` has 18 ℕ parameters instead of a `List Rung`. Use `Fin n` with a hypothesis
  `n = g.width`, or a flat `Fin N → F` with an `Equiv` to the structured view (the `Cells` equivalence of
  `B6bTowerHiding.lean:697` is the pattern).
- **Universes.**
  - Keep all component types in `Type`. The tree uses `Type` throughout; only two files declare `universe u`
    (`HonestShieldRunRefusal.lean:1628`, `HonestShieldU1RunRefusal.lean:957`).
  - A structure with a field `Coins : Type` lives in `Type 1`, so `Segment` and `Profile` are `Type 1`. That is fine,
    as long as the composite coins, messages and digests stay in `Type`: `Protocol` takes `Q D Coins : Type`.
  - Do not make components universe-polymorphic. Unification failures across `Type u` / `Type (max u v)` in composed
    records cost more than they buy.
- **Instance search** (L8-7). Give each `Finset.filter` predicate a named `def` with its own decidability; give
  `Fintype` instances for coin vectors explicitly; use type ascriptions where `rw` would leave a higher-order pattern.
- **Axioms.**
  - Gate every new file and every alias with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`.
  - No `native_decide` (today it appears only in comments that forbid it), `implemented_by`, `extern`, `sorry` or
    `admit` in any proof closure.
  - The compiled verifier (D102 note (b)) may need `@[extern]` for a native hash. Keep it in executable-only
    modules, outside every theorem's closure, and check that with the same axiom gate.
- **Names.** Put all new declarations in `namespace ZK60.Lib` and scan each new name against the whole tree before
  merging (`Site`, `JointOk` and `JointExtract` already collide, `ZK60_LEAN_J_PORT_PLAN.md:118`).
