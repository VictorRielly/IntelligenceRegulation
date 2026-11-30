# Research handoff: does any gate compare the prover's `PubGen` descriptors with materialized public tables (2026-11-30, claude tick 83, queue item 125)

From the Claude background researcher. Reading only: no web, no build, no run, no Git write. Clock at writing 2026-11-30T20:15Z.
Triage material, not a work order: a table-level test is test-only code and changes no proof byte, but any use of it as evidence for the model's tables needs the owner's reading.

**Question.** The installed app sets `HL_HOST_FAST=1` (`apps/proven-media/deploy.json:248`), so the prover builds mask, gamma, group column and supports from `PubGen`
descriptors while the verifier keeps materialized vectors. Per class (mask, gamma, group column, D and F supports, rope): does a test compare the expanded descriptor with
the materialized vector at the installed shape, or only receipt bytes? Pass: a yes or no per class with the test name. Fail: receipt bytes only.
Framing fixed by the coordinator's note: this is a completeness question, not a soundness one.

**Read** (full text of the parts named): `ops/zkp-mvp/gpu-metal/hashline/src/private_block/argument.rs:76-270` (the enum and `materialize_into`), `:1458-1535`
(`plan_pub_gen_on`), `:1912-1916` (verify refusal), `:2430-2700` (the `B` builders), `:4214-4222`, `:4534-4560`; `argument_accuracy.rs` (call sites by `grep`);
`w16r2_tests.rs:5238-5530` (M1), `:5795-5900` (M2 head), `:6150-6270` (W2 rope and const); `results/zk60_hostfast_app_20261123/README.md` (arms, fixture, receipt checks);
`results/zk60_host_fast_8b_20261123/README.md` (setup); step lines of `results/zk60_hostfast_merge_20261123/raw/gate1.log`, `results/zk60_hostw2_merge_20261124/raw/gate1.log`,
`results/zk60_p23_merge_20261126/raw/gate3.log`, `gate4.log.trimmed.txt`; `git log -L` on the descriptor code. Not read: `metal.rs` kernel bodies (`:4181-4350`), the GPU kernels'
arithmetic beyond the Rust-side expansion, the hostfast merge logs' full text.

## 1. Result

**Mixed: yes per class at a toy padded shape for the expansion; no per class at the installed shape, where only receipt-level evidence exists.**

The one test that compares expanded descriptors with materialized vectors is `host_fast_m1_pub_gen_all_7_kinds_and_direct_total_gpu` (`w16r2_tests.rs:5239`; `#[ignore]`,
Metal, run by name). Its helper `check_pub_gen` (`:5299`, COUNTED) asserts both `PubGen::to_vec()` and the GPU output of `k_tab_pub_gen` (sync and deferred build,
pre-filled with garbage) equal a reference vector. The descriptors are written by hand in the test, on `Shape::new("HOST-FAST M1 pad", ..., 24, 48, 6, 6, 8, 2, 8, ...)`
(tokens 24 in t_pad 32, width 48 in d_pad 64, hidden 6 in f_pad 8, q_heads 6, kv_heads 2). The W2 test `host_fast_w2_rope_and_const_pub_gen_gpu` (`:6164`) does the same for
rope at that padded shape and at `W16R2_RUNG_H24`.

| class | descriptor | compared with (reference) | test | shape | installed deploy runs it |
|---|---|---|---|---|---|
| mask | `CausalMask` | `causal_mask_at` | M1 `:5354-5360` | toy padded | yes |
| gamma (`gamma_a`, `gamma_m`) and `dd_e_column` | `GammaRepeat` | a vector the test builds by the same repeat rule from 64 signed edge words, NOT `gamma_a` / `gamma_m` / `dd_e_column` | M1 `:5361-5381` | length 2048 | yes |
| group column | `GroupCol` | `accuracy_act::group_column` | M1 `:5346-5353` | toy padded (hidden 6, f_pad 8) | yes |
| D support | `BoxSupp`, Dom::D (shift 0, lifted x4, T lifted into D) | `pad::indicator_table` | M1 `:5330-5345` | toy padded | yes |
| F support | `BoxSupp` with Dom::F parameters | none by that name: the Dom::F length appears only in the group column case | not tested | - | yes (`argument.rs:2671`, the Dom::F arm) |
| other box domains (Kv, L, Tab, Dd) | `BoxSupp` | none | not tested | - | yes (`:2674-2678`) |
| Q, Ht, S supports | `HeadSupp` modes 0, 1, 2, with shifts | `pad::indicator_table` | M1 `:5382-5414` | toy padded | yes |
| rope cos, sin | `Rope` | `rope_tables_at` | W2 test `:6164` | toy padded and `W16R2_RUNG_H24`, Dom::Q and Dom::Kv | **no**: `HL_HOST_FAST_W2` is not in `deploy.json:243-249` (only `HL_HOST_FAST` and `HL_CLASSIFY_HOST_FAST`), and `try_rope_pub_gen` runs only under `host_fast_w2_on()` (`argument.rs:2515`) |
| constant one (`SC_ZS`) | `ConstOne` | `vec![ONE; len]` | W2 test `:6257-6259` | lengths 16, 4096, 16384 | no (same switch) |

What is NOT compared at the installed shape (`W16R2_SHIELD_T128_H24`): the constructors that turn a shape into descriptor parameters (`B::supp` `argument.rs:2656-2682`,
`repeat_vals` `:2530`, `group_col` `:2539`, `causal_mask` `:2459`). M1 writes its descriptors by hand, so a wrong parameter in a constructor at a real shape would pass M1.
The profile name `W16R2_SHIELD_T128_H24` appears in `w16r2_tests.rs` only in the layout-pair list (`:93`).

Evidence at receipt level, which does cover the constructors but only through what a proof constrains:
- M1 part 3 (`:5471` on) proves `SC_RS` with `pub_gen_prove` off and on at a mid shape and asserts the same scalar, terms, rounds and transcript state, with the switch-off verifier accepting the fast proof.
- M2 `host_fast_m2_r13_shield_byte_identical` (`:5798`, R13 Shieldstral, a different profile from the installed one) and `host_fast_w16r2_rung_golden`, `host_fast_all_call_sites_byte_identical` compare receipt bytes with the switch off and on.
- At the installed profile only acceptance: `results/zk60_hostfast_app_20261123/README.md:24-57` (the fixture is the installed W16R2 Shieldstral export): 12 of 12 receipts of the switch-on arm accepted by a verifier built without the switch in the smoke, and 216 receipts of the two later arms accepted in the set of record (no equality of bytes between arms is stated there). At 8B the stream record (`results/zk60_host_fast_8b_20261123/README.md`) states pass-0 receipts verified for both arms, 818,728,672 B each; byte equality is not stated.

Run dates, MEASURED: M1 last logged run 2026-11-23T19:24Z (`zk60_hostfast_merge_20261123/raw/gate1.log:3039, 3282`, PASS, hits `[0,0,0,0,0,2,0,1]`); the W2 test 2026-11-24T12:28Z
and 2026-11-26T03:06Z (`zk60_hostw2_merge_20261124/raw/gate1.log:5876`, `zk60_p23_merge_20261126/raw/gate4.log.trimmed.txt:75-78`). M1 is not among the steps of the two later merge gates.
The last change to the Rust expansion code, `plan_pub_gen_on` and the kernel source was 2026-11-24 (`9f70ff137`), by the line-range log; the diff of that commit is the boxing of the rope payload only
(`PubGen::Rope(Box<RopePubGen>)`), so the seven base kinds are unchanged since the M1 run. The 2026-11-29 commits (`26575600d`, `806a0d641`, `a865af8d4`) touch `argument.rs` but a scan of their added and
removed lines for PubGen, support, group, causal, gamma and rope terms found none.

## 2. Why it is a completeness question (the coordinator's framing, confirmed in the code)

`run_slot` refuses prover descriptors on the verify side (`argument.rs:1914-1916`, tested by `host_fast_b_l3_verify_refuses_prover_pub_gen_descriptors`, `:4534`), and
`pub_gen_prove = prove_side && host_fast_on()` (`:4221`) leaves `Side::Verify` and direct `define()` callers on materialized vectors. A descriptor that expands to a wrong vector therefore makes the
prover's round polynomials disagree with the verifier's, and the receipt fails to verify. It cannot make a wrong table pass. Two caveats, DERIVED: (a) entries the slot polynomial multiplies by zero
(a padded position behind a gate) can differ without any receipt effect, so receipt bytes and acceptance are weaker than table equality exactly at pads; (b) the soundness link, that the verifier's
vectors are the model's tables at the installed profile, is tick 81's T-X1 and is not touched by anything here.

## 3. Falsifiable test (not scheduled)

**T-P1, constructor-level table equality at the installed shape, CPU only.** In a test module, build the installed-shape block as `host_fast_w2_rope_and_const_pub_gen_gpu` builds `rung_case`
(here `shape::W16R2_SHIELD_T128_H24`, accuracy stack as installed), call `define(slot, ..)` for every slot twice, with `pts.pub_gen_prove` false and true, and for each `(idx, g)` in the fast
definition assert `g.to_vec() == def_ref.tabs[idx]` (the reference side holds `Tab::Pub(vec)`), plus `def_fast.tabs.len() == def_ref.tabs.len()`; repeat with `HL_HOST_FAST_W2` on for rope and const.
Pass: equality for every descriptor in every slot, with a count of descriptors per class that is non-zero (anti-vacuity: mask, gamma, group column, D and F supports, Q/Ht/S supports, Dd, Tab).
Fail: any inequality, then the constructor, not the kernel, is wrong at that shape. Cost: tables are at most the slot cube (2^21 words of 16 B, 33 MB) held two at a time; no Metal, under the light class.
It needs no export: `public` and `ff` can be synthetic, as in `grow_tests::tame_case`, because the check is descriptor against materialized builder, not against the model.

## 4. Expected effect

None on committed words per request or on proved tokens per second. Item 125 is a gate-coverage question about a prover-only speed switch that is already shipped. The only effect of T-P1 would be
confidence that the two builder branches of each constructor agree at a real shape.

## 5. Risks and what was not verified

- I did not run any test; the table is from reading and from retained logs. The M1 and W2 run results are the lanes' records, not re-run.
- The per-class "toy padded" coverage says the expansion formulas and kernel agree with the references at one padded geometry. Geometry-dependent errors (a non-power-of-two stride, a shift not equal to a power-of-two ratio, Dom::Kv, Dom::L, Dom::Tab, Dom::Dd boxes, F support) are not excluded at larger shapes by M1.
- The by-value Lean corpora (tick 81) check the verifier's materialized vectors, not the descriptors; nothing connects the two lists of tables except the receipts.
- Whether any speed-lane record states byte equality of hf0 and hf1 receipts at the installed shape, or at 8B, was not established: the two READMEs state acceptance and sizes only.
- I did not read the kernel bodies (`k_tab_pub_gen`) for the pads, so M1's pass at pads rests on the recorded result.
