#!/usr/bin/env python3
"""Checks that every file:line cited for a class-V row of VERIFIER_SWITCH_SURVEY_20261128.md
contains the stated text, and that the class lists partition the switch names found in
non-test Rust source (list_switches.py, same directory). Standard library only; runs nothing
of the project."""
import os, subprocess, sys
R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))) + "/"
H = R + "ops/zkp-mvp/gpu-metal/hashline/src/"
Z = R + "ops/zkp-mvp/gpu-metal/zkp-core/src/"
F = R + "formal/ZK60Formal/"
C = [
    # HL_A26_MLE
    (H + "private_block/argument.rs", 1842, 'std::env::var("HL_A26_MLE").map(|v| v != "0").unwrap_or(true)'),
    (H + "private_block/argument.rs", 2249, "Side::Verify { slots } =>"),
    (H + "private_block/argument.rs", 2262, "a26_mle_on()"),
    (H + "private_block/argument.rs", 2268, "None => eval_mle_ext(v, &rho)"),
    (F + "ExecBlockVerify.lean", 243, "def tabVal"),
    (F + "ExecBlockVerify.lean", 251, "match evalMleExt v rho with"),
    (F + "ExecMleSplit.lean", 249, "theorem splitEq_evalExt"),
    (F + "ExecMleSplit.lean", 285, "theorem tabValSplit_mapError"),
    (F + "ExecBlockVerifySplit.lean", 190, "theorem blockSlotsSplit_mapError"),
    (Z + "mle.rs", 440, "fn a26_split_eq_evaluation_equals_eval_mle_ext"),
    # HL_A26_PCS_SPARSE
    (Z + "pcs.rs", 1177, 'std::env::var("HL_A26_PCS_SPARSE").map(|v| v != "0").unwrap_or(true)'),
    (Z + "pcs.rs", 1183, "if !a26_pcs_sparse()"),
    (Z + "pcs.rs", 1305, "let supports = a26_supports(&rhos);"),
    (Z + "pcs.rs", 1322, "a26_combine(rho, col, rows, supports[g].as_deref())"),
    (Z + "pcs.rs", 1719, "fn a26_sparse_column_combination_equals_the_full_loop"),
    (H + "private_block/protocol.rs", 4383, "pcs::verify_zk_tagged("),
    (H + "private_block/token_io/classify_run.rs", 981, "pcs::verify_zk_tagged("),
    (F + "ExecOpening.lean", 86, "def dotB"),
    (F + "ExecOpening.lean", 551, "if dotB rho col"),
    (F + "ExecOpeningSparse.lean", 139, "theorem a26Combine_support"),
    (F + "ExecOpeningSparse.lean", 199, "theorem firstBadA26_eq"),
    (F + "ExecOpeningSparse.lean", 220, "theorem colsCheckA26_eq"),
    (F + "ExecOpeningSparse.lean", 263, "theorem pcsVerifyA26_eq"),
    # HL_A26_VERIFY_ONCE
    (H + "private_block/token_io/classify_run.rs", 148, 'map(|v| v == "1").unwrap_or(false)'),
    (H + "private_block/token_io/classify_run.rs", 903, "let once = a26_verify_once_on() && blocks.resident();"),
    (H + "private_block/token_io/classify_run.rs", 952, "if passed[k] != Some("),
    (H + "private_block/token_io/classify_r14_tests.rs", 384, "fn a26_kept_records_prove_verifiable_receipts"),
    (H + "private_block/token_io/classify_r14_tests.rs", 446, "A26_VERIFY_ONCE_TEST.store(on, Relaxed);"),
    (F + "ProtocolClassify.lean", 405, "preB : Hdr"),
    (F + "ProtocolClassify.lean", 270, "check : St"),
    # verifier path to the weight folds
    (H + "private_block/token_io/classify_run.rs", 970, "protocol::verify_core("),
    (H + "private_block/protocol.rs", 4361, "let mut side = Side::Verify { slots: v.slots };"),
    (H + "private_block/protocol.rs", 4363, "let acc = argument(&mut side, &ctx, tr, ph)?;"),
    (H + "private_block/argument.rs", 4031, "argument_with(side, ctx, tr, ph, None)"),
    (H + "private_block/argument.rs", 4111, "pts.prove_side = prove_side;"),
    (H + "private_block/argument.rs", 4156, "let mut def = define(slot, ctx, &mut pts, tr)?;"),
    (H + "private_block/argument.rs", 3244, "fold_rows_i8(w,outer,inner,&weights)"),
    (H + "private_block/argument.rs", 3249, "fold_checked(w,outer,inner,Axis::Rows"),
    (H + "private_block/argument.rs", 3385, "fold_cols_i8(w,rows,cols,&weights)"),
    (H + "private_block/argument.rs", 3390, "fold_checked(w,rows,cols,Axis::Columns"),
    (H + "private_block/accuracy_fold.rs", 1150, "return fold_with_mode(matrix, rows, cols, axis, coefficients, eq, false);"),
    (H + "private_block/accuracy_fold.rs", 1082, "Axis::Rows => fold_rows_i8(matrix, rows, cols, &weighted),"),
    (H + "private_block/accuracy_fold.rs", 1083, "Axis::Columns => fold_cols_i8(matrix, rows, cols, &weighted),"),
    (H + "mle.rs", 2, "pub use zkp_core::mle::*;"),
    # HL_FSP_ROW_FOLD / HL_FSP_COL_FOLD
    (Z + "mle.rs", 160, "if deferred_rows() {"),
    (Z + "mle.rs", 231, 'std::env::var("HL_FSP_ROW_FOLD").map(|v| v != "0").unwrap_or(true)'),
    (Z + "mle.rs", 185, "if deferred_cols() {"),
    (Z + "mle.rs", 286, 'std::env::var("HL_FSP_COL_FOLD").map(|v| v != "0").unwrap_or(true)'),
    (Z + "mle.rs", 380, "fn m8_deferred_column_fold_equals_the_field_fold"),
    (Z + "mle.rs", 514, "fn deferred_integer_rows_match_base_field_at_signed_and_field_edges"),
    (F + "BlockHostPub.lean", 113, "def foldTab"),
    (F + "BlockR13HostPub.lean", 62, "foldTab c.sh.ld (nH c + c.sh.ldh) (fun w y => B.Wq w (splitHQ c y))"),
    (F + "BlockR13HostBase.lean", 664, "structure PubR"),
    (F + "BlockR13HostBase.lean", 673, "wq : "),
    (F + "BlockR13HostBase.lean", 700, "wd : "),
    (F + "BlockR13HostExportCheck.lean", 28, "pubsRFast_eq"),
    # HL_A26_EMB
    (H + "private_block/token_io/classify_run.rs", 935, "super::stage_in_c::verify("),
    (H + "private_block/token_io/stage_in_c.rs", 449, "challenges(tr, cp, tables);"),
    (H + "private_block/token_io/stage_in_c.rs", 260, "let ef = tables.emb_fold(&r_emb);"),
    (H + "private_block/token_io/classify.rs", 488, 'std::env::var("HL_A26_EMB").map(|v| v != "0").unwrap_or(true)'),
    (H + "private_block/token_io/classify.rs", 905, "if a26_emb_on() && self.d < 1 << 16 && e.len() >= self.d {"),
    (H + "private_block/token_io/classify_serve_tests.rs", 318, "fn a26_the_split_limb_embedding_fold_equals_the_field_fold"),
    (F + "StageVerifyExecInC.lean", 43, "embFold : List Fp2 → List Fp2"),
    (F + "RunStgShieldEmbFold.lean", 7, "**`embFoldL P r`**"),
    # HL_A21_B3PAR
    (H + "private_block/token_io/classify_run.rs", 908, "stage_block_is_the_statements(st, k, &blk, true)?;"),
    (H + "private_block/token_io/classify_run.rs", 82, "if cs6 && blk.digest() != st.block_digests[k]"),
    (H + "private_block.rs", 975, "if a21_b3par() {"),
    (H + "private_block.rs", 1071, '"HL_A21_B3PAR", 1) != 0'),
    (H + "private_block/trained_statement.rs", 531, "parse::<usize>().ok()).unwrap_or(default)"),
    (H + "private_block/run_fork_tests.rs", 5559, "fn a21_block_digests_are_the_same_by_blake3s_tree_and_by_the_one_pass"),
    (F + "HonestShieldHooks.lean", 82, "def shdPreB"),
    # HL_A30_B3PAR
    (H + "private_block/token_io/classify_run.rs", 889, "st.check_tables(tables)?;"),
    (H + "private_block/token_io/classify.rs", 1594, "t.tables().emb_digest() != self.cp.emb_digest"),
    (H + "private_block/token_io/classify.rs", 854, "if crate::private_block::a30_b3par() {"),
    (H + "private_block/token_io/classify.rs", 874, "if crate::private_block::a30_b3par() {"),
    (H + "private_block.rs", 1077, '"HL_A30_B3PAR", 1) != 0'),
    (H + "private_block/token_io/classify_w16r2_tests.rs", 381, "fn a30_table_and_block_digests_are_identical_with_switch_on_and_off"),
    (F + "HonestShieldHooks.lean", 77, "h.embDigest ≠ reg.embDigest"),
    # HL_A21_SHA
    (H + "private_block/mvp_driver.rs", 1111, "fn verify_inner"),
    (H + "private_block/mvp_driver.rs", 1117, "run_sink::digest_hex(&bytes)"),
    (H + "private_block/run.rs", 1686, "run_sink::digest_hex(&bytes)"),
    (H + "private_block/run_sink.rs", 55, "if a21_sha::on() {"),
    (H + "private_block/run_sink.rs", 97, "const A21_SHA_DEFAULT: usize = 1;"),
    (H + "private_block/run_sink.rs", 102, '"HL_A21_SHA", A21_SHA_DEFAULT) != 0'),
    (H + "private_block/run_fork_tests.rs", 5437, "fn a21_sha256_is_sha2s_on_the_nist_vectors"),
    # HL_TRANSCRIPT_PAR
    (H + "private_block/argument.rs", 2254, 'tr.absorb_fp2(b"pb-scalar", &[sp.scalar]);'),
    (Z + "transcript.rs", 63, "if data.len() >= ABSORB_PAR_MIN && absorb_par_on() {"),
    (Z + "transcript.rs", 103, "if vals.len() * 16 >= ABSORB_PAR_MIN && absorb_par_on() {"),
    (Z + "transcript.rs", 219, 'std::env::var("HL_TRANSCRIPT_PAR").map(|v| v == "1").unwrap_or(false)'),
    (Z + "transcript.rs", 358, "fn a14_the_parallel_absorb_equals_the_serial_digest"),
    # HL_FOLD / HL_NO_FOLD / HL_GPU
    (H + "attention.rs", 3297, "pub fn verify_attn_open_a("),
    (H + "attention.rs", 3305, "collapse_a(&mut cc2, lay, None, &mut store, &mut cursor, tr)?;"),
    (H + "attention.rs", 3134, 'if std::env::var("HL_NO_FOLD").ok().as_deref() == Some("1") {'),
    (H + "attention.rs", 3139, "for (base, log) in collapse_plan(lay) {"),
    (H + "attention.rs", 3103, 'let mode = std::env::var("HL_FOLD").unwrap_or_default();'),
    (H + "public_block_receipt.rs", 286, "pub fn verify_public_receipt("),
    (H + "public_block_receipt.rs", 291, "runtime_policy()?;"),
    (H + "public_block_receipt.rs", 167, '["HL_FOLD", "HL_NO_FOLD", "HL_GPU"]'),
    (H + "gpu/metal.rs", 324, 'if !std::env::var("HL_GPU").map(|v| v == "1").unwrap_or(false) {'),
    (H + "private_block/argument.rs", 4129, "let metal_on = prove_side && crate::gpu::enabled();"),
]
V = ["HL_A26_MLE", "HL_A26_PCS_SPARSE", "HL_A26_VERIFY_ONCE", "HL_FSP_ROW_FOLD", "HL_FSP_COL_FOLD", "HL_A26_EMB",
     "HL_A21_B3PAR", "HL_A30_B3PAR", "HL_A21_SHA", "HL_TRANSCRIPT_PAR", "HL_FOLD", "HL_NO_FOLD", "HL_GPU"]
T = ["HL_A27_GPU_TRACE", "HL_ATTN_CLAIMS", "HL_BENCH_CLAIMS", "HL_BENCH_LOGN", "HL_BENCH_Q", "HL_BENCH_RATE",
     "HL_BENCH_REPS", "HL_BENCH_ROWS", "HL_CONV_VERBOSE", "HL_FSP4_TIMING", "HL_GPU_BENCH_H2D", "HL_GPU_BENCH_REENC",
     "HL_GPU_VERBOSE", "HL_METAL_DUMP", "HL_METAL_TIMING", "HL_PB_TIMING", "HL_TABLE_KIND_TIMING", "HL_TIMING",
     "HL_WCACHE_VERBOSE", "HL_OWNER_PRIVATE_DIR", "HL_EXPORT_DIR"]
U = ["HL_TEST_FFN_IO_OBSERVATIONS", "HL_TEST_FFN_OBSERVATIONS", "HL_TEST_FFN_REPAIRED_OBSERVATIONS",
     "HL_TEST_NATIVE_CAPTURES", "HL_TEST_NATIVE_COMPARE", "HL_TEST_NATIVE_EXPECTED", "HL_TEST_NATIVE_RECEIPT",
     "HL_TEST_SOURCE_COMMIT"]
n = bad = 0
cache = {}
for path, line, text in C:
    n += 1
    if path not in cache:
        cache[path] = open(path, encoding="utf-8", errors="replace").read().split("\n")
    got = cache[path][line - 1] if line <= len(cache[path]) else ""
    if text not in got:
        bad += 1
        print("FAIL", path.replace(R, ""), line, repr(text), "| line is:", got.strip()[:120])
here = os.path.dirname(os.path.abspath(__file__))
names = set(subprocess.run([sys.executable, os.path.join(here, "VERIFIER_SWITCH_SURVEY_20261128_list_switches.py"), "names"], capture_output=True, text=True).stdout.split())
n += 1
classed = V + T + U
if len(set(classed)) != len(classed) or not set(classed) <= names:
    bad += 1
    print("FAIL class lists overlap or name a switch not found:", sorted(set(classed) - names))
P = names - set(classed)
print(f"names {len(names)}: V {len(V)}, P {len(P)}, T {len(T)}, U {len(U)}")
print(f"{n} checks, {bad} failed")
