//! Read-only deterministic JSON exporter for the deployed Profile J (v2 / v1)
//! classifier statement and configuration, feeding `scripts/zk60_gen_j_consts.py`
//! and `JPrivacy/JDeployedConstsJ.lean`.
//!
//! Strictly read-only: performs zero proving, changes no protocol behavior,
//! adds no new hash call sites or profile string literals under `src/private_block/`
//! (all keys and statement digests are derived through existing helpers in `wide`
//! and `private_block`), and writes only canonical protocol constants and hex byte
//! strings (no local filesystem paths).

use super::*;
use super::super::super::accuracy_precision::Stack;
use super::super::super::joint_boundary::{self, JointConfig};
use super::super::super::protocol;
use super::super::super::trained_block::{flag, flags, js, need, refuse_prover_private_entries, stack_context};
use super::super::{stage_in_c, stage_out_c, Dim, MASK_PATH};
use astra_column_multiproof::wide::JointWire;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use zk60_b6b_opening_dev::row_fold::native::{tower_keys_for_rule, JOINT_OPENING, OPENING_PROFILE};
use zkp_core::hashtag::{HashTag, LeafRule};

fn hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn leaf_rule_name(rule: LeafRule) -> &'static str {
    match rule {
        LeafRule::TwoStep => "TwoStep",
        LeafRule::SaltedColumn => "SaltedColumn",
    }
}

fn format_tag_json(profile_str: &str, role_str: Option<&str>, tag: &HashTag, indent: &str) -> Result<String, String> {
    let tk = tag.transcript_key().ok_or_else(|| format!("tag {profile_str} is unkeyed (missing transcript key)"))?;
    let ck = tag.column_key().ok_or_else(|| format!("tag {profile_str} is unkeyed (missing column key)"))?;
    let lk = tag.leaf_key().ok_or_else(|| format!("tag {profile_str} is unkeyed (missing leaf key)"))?;
    let nk = tag.node_key().ok_or_else(|| format!("tag {profile_str} is unkeyed (missing node key)"))?;
    let leaf_ne_node = lk != nk;
    let mut out = String::new();
    out.push_str("{\n");
    if let Some(role) = role_str {
        let _ = writeln!(out, "{indent}  \"role_str\": {},", js(role));
    }
    let _ = writeln!(out, "{indent}  \"profile_str\": {},", js(profile_str));
    let _ = writeln!(out, "{indent}  \"leaf_rule\": {},", js(leaf_rule_name(tag.leaf_rule())));
    let _ = writeln!(out, "{indent}  \"keyed\": true,");
    let _ = writeln!(out, "{indent}  \"leaf_ne_node\": {leaf_ne_node},");
    let _ = writeln!(out, "{indent}  \"transcript_key_hex\": {},", js(&hex_bytes(tk)));
    let _ = writeln!(out, "{indent}  \"column_key_hex\": {},", js(&hex_bytes(ck)));
    let _ = writeln!(out, "{indent}  \"leaf_key_hex\": {},", js(&hex_bytes(lk)));
    let _ = writeln!(out, "{indent}  \"node_key_hex\": {}", js(&hex_bytes(nk)));
    let _ = write!(out, "{indent}}}");
    Ok(out)
}

fn export_inner(f: &[(String, String)]) -> Result<(), String> {
    let profile_ver = need(f, "--profile")?;
    let is_v2 = match profile_ver {
        "v2" => true,
        "v1" => false,
        other => return Err(format!("--profile must be 'v1' or 'v2', got {other:?}")),
    };
    let export_dir = PathBuf::from(need(f, "--export")?);
    refuse_prover_private_entries(&export_dir)?;
    let tables_dir = match flag(f, "--tables") {
        Some(t) => PathBuf::from(t),
        None => export_dir.join("token_io"),
    };
    let policy_id = flag(f, "--policy").unwrap_or("shieldstral-1.0-3b-moderate-sexual/1");
    let label = flag(f, "--label").unwrap_or(CLASSIFY_LABELS[0]);
    if !CLASSIFY_LABELS.contains(&label) {
        return Err(format!("unknown --label {label:?}"));
    }
    let min_bits: u32 = flag(f, "--min-bits")
        .unwrap_or("95")
        .parse()
        .map_err(|_| "--min-bits must be an unsigned integer".to_string())?;
    let out_path = flag(f, "--out");

    let p = if is_v2 {
        w16r2::load_export_joint_v2(&export_dir)?
    } else {
        w16r2::load_export_joint(&export_dir)?
    };
    let sh = &p.sh;
    let policy = policy_by_id(policy_id)?;
    let tables = super::super::classify_tied::load_tied_classifier_tables(&p, &export_dir, &tables_dir, &policy)?;
    let ctx = stack_context(&p.ex.variant, &p.layers, label)?;

    let full_chunk = sh
        .tokens
        .checked_sub(policy.prefix.len() + policy.suffix.len())
        .filter(|n| *n > 0)
        .ok_or("policy template leaves no content positions")?;
    let content_len: usize = match flag(f, "--content-len") {
        Some(v) => v.parse().map_err(|_| "--content-len must be an unsigned integer".to_string())?,
        None => full_chunk,
    };
    let whole_len: usize = match flag(f, "--whole-len") {
        Some(v) => v.parse().map_err(|_| "--whole-len must be an unsigned integer".to_string())?,
        None => content_len,
    };
    let chunk_index: usize = flag(f, "--chunk")
        .unwrap_or("0")
        .parse()
        .map_err(|_| "--chunk must be an unsigned integer".to_string())?;

    // Header words (`ClsHdrW`) exclude `in_root` and `verdict`; use deterministic zeros
    // for constructing the `ClassifyRunStatement` and sample binding digest.
    let zero_in_root: Digest = [0u8; 32];
    let sample_verdict: u8 = 0;
    let st = ClassifyRunStatement::new_chunk(
        RunShape::new(sh.clone(), p.layers.len(), p.profile)?,
        ctx,
        p.digests.clone(),
        &p.model,
        &tables,
        &policy,
        content_len,
        Tier::R1_MVP,
        zero_in_root,
        sample_verdict,
        whole_len,
        chunk_index,
    )?;

    let stage_tag = sh.hash_tag();
    let leaf_rule = stage_tag.leaf_rule();
    let expected_rule = if is_v2 { LeafRule::SaltedColumn } else { LeafRule::TwoStep };
    if leaf_rule != expected_rule {
        return Err(format!(
            "loaded profile {} has leaf rule {:?}, expected {:?}",
            sh.profile, leaf_rule, expected_rule
        ));
    }

    // ---- Run profile and header (`ClsHdrW`)
    let domain_str = st.profile();
    let domain_bytes = domain_str.as_bytes();
    let domain_len = domain_bytes.len();
    let shape_words = st.shape_words();
    let shape_bytes = st.shape_bytes();
    let in_dig = st.in_spec.digest();
    let pub_st = st.public_statement();
    let params_str = st.parameter_line()?;
    let params_bytes = params_str.as_bytes();
    let calib = st.calibration();
    let sched = st.schedule_digest()?;
    let chunk_ref = st.chunk();
    let chunk_bytes = chunk_ref.bytes();
    let header_fits_lhs = 64 + (shape_bytes.len() + params_bytes.len() + chunk_bytes.len() + 84);
    let lq_min: usize = 1 << 20;
    let header_fits = header_fits_lhs <= lq_min;
    // Lean `startMsg domain = ascii "hashline-zk/start/v1" ++ ...` (20 + 2 + domain_len)
    let start_msg_len = 22 + domain_len;

    // ---- Keys and tags
    let run_key = stage_tag
        .transcript_key()
        .ok_or("stage tag is unkeyed; expected keyed run transcript key")?;
    let (block_open_tag, joint_open_tag, role_tags) = tower_keys_for_rule(leaf_rule);
    let block_key = block_open_tag
        .transcript_key()
        .ok_or("block opening profile tag is unkeyed")?;
    let joint_key = joint_open_tag
        .transcript_key()
        .ok_or("joint opening profile tag is unkeyed")?;

    // ---- Boundary row indices (Lean expects 32/34/32/34)
    let b0 = st.boundary_spec(0)?;
    let b_last = st.boundary_spec(st.l())?;
    let in_row = b0.mask_row(0)?;
    let out_row = b_last.mask_row(1)?;
    let io_in = b0.mask_row(1)?;
    let io_out = st.boundary_spec(1)?.mask_row(0)?;
    let mut all_io_rows_consistent = true;
    for k in 0..st.l() {
        let bk = st.boundary_spec(k)?;
        let bk1 = st.boundary_spec(k + 1)?;
        if bk.mask_row(1)? != io_in || bk1.mask_row(0)? != io_out {
            all_io_rows_consistent = false;
        }
    }
    let row_pattern_32_34_ok =
        all_io_rows_consistent && in_row == 32 && io_in == 34 && io_out == 32 && out_row == 34;

    // ---- Joint boundary config, tower, wire, and statementDigest
    let joint_cfg = JointConfig::SHIELD_3B.with_leaf_rule(leaf_rule);
    let tower_res = joint_boundary::installed_tower_for(joint_cfg);
    let tower_ok = tower_res.is_ok();
    let wire_ok = match &tower_res {
        Ok(tower) => JointWire::new(tower).is_ok(),
        Err(_) => false,
    };
    let tr_sample = st.transcript()?;
    let cfg_key_present = tr_sample.fs_key().is_some();
    let sample_binding = tr_sample.state();
    let scale_i32 = b0.scale();
    let zero_binding_stmt_digest = joint_boundary::statement_digest(joint_cfg, &[0u8; 32], scale_i32);
    let sample_binding_stmt_digest = joint_boundary::statement_digest(joint_cfg, &sample_binding, scale_i32);

    // ---- R0: actually load all 26 blocks and run stage_block_is_the_statements + block_layout + stage_shape
    let mut block_loader = ExportTokenBlocks::new(&p);
    let mut block_entries: Vec<(usize, u32, Digest, bool, bool, bool, bool, Option<u32>)> =
        Vec::with_capacity(st.l());
    for k in 0..st.l() {
        let layer_idx = p.layers[k];
        let digest = st.block_digests[k];
        let loaded_blk = block_loader.block(k);
        let (loaded, stage_ok) = match loaded_blk {
            Ok(blk) => {
                let s_ok = stage_block_is_the_statements(&st, k, &blk, true).is_ok();
                (true, s_ok)
            }
            Err(_) => (false, false),
        };
        let layout_ok = st.block_layout(k).is_ok() && st.stage_shape(k).is_ok();
        let passed = false; // standalone verifier (`ExportTokenBlocks` is non-resident)
        let gate_shift = st.stage_gate(k);
        block_entries.push((k, layer_idx, digest, loaded, passed, stage_ok, layout_ok, gate_shift));
    }
    let all_blocks_loaded = block_entries.iter().all(|e| e.3);
    let all_blocks_stage_ok = block_entries.iter().all(|e| e.5);
    let all_blocks_layout_ok = block_entries.iter().all(|e| e.6);
    let legacy_stack = sh.accuracy_stack() == Stack::Legacy;
    let stack_name = format!("{:?}", sh.accuracy_stack());
    let input_layout_ok = st.boundary_spec(0).is_ok();
    let output_layout_ok = st.boundary_spec(st.l()).is_ok();

    // ---- Entry flags (`EntryFlags`)
    let rulings_built = rulings_are_built().is_ok();
    let tier_ok = st.cp.tier.check().is_ok();
    let floor_bits = st.whole_run().floor_bits;
    let min_bits_floor = super::super::classify_tied::min_bits_floor(st.profile());
    let block_count = st.l();
    let fits_ntt = protocol::fits_the_ntt_tables(sh).is_ok();
    let ntt_log = st.ntt_log();
    let tables_ok = st.check_tables(&tables).is_ok();
    let is_joint = st.is_joint();
    let entry_flags_all_ok = rulings_built
        && tier_ok
        && min_bits <= floor_bits
        && min_bits_floor <= floor_bits
        && block_count == joint_boundary::BLOCKS
        && fits_ntt
        && tables_ok
        && !legacy_stack
        && is_joint;

    // ---- IN-C / OUT-C layouts, input endpoint geometry, decoder params, and IN-C op count
    let in_lay = stage_in_c::layout(sh, &st.cp);
    let out_lay = stage_out_c::layout(sh, &st.cp);
    let ep_params = st.in_spec.params();
    let ep_log_cols = ep_params.log_cols as usize;
    let ep_message_cols = ep_params.cols();
    let ep_inv_rate = ep_params.inv_rate;
    let ep_encoded_cols = ep_params.enc_cols();
    let ep_checked_cols = ep_params.num_col_checks;
    let ep_merkle_depth = ep_encoded_cols.trailing_zeros() as usize;
    let ep_data_rows = st.in_spec.data_rows();
    let ep_commitment_rows = st.in_spec.commitment_rows();

    let stg_dim = Dim::of(&in_lay.params);
    let ep_dim = Dim::of(&ep_params);
    let joint_in_geom = st.joint_in_geom(&in_lay);
    let joint_in_wire_limit_bytes = joint_in_geom.joint_limit(None)?;

    let leaf_q_active: usize = match leaf_rule {
        LeafRule::TwoStep => 2,
        LeafRule::SaltedColumn => 1,
    };
    let dec_groups: [(&str, usize, usize, usize); 4] = [
        ("M", in_lay.m_rows(), joint_in_geom.mask_checks(), MASK_PATH),
        ("A", in_lay.a_rows, stg_dim.checks, stg_dim.path),
        ("H", in_lay.h_rows, stg_dim.checks, stg_dim.path),
        ("X", ep_commitment_rows, ep_dim.checks, ep_dim.path),
    ];
    let dec_queries_v1: usize = dec_groups.iter().map(|(_, _, c, d)| (2 + d) * c).sum();
    let dec_queries_v2: usize = dec_groups.iter().map(|(_, _, c, d)| (1 + d) * c).sum();
    let dec_queries_active: usize = dec_groups.iter().map(|(_, _, c, d)| (leaf_q_active + d) * c).sum();

    // IN-C transcript operation count derived from `stage_in_c::verify_joint`,
    // `stage_in_c::define`, `run_stage_slot_inner`, `mask_verify_tagged`, and `pcs::verify_zk_tagged`:
    //   pre_header_ops: pb-run-stage (1) + pb-run-block (1) + absorb_root(A) (3)
    //     + absorb(M) (1) + challenges(beta, gamma, alpha, r_emb[clog2(d_pad)]) (3 + r_emb_bits)
    //     + absorb_root(H) (3)  [no B_in root in joint mode]
    let r_emb_bits = clog2(st.cp.d_pad);
    let pre_header_ops = 1 + 1 + 3 + 1 + (3 + r_emb_bits) + 3;
    // Per-slot define draws (`stage_in_c.rs:174-236`):
    //   slot 0 (SIC_IO):  tau[clog2(in_ep_words)]
    //   slot 1 (SIC_QZC): tau[ti_log] + mu[4] + zeta[1]
    //   slot 2 (SIC_TZC): tau[voc_log] + mu[2] + zeta[1]
    //   slot 3 (SIC_ZS):  0
    let define_draws = [
        clog2(st.cp.in_ep_words()),
        st.cp.ti_log() + 4 + 1,
        st.cp.voc_log() + 2 + 1,
        0usize,
    ];
    if in_lay.sched.slots.len() != define_draws.len() {
        return Err(format!(
            "unexpected IN-C slot count: {} != {}",
            in_lay.sched.slots.len(),
            define_draws.len()
        ));
    }
    let mut per_slot_ops: Vec<usize> = Vec::with_capacity(define_draws.len());
    for (sp, &d_draws) in in_lay.sched.slots.iter().zip(define_draws.iter()) {
        // Each slot: define draws + pb-slot (1) + c (1) + pb-scalar (1)
        // + 2*(main + ext) round absorbs/challenges + pb-term (1)
        per_slot_ops.push(d_draws + 4 + 2 * (sp.main + sp.ext));
    }
    let slots_ops: usize = per_slot_ops.iter().sum();
    let pre_ops = pre_header_ops + slots_ops;
    let mask_idx_squeezes = crate::zk::MASK_Q.div_ceil(4);
    let mask_ops = 1 + 1 + (2 * in_lay.sched.slots.len() + 2) + 1 + mask_idx_squeezes;
    let a_idx_squeezes = stg_dim.checks.div_ceil(4);
    let a_ops = (in_lay.a_rows + stage_in_c::A_GROUPS) + stage_in_c::A_GROUPS + 1 + a_idx_squeezes;
    let h_idx_squeezes = stg_dim.checks.div_ceil(4);
    let h_ops = (in_lay.h_rows + stage_in_c::H_GROUPS) + stage_in_c::H_GROUPS + 1 + h_idx_squeezes;
    let ep_groups = 1usize;
    let ep_idx_squeezes = ep_dim.checks.div_ceil(4);
    let ep_ops = (ep_commitment_rows + ep_groups) + ep_groups + 1 + ep_idx_squeezes;
    let in_c_total_ops = pre_ops + mask_ops + a_ops + h_ops + ep_ops;
    let far_replay_total_ops = 1 + 8 + 2 + in_c_total_ops;

    // ---- Render deterministic JSON (no local paths)
    let cli_switch = if is_v2 {
        w16r2::DEV_W16B6J_V2_SWITCH
    } else {
        w16r2::DEV_W16B6J_SWITCH
    };
    let mut j = String::with_capacity(32 * 1024);
    j.push_str("{\n");
    let _ = writeln!(j, "  \"schema\": \"zk60-j-config-export/1\",");
    let _ = writeln!(j, "  \"profile_version\": {},", js(profile_ver));
    let _ = writeln!(j, "  \"cli_switch\": {},", js(cli_switch));
    let _ = writeln!(j, "  \"leaf_rule\": {},", js(leaf_rule_name(leaf_rule)));
    let _ = writeln!(j, "  \"run_profile\": {},", js(domain_str));
    let _ = writeln!(j, "  \"block_profile\": {},", js(sh.profile));
    let _ = writeln!(j, "  \"policy_id\": {},", js(&st.cp.policy.id));
    let _ = writeln!(j, "  \"context_label\": {},", js(label));
    let _ = writeln!(j, "  \"export_variant\": {},", js(&p.ex.variant));
    let _ = writeln!(j, "  \"export_profile_sha256_hex\": {},", js(&hex_bytes(&tables.profile_sha256())));
    let _ = writeln!(j, "  \"trained_statement_identity_hex\": {},", js(&hex_bytes(&st.model_identity())));
    let _ = writeln!(j, "  \"context_hex\": {},", js(&hex_bytes(&st.context())));

    // run_profile_and_header
    j.push_str("  \"run_profile_and_header\": {\n");
    let _ = writeln!(j, "    \"domain_ascii\": {},", js(domain_str));
    let _ = writeln!(j, "    \"domain_hex\": {},", js(&hex_bytes(domain_bytes)));
    let _ = writeln!(j, "    \"domain_len\": {domain_len},");
    let _ = writeln!(j, "    \"domain_len_ne_35\": {},", domain_len != 35);
    j.push_str("    \"header_words\": {\n");
    let _ = writeln!(j, "      \"shape_hex\": {},", js(&hex_bytes(&shape_bytes)));
    let _ = writeln!(j, "      \"shape_len\": {},", shape_bytes.len());
    let shape_list: Vec<String> = shape_words.iter().map(|w| w.to_string()).collect();
    let _ = writeln!(j, "      \"shape_words_u64\": [{}],", shape_list.join(", "));
    let _ = writeln!(j, "      \"in_dig_hex\": {},", js(&hex_bytes(&in_dig)));
    let _ = writeln!(j, "      \"pub_st_hex\": {},", js(&hex_bytes(&pub_st)));
    let _ = writeln!(j, "      \"params_ascii\": {},", js(&params_str));
    let _ = writeln!(j, "      \"params_hex\": {},", js(&hex_bytes(params_bytes)));
    let _ = writeln!(j, "      \"params_len\": {},", params_bytes.len());
    let _ = writeln!(j, "      \"calib_hex\": {},", js(&hex_bytes(&calib)));
    let _ = writeln!(j, "      \"sched_hex\": {},", js(&hex_bytes(&sched)));
    let _ = writeln!(j, "      \"chunk_hex\": {},", js(&hex_bytes(&chunk_bytes)));
    let _ = writeln!(j, "      \"chunk_len\": {},", chunk_bytes.len());
    let _ = writeln!(
        j,
        "      \"chunk_fields\": {{\"index\": {}, \"count\": {}, \"a\": {}, \"b\": {}, \"total\": {}, \"size\": {}, \"overlap\": {}}}",
        chunk_ref.index, chunk_ref.count, chunk_ref.a, chunk_ref.b, chunk_ref.total, chunk_ref.size, chunk_ref.overlap
    );
    j.push_str("    },\n");
    j.push_str("    \"header_fits\": {\n");
    let _ = writeln!(j, "      \"lhs\": {header_fits_lhs},");
    let _ = writeln!(j, "      \"lq_min\": {lq_min},");
    let _ = writeln!(j, "      \"fits\": {header_fits},");
    let _ = writeln!(j, "      \"start_msg_len\": {start_msg_len}");
    j.push_str("    }\n");
    j.push_str("  },\n");

    // p0
    j.push_str("  \"p0\": {\n");
    let _ = writeln!(j, "    \"embedding_digest_hex\": {},", js(&hex_bytes(&st.cp.emb_digest)));
    let _ = writeln!(j, "    \"weights_digest_hex\": {},", js(&hex_bytes(&st.cp.w_digest)));
    j.push_str("    \"embedding_fold\": {\n");
    let _ = writeln!(j, "      \"vocab_size_v\": {},", st.cp.v);
    let _ = writeln!(j, "      \"d\": {},", st.cp.d);
    let _ = writeln!(j, "      \"d_pad\": {},", st.cp.d_pad);
    let _ = writeln!(j, "      \"r_emb_bits\": {r_emb_bits},");
    let _ = writeln!(j, "      \"bos\": {},", st.cp.bos);
    let _ = writeln!(j, "      \"verdict_row\": {},", st.cp.verdict_row());
    let _ = writeln!(
        j,
        "      \"final_norm\": {{\"g0\": {}, \"cn\": {}, \"tn\": {}, \"ceps\": {}}},",
        st.cp.norm.g0, st.cp.norm.cn, st.cp.norm.tn, st.cp.norm.ceps
    );
    let _ = writeln!(j, "      \"margin_threshold_c\": {},", st.cp.policy.c);
    let _ = writeln!(j, "      \"yes_id\": {},", st.cp.policy.yes);
    let _ = writeln!(j, "      \"no_id\": {},", st.cp.policy.no);
    let _ = writeln!(j, "      \"pad_id\": {},", st.cp.policy.pad);
    let _ = writeln!(j, "      \"num_special\": {},", st.cp.policy.num_special);
    let _ = writeln!(j, "      \"template_prefix_len\": {},", st.cp.policy.prefix.len());
    let _ = writeln!(j, "      \"template_suffix_len\": {}", st.cp.policy.suffix.len());
    j.push_str("    },\n");
    let _ = writeln!(j, "    \"in_row\": {in_row},");
    let _ = writeln!(j, "    \"out_row\": {out_row},");
    let _ = writeln!(j, "    \"io_in\": {io_in},");
    let _ = writeln!(j, "    \"io_out\": {io_out},");
    let _ = writeln!(j, "    \"row_pattern_32_34_ok\": {row_pattern_32_34_ok},");
    j.push_str("    \"check_opening\": {\n");
    let _ = writeln!(j, "      \"stage_in_c_a_groups\": {},", stage_in_c::A_GROUPS);
    let _ = writeln!(j, "      \"stage_in_c_h_groups\": {},", stage_in_c::H_GROUPS);
    let _ = writeln!(j, "      \"stage_in_c_a_rows\": {},", in_lay.a_rows);
    let _ = writeln!(j, "      \"stage_in_c_h_rows\": {},", in_lay.h_rows);
    let _ = writeln!(j, "      \"stage_in_c_log_n\": {},", in_lay.log_n);
    let _ = writeln!(j, "      \"stage_in_c_ep_groups\": {ep_groups},");
    let _ = writeln!(j, "      \"stage_in_c_ep_data_rows\": {ep_data_rows},");
    let _ = writeln!(j, "      \"stage_in_c_ep_commitment_rows\": {ep_commitment_rows},");
    let _ = writeln!(j, "      \"stage_in_c_ep_log_n\": {ep_log_cols},");
    let _ = writeln!(j, "      \"stage_out_c_a_groups\": {},", stage_out_c::A_GROUPS);
    let _ = writeln!(j, "      \"stage_out_c_h_groups\": {},", stage_out_c::H_GROUPS);
    let _ = writeln!(j, "      \"stage_out_c_a_rows\": {},", out_lay.a_rows);
    let _ = writeln!(j, "      \"stage_out_c_h_rows\": {},", out_lay.h_rows);
    let _ = writeln!(j, "      \"stage_out_c_log_n\": {},", out_lay.log_n);
    let _ = writeln!(j, "      \"block_log_n\": {},", sh.log_cols);
    let _ = writeln!(j, "      \"block_opened_cols\": {},", sh.opened_cols);
    let _ = writeln!(j, "      \"ntt_log\": {ntt_log}");
    j.push_str("    },\n");
    j.push_str("    \"tower_tags\": {\n");
    for (idx, (lean_name, role_str, profile_str, tag)) in role_tags.iter().enumerate() {
        let comma = if idx + 1 < role_tags.len() { "," } else { "" };
        let body = format_tag_json(profile_str, Some(role_str), tag, "      ")?;
        let _ = writeln!(j, "      {}: {body}{comma}", js(lean_name));
    }
    j.push_str("    },\n");
    let _ = writeln!(j, "    \"block_key_hex\": {},", js(&hex_bytes(block_key)));
    let _ = writeln!(j, "    \"joint_key_hex\": {},", js(&hex_bytes(joint_key)));
    j.push_str("    \"statement_digest\": {\n");
    let jb_domain_str = std::str::from_utf8(joint_cfg.domain).map_err(|_| "non-UTF8 joint domain")?;
    let _ = writeln!(j, "      \"domain_ascii\": {},", js(jb_domain_str));
    let _ = writeln!(j, "      \"domain_hex\": {},", js(&hex_bytes(joint_cfg.domain)));
    let _ = writeln!(j, "      \"scale_i32\": {scale_i32},");
    let _ = writeln!(j, "      \"scale_le_hex\": {},", js(&hex_bytes(&scale_i32.to_le_bytes())));
    let _ = writeln!(
        j,
        "      \"geometry_u64\": [{}, {}, {}, {}, {}, {}, {}, {}, {}],",
        joint_cfg.blocks,
        joint_cfg.planes,
        joint_cfg.sites,
        joint_cfg.width_log,
        joint_cfg.logical_rows,
        joint_cfg.physical_rows,
        joint_cfg.source_pads,
        joint_cfg.source_code_log,
        joint_cfg.fold_rounds
    );
    let dest_strs: Vec<String> = joint_cfg
        .destinations
        .iter()
        .map(|d| format!("[{}, {}, {}, {}]", d[0], d[1], d[2], d[3]))
        .collect();
    let _ = writeln!(j, "      \"destinations_u32\": [{}],", dest_strs.join(", "));
    let _ = writeln!(j, "      \"sites_count\": {},", joint_cfg.sites);
    let _ = writeln!(j, "      \"zero_binding_digest_hex\": {},", js(&hex_bytes(&zero_binding_stmt_digest)));
    let _ = writeln!(j, "      \"sample_binding_hex\": {},", js(&hex_bytes(&sample_binding)));
    let _ = writeln!(j, "      \"sample_binding_digest_hex\": {}", js(&hex_bytes(&sample_binding_stmt_digest)));
    j.push_str("    },\n");
    j.push_str("    \"block_digests_hex\": [\n");
    for (k, d) in st.block_digests.iter().enumerate() {
        let comma = if k + 1 < st.block_digests.len() { "," } else { "" };
        let _ = writeln!(j, "      {}{comma}", js(&hex_bytes(d)));
    }
    j.push_str("    ]\n");
    j.push_str("  },\n");

    // r0
    j.push_str("  \"r0\": {\n");
    j.push_str("    \"blocks\": [\n");
    for (idx, (k, layer_idx, digest, loaded, passed, stage_ok, layout_ok, gate_shift)) in block_entries.iter().enumerate() {
        let comma = if idx + 1 < block_entries.len() { "," } else { "" };
        let gate_json = match gate_shift {
            Some(g) => g.to_string(),
            None => "null".to_string(),
        };
        let _ = writeln!(
            j,
            "      {{\"k\": {k}, \"layer_index\": {layer_idx}, \"load_digest_hex\": {}, \"loaded\": {loaded}, \"passed\": {passed}, \"stage_ok\": {stage_ok}, \"layout_ok\": {layout_ok}, \"stage_gate_shift\": {gate_json}}}{comma}",
            js(&hex_bytes(digest))
        );
    }
    j.push_str("    ],\n");
    let _ = writeln!(j, "    \"all_blocks_loaded\": {all_blocks_loaded},");
    let _ = writeln!(j, "    \"all_blocks_stage_ok\": {all_blocks_stage_ok},");
    let _ = writeln!(j, "    \"all_blocks_layout_ok\": {all_blocks_layout_ok},");
    let _ = writeln!(j, "    \"legacy_stack\": {legacy_stack},");
    let _ = writeln!(j, "    \"accuracy_stack\": {},", js(&stack_name));
    let _ = writeln!(j, "    \"input_layout_ok\": {input_layout_ok},");
    let _ = writeln!(j, "    \"output_layout_ok\": {output_layout_ok},");
    let _ = writeln!(j, "    \"tower_ok\": {tower_ok},");
    let _ = writeln!(j, "    \"wire_ok\": {wire_ok}");
    j.push_str("  },\n");

    // keys_and_tags
    j.push_str("  \"keys_and_tags\": {\n");
    let _ = writeln!(j, "    \"run_key_hex\": {},", js(&hex_bytes(run_key)));
    let _ = writeln!(j, "    \"run_key_present\": true,");
    let stage_tag_json = format_tag_json(sh.profile, None, &stage_tag, "    ")?;
    let _ = writeln!(j, "    \"stage_tag\": {stage_tag_json},");
    let block_open_json = format_tag_json(OPENING_PROFILE, None, &block_open_tag, "    ")?;
    let _ = writeln!(j, "    \"block_opening_profile\": {block_open_json},");
    let joint_open_json = format_tag_json(JOINT_OPENING, None, &joint_open_tag, "    ")?;
    let _ = writeln!(j, "    \"joint_opening_profile\": {joint_open_json},");
    j.push_str("    \"wide_opening_role_tags\": {\n");
    for (idx, (lean_name, role_str, profile_str, tag)) in role_tags.iter().enumerate() {
        let comma = if idx + 1 < role_tags.len() { "," } else { "" };
        let body = format_tag_json(profile_str, Some(role_str), tag, "      ")?;
        let _ = writeln!(j, "      {}: {body}{comma}", js(lean_name));
    }
    j.push_str("    },\n");
    let _ = writeln!(j, "    \"block_key_hex\": {},", js(&hex_bytes(block_key)));
    let _ = writeln!(j, "    \"joint_key_hex\": {}", js(&hex_bytes(joint_key)));
    j.push_str("  },\n");

    // entry_and_input
    j.push_str("  \"entry_and_input\": {\n");
    j.push_str("    \"base_entry\": {\n");
    let _ = writeln!(j, "      \"rulings_built\": {rulings_built},");
    let _ = writeln!(j, "      \"tier_ok\": {tier_ok},");
    let _ = writeln!(j, "      \"floor_bits\": {floor_bits},");
    let _ = writeln!(j, "      \"min_bits_floor\": {min_bits_floor},");
    let _ = writeln!(j, "      \"min_bits\": {min_bits},");
    let _ = writeln!(j, "      \"block_count\": {block_count},");
    let _ = writeln!(j, "      \"fits_ntt\": {fits_ntt},");
    let _ = writeln!(j, "      \"ntt_log\": {ntt_log},");
    let _ = writeln!(j, "      \"tables_ok\": {tables_ok},");
    let _ = writeln!(j, "      \"legacy_stack\": {legacy_stack},");
    let _ = writeln!(j, "      \"is_joint\": {is_joint},");
    let _ = writeln!(j, "      \"entry_flags_all_ok\": {entry_flags_all_ok}");
    j.push_str("    },\n");
    let _ = writeln!(j, "    \"cfg_key_present\": {cfg_key_present},");
    let _ = writeln!(j, "    \"r_inp_v\": {},", st.cp.v);
    j.push_str("    \"input_endpoint_geometry\": {\n");
    let _ = writeln!(j, "      \"log_cols\": {ep_log_cols},");
    let _ = writeln!(j, "      \"message_cols\": {ep_message_cols},");
    let _ = writeln!(j, "      \"inv_rate\": {ep_inv_rate},");
    let _ = writeln!(j, "      \"encoded_cols\": {ep_encoded_cols},");
    let _ = writeln!(j, "      \"checked_cols\": {ep_checked_cols},");
    let _ = writeln!(j, "      \"merkle_depth\": {ep_merkle_depth},");
    let _ = writeln!(j, "      \"data_rows\": {ep_data_rows},");
    let _ = writeln!(j, "      \"commitment_rows\": {ep_commitment_rows},");
    let _ = writeln!(j, "      \"in_ep_words\": {},", st.cp.in_ep_words());
    let _ = writeln!(j, "      \"spec_digest_hex\": {}", js(&hex_bytes(&in_dig)));
    j.push_str("    },\n");
    j.push_str("    \"in_c_decoder_params\": {\n");
    let _ = writeln!(j, "      \"canonicity_field_modulus_p\": {},", crate::field::P);
    let _ = writeln!(j, "      \"canonicity_enforced_by_reader_fp\": true,");
    let _ = writeln!(j, "      \"joint_in_wire_limit_bytes\": {joint_in_wire_limit_bytes},");
    j.push_str("      \"groups\": [\n");
    for (idx, (name, rows, checks, depth)) in dec_groups.iter().enumerate() {
        let comma = if idx + 1 < dec_groups.len() { "," } else { "" };
        let qv1 = (2 + depth) * checks;
        let qv2 = (1 + depth) * checks;
        let qact = (leaf_q_active + depth) * checks;
        let _ = writeln!(
            j,
            "        {{\"name\": {}, \"rows\": {rows}, \"checked_cols\": {checks}, \"merkle_depth\": {depth}, \"leaf_queries_v1\": 2, \"leaf_queries_v2\": 1, \"queries_v1\": {qv1}, \"queries_v2\": {qv2}, \"active_queries\": {qact}}}{comma}",
            js(name)
        );
    }
    j.push_str("      ],\n");
    let _ = writeln!(j, "      \"decoder_query_count_v1_two_step\": {dec_queries_v1},");
    let _ = writeln!(j, "      \"decoder_query_count_v2_salted_column\": {dec_queries_v2},");
    let _ = writeln!(j, "      \"decoder_query_count_active\": {dec_queries_active},");
    let _ = writeln!(j, "      \"header_fits_lhs\": {header_fits_lhs},");
    let _ = writeln!(j, "      \"header_fits_lq_min\": {lq_min},");
    let _ = writeln!(j, "      \"header_fits\": {header_fits}");
    j.push_str("    },\n");
    j.push_str("    \"in_c_part_len\": {\n");
    let _ = writeln!(j, "      \"pre_header_ops\": {pre_header_ops},");
    let slot_ops_strs: Vec<String> = per_slot_ops.iter().map(|x| x.to_string()).collect();
    let _ = writeln!(j, "      \"per_slot_ops\": [{}],", slot_ops_strs.join(", "));
    let _ = writeln!(j, "      \"slots_ops\": {slots_ops},");
    let _ = writeln!(j, "      \"pre_ops\": {pre_ops},");
    let _ = writeln!(j, "      \"mask_ops\": {mask_ops},");
    let _ = writeln!(j, "      \"a_ops\": {a_ops},");
    let _ = writeln!(j, "      \"h_ops\": {h_ops},");
    let _ = writeln!(j, "      \"ep_ops\": {ep_ops},");
    let _ = writeln!(j, "      \"total_ops\": {in_c_total_ops},");
    let _ = writeln!(j, "      \"far_replay_total_ops\": {far_replay_total_ops}");
    j.push_str("    }\n");
    j.push_str("  }\n");
    j.push_str("}\n");

    match out_path {
        Some("-") | None => print!("{j}"),
        Some(path_str) => {
            let path = Path::new(path_str);
            if let Some(parent) = path.parent() {
                if !parent.as_os_str().is_empty() {
                    std::fs::create_dir_all(parent)
                        .map_err(|e| format!("{}: {e}", parent.display()))?;
                }
            }
            std::fs::write(path, j.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    Ok(())
}

/// CPU-only deterministic exporter of the deployed Profile J (v1 / v2) statement & config.
pub fn classify_export_j_config_command(args: &[String]) -> i32 {
    let f = match flags(
        args,
        &[
            "--profile",
            "--export",
            "--tables",
            "--policy",
            "--label",
            "--content-len",
            "--whole-len",
            "--chunk",
            "--min-bits",
            "--out",
        ],
        &[],
    ) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("zk60_export_j_config: {e}");
            return 2;
        }
    };
    match export_inner(&f) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("zk60_export_j_config error: {e}");
            1
        }
    }
}
