// Included in the scratch copy of the existing L11 export test module.
#[test]
fn export_production_j_v2_slot_layouts() {
    use crate::private_block::{
        accuracy_groups::Group,
        accuracy_public::{AccuracyPublic, Geometry, Multipliers},
        accuracy_tables::silu_table,
        grow_tests::tame_case,
        layout::{Layout, TAG_DD},
        shape::{NormCalibration, Shape, W16B6B_SHIELD_T128_H24_V3},
        slot_ir::export_shape,
    };
    use crate::tables_attn::{TAG_ACT, TAG_EXP, TAG_U8};

    let output = std::path::PathBuf::from(std::env::var_os("SOL_J_V2_SLOT_CAPTURE").unwrap());
    let calibrations = std::fs::read_to_string(output.join("calibrations.txt")).unwrap();
    let groups = [
        Group { e_in: -4, e_out: -13 }, Group { e_in: -3, e_out: -12 },
        Group { e_in: -2, e_out: -11 }, Group { e_in: -1, e_out: -9 },
    ];
    for (layer, row) in calibrations.lines().enumerate() {
        let row: Vec<u32> = row.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let &[sh_ao, sh_s, sh_h, sh_z, gate, cn_a, cn_m, group_count] = row.as_slice() else {
            panic!("malformed installed calibration at layer {layer}");
        };
        let group_count = group_count as usize;
        let calibration = NormCalibration {
            tn: 9, cn_a: i64::from(cn_a), cn_m: i64::from(cn_m), ceps: 2439, sh_ao, sh_qkv: 8, sh_s,
            sh_o: 9, sh_g: 8, sh_h, sh_z,
        };
        let sh = Shape::accuracy_trained(W16B6B_SHIELD_T128_H24_V3, &calibration, 9, gate).unwrap();
        let geometry = Geometry {
            width: sh.width, query_width: sh.q_width(),
            kv_width: sh.kv_heads * sh.head_dim, hidden: sh.hidden,
        };
        let seq = |n, max| (0..n).map(|i| 1 + (i % max) as u16).collect();
        let multipliers = Multipliers {
            q: seq(geometry.query_width, 32), k: seq(geometry.kv_width, 32),
            v: seq(geometry.kv_width, 64), o: seq(geometry.width, 256),
            g: seq(geometry.hidden, 64), u: seq(geometry.hidden, 16), d: seq(geometry.width, 64),
        };
        let groups = groups[groups.len() - group_count..].to_vec();
        let tables = groups.iter().map(|g| silu_table(g.e_in, g.e_out, 12).unwrap()).collect();
        let group_ids = (0..geometry.hidden).map(|i| i % group_count).collect();
        let accuracy = AccuracyPublic::new_with_registry(sh.accuracy_registry(), sh.accuracy_stack(),
            geometry, sh.accuracy_base(), (-3, -11), multipliers, groups, group_ids, tables).unwrap();
        assert_eq!(accuracy.folds().gate.shift, gate);
        let (public, ff, _) = tame_case(&sh);
        let layout = Layout::for_shape(&sh).unwrap();
        assert_eq!((layout.a_mask_base, layout.h_mask_base), (2280, 2516));
        let mut transcript = Transcript::new(b"slot-ir-layout-capture/J-v2");
        transcript.absorb_u64(b"test-layer", layer as u64);
        let beta = transcript.challenge_fp2();
        let gamma = transcript.challenge_fp2();
        let alpha = transcript.challenge_fp2();
        let ctx = Ctx {
            lay: &layout, accuracy: Some(&accuracy), public: &public, ff: &ff, beta, alpha,
            g_u8: gamma.mul_base(Fp::new(TAG_U8)), g_exp: gamma.mul_base(Fp::new(TAG_EXP)),
            g_act: gamma.mul_base(Fp::new(TAG_ACT)), g_dd: gamma.mul_base(Fp::new(TAG_DD)),
        };
        let mut plain = String::new();
        let mut irs = Vec::new();
        let mut pts = Points::default();
        let mut ipts = IrPoints::default();
        writeln!(plain, "CASE {layer} {group_count} {cn_a} {cn_m} {} {}",
            layout.io_mask_row(false), layout.io_mask_row(true)).unwrap();
        writeln!(plain, "SHIFTS {} {} {} {} {}", sh.sh_ao, sh.sh_s, sh.sh_h, sh.sh_z, accuracy.folds().gate.shift).unwrap();
        let word = |x| f2(x).replace(',', ":");
        writeln!(plain, "LOGUP {} {} {}", word(beta), word(gamma), word(alpha)).unwrap();
        for slot in 0..sh.n_slots() {
            let mut twin = Transcript::clone_state(&transcript);
            let mut draws = Transcript::clone_state(&transcript);
            let ir = build_slot_ir(slot, &ctx, &mut ipts, &mut twin).unwrap();
            let start = transcript.counter();
            let _ = crate::private_block::argument::take_captured_nonzero();
            let def = define(slot, &ctx, &mut pts, &mut transcript).unwrap();
            let nonzero = crate::private_block::argument::take_captured_nonzero();
            assert_eq!((twin.state(), twin.counter()), (transcript.state(), transcript.counter()), "slot {slot}");
            writeln!(plain, "SLOT {slot}").unwrap();
            let mut challenge_words = Vec::new();
            while draws.counter() < transcript.counter() {
                challenge_words.push(draws.challenge_fp2());
            }
            assert_eq!(draws.state(), transcript.state());
            writeln!(plain, "DRAWS {}", f2s(&challenge_words)).unwrap();
            write!(plain, "NONZERO").unwrap();
            for counter in nonzero {
                assert!((start..transcript.counter()).contains(&counter));
                write!(plain, " {}", counter - start).unwrap();
            }
            writeln!(plain).unwrap();
            for tab in def.tabs {
                use crate::private_block::argument::Coord;
                match tab {
                    Tab::Eq { start, point } => writeln!(plain, "TAB eq {start} {}", f2s(&point)).unwrap(),
                    Tab::Pub(_) => writeln!(plain, "TAB pub").unwrap(),
                    Tab::Priv(priv_table) => {
                        let slices = priv_table.slices.iter().map(|(offset, coef)| format!("{offset}:{}", word(*coef)))
                            .collect::<Vec<_>>().join(";");
                        let coords = priv_table.coords.iter().map(|coord| match coord {
                            Coord::Rho(i) => format!("r{i}"), Coord::Flip(i) => format!("b{i}"),
                            Coord::Fixed(value) => format!("f{}", word(*value)),
                        }).collect::<Vec<_>>().join(";");
                        writeln!(plain, "TAB priv {} {} {} {} {} {}", priv_table.cm as usize,
                            priv_table.log, priv_table.mask_row, priv_table.ext_round, slices, coords).unwrap();
                    }
                }
            }
            for (position, coef) in def.hosted {
                writeln!(plain, "HOST {position} {}", word(coef)).unwrap();
            }
            ir_lines(&mut plain, &ir);
            irs.push(ir);
            writeln!(plain, "END {slot}").unwrap();
        }
        std::fs::write(output.join(format!("layer-{layer:02}.txt")), plain).unwrap();
        std::fs::write(output.join(format!("layer-{layer:02}.json")), export_shape("j-v2-production", &irs)).unwrap();
    }
}
