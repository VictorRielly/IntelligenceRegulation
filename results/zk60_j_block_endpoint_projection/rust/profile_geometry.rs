
#[test]
fn compare_profile_geometry_for_joint_slot_refinement() {
    use crate::private_block::{layout::Layout, protocol, shape::{
        NormCalibration, Shape, W16B6B_SHIELD_T128_H24_V3, W16R2_SHIELD_T128_H24,
    }};
    let root = std::path::PathBuf::from(std::env::var_os("SOL_J_V2_SLOT_CAPTURE").unwrap());
    let rows = std::fs::read_to_string(root.join("calibrations.txt")).unwrap();
    let mut lines = String::new();
    for (layer, row) in rows.lines().enumerate() {
        let values: Vec<u32> = row.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let &[sh_ao, sh_s, sh_h, sh_z, gate, cn_a, cn_m, groups] = values.as_slice() else {
            panic!("bad calibration row");
        };
        let calibration = NormCalibration {
            tn: 9, cn_a: i64::from(cn_a), cn_m: i64::from(cn_m), ceps: 2439, sh_ao, sh_qkv: 8, sh_s,
            sh_o: 9, sh_g: 8, sh_h, sh_z,
        };
        for (id, profile) in [
            ("legacy", W16R2_SHIELD_T128_H24),
            ("compact", W16B6B_SHIELD_T128_H24_V3),
        ] {
            let shape = Shape::accuracy_trained(profile, &calibration, 9, gate).unwrap();
            let layout = Layout::for_shape(&shape).unwrap();
            protocol::fits_the_ntt_tables(&shape).unwrap();
            let a_h = (layout.a_rows, layout.h_rows, shape.log_cols, shape.inv_rate, shape.opened_cols,
                layout.a_mask_base, layout.h_mask_base, layout.m_rows());
            let edge = (shape.endpoint_log_n, shape.endpoint_inv_rate, shape.endpoint_rows,
                layout.io_mask_row(false), layout.io_mask_row(true));
            writeln!(lines, "{layer} {groups} {id} {a_h:?} {edge:?} {}", protocol::ntt_log_at(&shape)).unwrap();
        }
    }
    std::fs::write(root.join("profile-geometry.txt"), lines).unwrap();
}
