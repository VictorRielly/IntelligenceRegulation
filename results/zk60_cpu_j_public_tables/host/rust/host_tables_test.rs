use slot_weight_fold::field::{Fp, Fp2};
use slot_weight_fold::host_tables::{host_table, HostTable, TableError};

#[test]
fn support_and_mask_boundaries_follow_the_cube_order() {
    let support = host_table(HostTable::SupportD, &[]).unwrap();
    assert_eq!(support.len(), 524_288);
    assert_eq!(support[3071], Fp2::ONE);
    assert_eq!(support[3072], Fp2::ZERO);
    assert_eq!(support[4096], Fp2::ONE);
    let limb = host_table(HostTable::SupportL, &[]).unwrap();
    assert_eq!(limb[9 * 128 - 1], Fp2::ONE);
    assert_eq!(limb[9 * 128], Fp2::ZERO);
    let mask = host_table(HostTable::CausalMask, &[]).unwrap();
    assert_eq!(mask[5 * 128 + 5], Fp2::ONE);
    assert_eq!(mask[5 * 128 + 6], Fp2::ZERO);
    assert_eq!(mask[128 * 128 + 1], Fp2::ZERO);
}

#[test]
fn gains_and_groups_repeat_with_zero_padding() {
    let mut gamma = vec![Fp::ZERO; 3_072];
    gamma[3_071] = Fp(19);
    let gain = host_table(HostTable::Gamma, &gamma).unwrap();
    assert_eq!(gain[4_096 + 3_071], Fp2::from_base(Fp(19)));
    assert_eq!(gain[4_096 + 3_072], Fp2::ZERO);
    let groups = vec![Fp(3); 9_216];
    let table = host_table(HostTable::Group, &groups).unwrap();
    assert_eq!(table.len(), 2_097_152);
    assert_eq!(table[16_384 + 9_215], Fp2::from_base(Fp(3)));
    assert_eq!(table[16_384 + 9_216], Fp2::ZERO);
    assert_eq!(host_table(HostTable::Group, &groups[..9_215]), Err(TableError::Shape));
}

#[test]
fn rotary_uses_both_head_strides_and_negates_only_the_first_sine_half() {
    let mut row = vec![Fp::ZERO; 128 * 64];
    row[64 + 11] = Fp(23);
    let query = host_table(HostTable::QuerySine, &row).unwrap();
    let key = host_table(HostTable::KeyCosine, &row).unwrap();
    assert_eq!(query[4_096 + 11], Fp2::from_base(Fp::ZERO.sub(Fp(23))));
    assert_eq!(query[4_096 + 64 + 11], Fp2::from_base(Fp(23)));
    assert_eq!(key[1_024 + 11], Fp2::from_base(Fp(23)));
    assert_eq!(key[1_024 + 128 + 64 + 11], Fp2::from_base(Fp(23)));
}
