use slot_ir_eval::frontier_read::{self as read, Refusal};

#[test]
fn geometry_limits_and_order() {
    assert_eq!(read::geometry(3, 1, 2), Ok((40, 336)));
    assert_eq!(read::geometry(256, 46, 12), Ok((400, 202752)));
    assert_eq!(read::geometry(0, usize::MAX, 31), Err(Refusal::Geometry));
    assert_eq!(read::geometry(1, 0, 0), Err(Refusal::Geometry));
    assert_eq!(read::geometry(1, 1, 31), Err(Refusal::Geometry));
    assert_eq!(read::geometry(1, usize::MAX, 0), Err(Refusal::ColumnTooLarge));
    assert_eq!(read::geometry(1, usize::MAX / 8, 0), Err(Refusal::ColumnTooLarge));
    let rows = (usize::MAX - 32) / 8;
    assert_eq!(read::geometry(1, rows, 0), Err(Refusal::OpeningTooLarge));
    assert_eq!(read::geometry(usize::MAX, 1, 0), Err(Refusal::OpeningTooLarge));
}

#[test]
fn byte_reads_preserve_tail() {
    let wire: Vec<u8> = (0..40).collect();
    assert_eq!(read::take(&wire, 0), Ok((&wire[..0], &wire[..])));
    assert_eq!(read::take(&wire, 40), Ok((&wire[..], &wire[40..])));
    assert_eq!(read::take(&wire, 41), Err(Refusal::Truncated));
    let (digest, tail) = read::digest(&wire).unwrap();
    assert_eq!(&digest, &wire[..32]);
    assert_eq!(tail, &wire[32..]);
    let (word, tail) = read::word(&wire).unwrap();
    assert_eq!(word, 0x0706_0504_0302_0100);
    assert_eq!(tail, &wire[8..]);
    assert_eq!(read::digest(&wire[..31]), Err(Refusal::Truncated));
    assert_eq!(read::word(&wire[..7]), Err(Refusal::Truncated));
}
