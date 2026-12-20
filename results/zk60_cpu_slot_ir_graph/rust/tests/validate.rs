use slot_ir_graph::{validate_references, Reference, Refusal};

#[test]
fn stops_at_the_first_refusal_and_keeps_its_cursor() {
    let references = [
        Reference::Table { index: 0, limit: 1 },
        Reference::Node { index: 1, limit: 1 },
        Reference::Table { index: 8, limit: 2 },
    ];
    let (cursor, refusal) = validate_references(&references);
    assert_eq!(cursor, 2);
    assert!(matches!(refusal, Some(Refusal::Node(1))));
}

#[test]
fn accepts_empty_and_in_bounds_references() {
    let references = [
        Reference::Table { index: 0, limit: 1 },
        Reference::Node { index: 0, limit: 1 },
    ];
    for valid in [&references[..0], &references[..]] {
        let (cursor, refusal) = validate_references(valid);
        assert_eq!(cursor, valid.len());
        assert!(refusal.is_none());
    }
}
