use slot_ir_eval::{evaluate, field::Fp2, Factor, NodeBody, SlotIr, SlotTerm, SubTerm};

#[test]
fn evaluates_affine_sum_wrapper_and_repeated_node_references() {
    let f = Fp2::from_i64;
    let ir = SlotIr {
        nodes: vec![
            NodeBody::Affine {
                konst: f(3),
                terms: vec![(f(2), 0)],
            },
            NodeBody::Sum {
                subterms: vec![
                    SubTerm {
                        coef: f(4),
                        factors: vec![Factor::Node(0), Factor::Table(1)],
                    },
                    SubTerm {
                        coef: f(-1),
                        factors: vec![],
                    },
                ],
            },
        ],
        terms: vec![
            SlotTerm {
                coef: f(2),
                wrapper: vec![1],
                inner: vec![Factor::Node(1), Factor::Node(0)],
            },
            SlotTerm {
                coef: f(1),
                wrapper: vec![],
                inner: vec![],
            },
        ],
    };
    assert_eq!(evaluate(&ir, &[f(5), f(7)]), f(66067));
}

#[test]
fn evaluates_the_empty_graph_to_zero() {
    let ir = SlotIr {
        nodes: vec![],
        terms: vec![],
    };
    assert_eq!(evaluate(&ir, &[]), Fp2::ZERO);
}
