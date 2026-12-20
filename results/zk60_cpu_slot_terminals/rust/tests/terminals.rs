use slot_ir_eval::{
    field::{Fp, Fp2, P},
    terminal_values, Table,
};

fn words(text: &str) -> Vec<Fp2> {
    let mut fields = text.split(',');
    let mut words = Vec::new();
    while let Some(lo) = fields.next() {
        let lo: u64 = lo.parse().unwrap();
        let hi: u64 = fields.next().unwrap().parse().unwrap();
        assert!(lo < P && hi < P);
        words.push(Fp2::new(Fp(lo), Fp(hi)));
    }
    words
}

#[test]
fn recorded_slot_matches_both_private_and_public_values() {
    let corpus = include_str!("corpus.txt");
    let mut lines = corpus
        .lines()
        .skip_while(|line| !line.starts_with("SLOT 5 "));
    let slot: Vec<_> = lines.next().unwrap().split_whitespace().collect();
    let main: usize = slot[3].parse().unwrap();
    let extension: usize = slot[4].parse().unwrap();
    let terms = words(lines.find_map(|line| line.strip_prefix("TERMS ")).unwrap());
    assert_eq!(lines.next().unwrap(), "TAB 0 priv 0");
    let (len, table) = lines
        .next()
        .unwrap()
        .strip_prefix("TAB 1 pub ")
        .unwrap()
        .split_once(' ')
        .unwrap();
    let table = words(table);
    assert_eq!(table.len(), len.parse::<usize>().unwrap());
    assert_eq!(table.len(), 1 << main);
    let expected = words(lines.next().unwrap().strip_prefix("VALS ").unwrap());
    let result: Vec<_> = lines
        .find(|line| line.starts_with("RES "))
        .unwrap()
        .split_whitespace()
        .collect();
    let challenges = words(result[4]);
    assert_eq!(challenges.len(), main + extension);
    assert_eq!(
        terminal_values(
            &[Table::Private, Table::Public(table)],
            &terms,
            &challenges,
            main
        ),
        expected
    );
}

#[test]
fn equality_slice_msb_table_and_private_order_with_two_extensions() {
    let f = Fp2::from_u64;
    let challenges = [f(2), f(3), f(5), f(7)];
    let private = [f(19), f(23)];
    let table = vec![f(11), f(13), f(17), f(29)];
    let equality_point = f(31);
    let one = Fp2::ONE;
    let [x, y, e0, e1] = challenges;
    let selector = one.sub(e0).mul(one.sub(e1));
    let complement_x = one.sub(x);
    let complement_y = one.sub(y);
    let expected_eq = selector.mul(
        y.mul(equality_point)
            .add(complement_y.mul(one.sub(equality_point))),
    );
    let weights = [
        complement_x.mul(complement_y),
        complement_x.mul(y),
        x.mul(complement_y),
        x.mul(y),
    ];
    let expected_public = selector.mul(
        weights
            .iter()
            .zip(&table)
            .fold(Fp2::ZERO, |acc, (w, v)| acc.add(w.mul(*v))),
    );
    let observed = terminal_values(
        &[
            Table::Private,
            Table::Eq {
                start: 1,
                point: vec![equality_point],
            },
            Table::Public(table),
            Table::Private,
        ],
        &private,
        &challenges,
        2,
    );
    assert_eq!(
        observed,
        [private[0], expected_eq, expected_public, private[1]]
    );
}
