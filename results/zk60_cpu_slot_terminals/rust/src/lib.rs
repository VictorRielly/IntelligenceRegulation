pub mod field;
use field::Fp2;

pub enum Table {
    Eq { start: usize, point: Vec<Fp2> },
    Public(Vec<Fp2>),
    Private,
}

fn selector(challenges: &[Fp2], main: usize) -> Fp2 {
    let mut result = Fp2::ONE;
    let mut i = main;
    while i < challenges.len() {
        result = result.mul(Fp2::ONE.sub(challenges[i]));
        i += 1;
    }
    result
}

fn eq_point(point: &[Fp2], challenges: &[Fp2], start: usize) -> Fp2 {
    let mut result = Fp2::ONE;
    let mut i = 0;
    while i < point.len() {
        let a = point[i];
        let b = challenges[start + i];
        let factor = a.mul(b).add(Fp2::ONE.sub(a).mul(Fp2::ONE.sub(b)));
        result = result.mul(factor);
        i += 1;
    }
    result
}

fn append_scaled(out: &mut Vec<Fp2>, weights: &[Fp2], factor: Fp2) {
    let mut i = 0;
    while i < weights.len() {
        out.push(weights[i].mul(factor));
        i += 1;
    }
}

fn double_weights(weights: &[Fp2], coord: Fp2) -> Vec<Fp2> {
    let mut next = Vec::with_capacity(2 * weights.len());
    append_scaled(&mut next, weights, Fp2::ONE.sub(coord));
    append_scaled(&mut next, weights, coord);
    next
}

fn eval_public(values: &[Fp2], challenges: &[Fp2], main: usize) -> Fp2 {
    let mut weights = Vec::new();
    weights.push(Fp2::ONE);
    let mut i = main;
    while i > 0 {
        i -= 1;
        weights = double_weights(&weights, challenges[i]);
    }
    let mut result = Fp2::ZERO;
    let mut j = 0;
    while j < values.len() {
        result = result.add(weights[j].mul(values[j]));
        j += 1;
    }
    result
}

pub fn terminal_values(
    tables: &[Table],
    terminals: &[Fp2],
    challenges: &[Fp2],
    main: usize,
) -> Vec<Fp2> {
    let sel = selector(challenges, main);
    let mut values = Vec::with_capacity(tables.len());
    let mut i = 0;
    let mut k = 0;
    while i < tables.len() {
        let value = match &tables[i] {
            Table::Eq { start, point } => sel.mul(eq_point(point, challenges, *start)),
            Table::Public(table) => sel.mul(eval_public(table, challenges, main)),
            Table::Private => {
                let terminal = terminals[k];
                k += 1;
                terminal
            }
        };
        values.push(value);
        i += 1;
    }
    values
}
