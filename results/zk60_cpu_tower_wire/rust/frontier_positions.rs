// ASTRA-15 source draft. Not extracted or checked yet.

pub fn insert_position(key: usize, positions: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut inserted = false;
    let mut i = 0;
    while i < positions.len() {
        let current = positions[i];
        if !inserted && key <= current {
            if key < current {
                out.push(key);
            }
            inserted = true;
        }
        out.push(current);
        i += 1;
    }
    if !inserted {
        out.push(key);
    }
    out
}

pub fn sorted_unique(positions: &[usize]) -> Vec<usize> {
    let mut selected = Vec::new();
    let mut i = 0;
    while i < positions.len() {
        selected = insert_position(positions[i], &selected);
        i += 1;
    }
    selected
}

pub fn contains(positions: &[usize], key: usize) -> bool {
    let mut i = 0;
    while i < positions.len() {
        if positions[i] == key {
            return true;
        }
        i += 1;
    }
    false
}

pub fn missing_siblings(selected: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < selected.len() {
        let sibling = selected[i] ^ 1;
        if !contains(selected, sibling) {
            out.push(sibling);
        }
        i += 1;
    }
    out
}

pub fn parents(selected: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < selected.len() {
        out = insert_position(selected[i] / 2, &out);
        i += 1;
    }
    out
}
