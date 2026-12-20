pub enum Reference {
    Table { index: u16, limit: usize },
    Node { index: u16, limit: usize },
}

pub enum Refusal {
    Table(u16),
    Node(u16),
}

fn check(reference: &Reference) -> Option<Refusal> {
    match *reference {
        Reference::Table { index, limit } => {
            if index as usize >= limit {
                Some(Refusal::Table(index))
            } else {
                None
            }
        }
        Reference::Node { index, limit } => {
            if index as usize >= limit {
                Some(Refusal::Node(index))
            } else {
                None
            }
        }
    }
}

/// Validate the graph references in native visit order. The cursor counts
/// visited references, including the first one that was refused.
pub fn validate_references(references: &[Reference]) -> (usize, Option<Refusal>) {
    let mut cursor = 0;
    let mut refusal = None;
    while cursor < references.len() {
        refusal = check(&references[cursor]);
        cursor += 1;
        if refusal.is_some() {
            break;
        }
    }
    (cursor, refusal)
}
