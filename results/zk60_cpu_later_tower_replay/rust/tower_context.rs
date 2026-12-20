use crate::first_fold::{absorb_shape, Shape};
use crate::{Digest, StepHash, Transcript};

pub fn child_parent<H: StepHash>(
    hash: &H,
    key: Digest,
    parent: Digest,
    w3: &Shape,
    w4: &Shape,
) -> Digest {
    let mut child = Transcript {
        state: hash.digest(Some(key), b"hashline-v1/b6b-native-tower-plan"),
        counter: 0,
        key: Some(key),
    };
    child.absorb(hash, b"b6b-tower-parent", &parent);
    absorb_shape(hash, &mut child, b"b6b-tower-w3-geometry", w3);
    absorb_shape(hash, &mut child, b"b6b-tower-w4-geometry", w4);
    child.state
}

pub fn absorb_terminal<H: StepHash>(
    hash: &H,
    mut outer: Transcript,
    ending: &Transcript,
) -> Transcript {
    outer.absorb(hash, b"b6b-checked-tower-terminal", &ending.state);
    outer.absorb(hash, b"b6b-checked-tower-draws", &ending.counter.to_le_bytes());
    outer
}
