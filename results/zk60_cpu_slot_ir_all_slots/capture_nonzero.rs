// Appended to argument.rs in the scratch copy used for the capture.
#[cfg(test)]
std::thread_local! {
    static CAPTURED_NONZERO: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn capture_nonzero(tr: &mut Transcript, count: usize) -> Result<Vec<Fp2>, String> {
    #[cfg(test)]
    let start = tr.counter();
    let values = tr.challenge_fp2_vec(count);
    #[cfg(test)]
    CAPTURED_NONZERO.with(|record| record.borrow_mut().extend(start..tr.counter()));
    nonzero(values)
}

#[cfg(test)]
pub(crate) fn take_captured_nonzero() -> Vec<u64> {
    CAPTURED_NONZERO.with(|record| std::mem::take(&mut *record.borrow_mut()))
}
