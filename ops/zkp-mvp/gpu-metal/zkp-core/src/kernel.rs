//! D84 launcher for pure, shape-indexed CPU kernels.
//!
//! Partitioning and reduction order are independent of Rayon pool size.
//! Callers keep coins, transcripts and mutable shared state outside a body.

use rayon::prelude::*;

/// Run the same body on each fixed slice of `out`, including a short tail.
pub fn launch_tiles<T: Send>(
    out: &mut [T],
    tile_len: usize,
    body: impl Fn(usize, &mut [T]) + Sync,
) {
    assert!(tile_len > 0, "tile length is nonzero");
    out.par_chunks_mut(tile_len)
        .enumerate()
        .for_each(|(tile, out)| body(tile, out));
}

/// Compute indexed partials on the pool, then combine in increasing tile order.
pub fn launch_reduce<A: Send>(
    tiles: usize,
    body: impl Fn(usize) -> A + Sync,
    combine: impl Fn(A, A) -> A,
    zero: A,
) -> A {
    let partials: Vec<A> = (0..tiles).into_par_iter().map(&body).collect();
    partials.into_iter().fold(zero, combine)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_three_and_pool_workers_keep_tiles_and_combine_order() {
        let run = |workers| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .expect("test worker pool")
                .install(|| {
                    let mut words = [usize::MAX; 23];
                    launch_tiles(&mut words, 5, |tile, out| {
                        for (i, word) in out.iter_mut().enumerate() {
                            *word = 5 * tile + i;
                        }
                    });
                    let order = launch_reduce(
                        22,
                        |i| vec![i],
                        |mut left, right| {
                            left.extend(right);
                            left
                        },
                        Vec::new(),
                    );
                    (words, order)
                })
        };
        let (words, order) = run(1);
        assert_eq!(words, std::array::from_fn(|i| i));
        assert_eq!(order, (0..22).collect::<Vec<_>>());
        assert_eq!(run(3), run(1));
        assert_eq!(run(rayon::current_num_threads()), run(1));
        launch_tiles::<u8>(&mut [], 1, |_, _| panic!("no empty tile"));
        assert_eq!(launch_reduce(0, |_| 4, |a, b| a + b, 11), 11);
    }
}
