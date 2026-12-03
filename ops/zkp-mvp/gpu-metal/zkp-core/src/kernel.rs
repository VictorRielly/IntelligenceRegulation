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
    let Ok(()) = launch_try_tiles(out, tile_len, |tile, dst| {
        body(tile, dst);
        Ok::<(), std::convert::Infallible>(())
    });
}

/// Fixed tiles with shape-ordered error selection. Even if different
/// workers find errors, the first error by tile index is returned.
pub fn launch_try_tiles<T: Send, E: Send>(
    out: &mut [T],
    tile_len: usize,
    body: impl Fn(usize, &mut [T]) -> Result<(), E> + Sync,
) -> Result<(), E> {
    assert!(tile_len > 0, "tile length is nonzero");
    let outcomes: Vec<_> = out.par_chunks_mut(tile_len).enumerate()
        .map(|(tile, out)| body(tile, out)).collect();
    outcomes.into_iter().collect()
}

/// Run independent checks using the caller's Rayon pool. Publish results and
/// the first error in sampler order, not worker completion order. Do not use
/// this for a body that draws coins or mutates the transcript.
pub fn launch_ordered_checks<T: Send, E: Send>(
    count: usize,
    body: impl Fn(usize) -> Result<T, E> + Sync,
) -> Result<Vec<T>, E> {
    const SERIAL_CHECKS: usize = 24;
    const CHECK_GRAIN: usize = 4;
    if count < SERIAL_CHECKS {
        return (0..count).map(body).collect();
    }
    // Borrow the callback: `&F` is `Send` because `F: Sync`, which Rayon's
    // `map` requires; `F` itself need not be `Send`.
    let body = &body;
    let results: Vec<_> = (0..count).into_par_iter().with_min_len(CHECK_GRAIN)
        .map(body).collect();
    results.into_iter().collect()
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
    fn fallible_tiles_report_lowest_failed_tile_at_every_worker_count() {
        for workers in [1, 3, rayon::current_num_threads()] {
            rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
                let mut out = [0usize; 19];
                let got = launch_try_tiles(&mut out, 4, |tile, dst| {
                    dst.fill(tile);
                    if tile == 1 || tile == 4 { Err(tile) } else { Ok(()) }
                });
                assert_eq!(got, Err(1));
                assert_eq!(out, std::array::from_fn(|i| i / 4));
            });
        }
    }

    #[test]
    fn ordered_checks_keep_positions_and_first_error_across_pools() {
        for workers in [1, 3, 8] {
            rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap().install(|| {
                // Includes duplicate values and a non-multiple tail.
                let positions: Vec<_> = (0..127).map(|i| 13 * i % 41).collect();
                assert_eq!(launch_ordered_checks(positions.len(), |i| Ok::<_, usize>(positions[i])),
                    Ok(positions));
                assert_eq!(launch_ordered_checks(127, |i| {
                    if i == 9 || i == 101 { Err(i) } else { Ok(i) }
                }), Err(9));
                assert_eq!(launch_ordered_checks(3, |i| if i == 2 { Err(i) } else { Ok(i) }), Err(2));
            });
        }
    }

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
