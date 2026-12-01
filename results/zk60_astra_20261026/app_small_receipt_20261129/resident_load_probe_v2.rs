// Standalone test overlay for the macOS classifier test module. Emits public
// counts and process clocks only. Run alone after the shared machine admits it.
#[cfg(target_os = "macos")]
#[test]
#[ignore = "isolated trained resident public-check and activation-read cost"]
fn resident_3b_load_cpu_price() {
    use crate::private_block::{run::fork::KeptBlock, shape::W16B6B_SHIELD_T128_H24_V2};
    use crate::private_block::token_io::classify_cli::w16r2::load_export_w16b6b;
    use crate::private_block::trained_block::TrainedExport;
    use crate::private_block::token_io::classify_cli::ResidentSealChecks;
    use std::{hint::black_box, path::PathBuf};

    extern "C" { fn clock_gettime_nsec_np(clock: u32) -> u64; }
    fn cpu_ns() -> u64 {
        // CLOCK_PROCESS_CPUTIME_ID on Darwin includes all Rayon workers.
        unsafe { clock_gettime_nsec_np(12) }
    }
    assert_eq!(rayon::current_num_threads(), 8);
    let export = PathBuf::from(std::env::var_os("ZK60_LOAD_PROBE_EXPORT").unwrap());
    let seq = PathBuf::from(std::env::var_os("ZK60_LOAD_PROBE_SEQUENCE").unwrap());
    let public = load_export_w16b6b(&export,W16B6B_SHIELD_T128_H24_V2).unwrap();
    assert_eq!(public.layers.len(),26);
    assert_eq!((public.sh.tokens,public.sh.width),(128,3072));
    let layers: Vec<_> = public.layers.iter().zip(&public.model.layers).map(|(&index,layer)| {
        let sh = layer.shape_at(&public.sh).unwrap();
        let trained = public.ex.load_layer(&public.sh,&public.c,index,false).unwrap();
        assert_eq!(trained.record.block_digest,layer.block_digest);
        let record = KeptBlock::new(trained.blk,std::slice::from_ref(&sh));
        assert_eq!(record.digest(),layer.block_digest);
        assert!(record.passed_at(&sh));
        (record,sh)
    }).collect();
    assert_eq!(layers.len(),26);
    let records: Vec<_> = layers.iter().map(|(r,_)| std::sync::Arc::clone(r)).collect();
    let key = ResidentSealChecks {
        model_identity:public.model.identity(), export_profile:public.ex.profile_sha256, records:&records,
    };
    // Identical public objects and gate shifts at each comparison. Startup,
    // file inventory and construction of immutable records are outside both clocks.
    for repeat in 0..7 {
        for full in if repeat % 2 == 0 { [true,false] } else { [false,true] } {
            let start = cpu_ns();
            if !full { key.check_model(black_box(&public)).unwrap(); }
            for (k,(record,sh)) in layers.iter().enumerate() {
                let block = black_box(record.block());
                if full { block.check_accuracy_for_shape(black_box(sh)).unwrap(); }
                else {
                    let checked = key.record_for(black_box(&public),k,block).unwrap();
                    assert!(std::ptr::eq(checked.block(),block) && checked.passed_at(black_box(sh)));
                }
            }
            let cost = cpu_ns().checked_sub(start).unwrap();
            println!("D65-LOAD-CPU repeat={repeat} full={full} blocks=26 ns={cost}");
        }
        // This reads and validates both L00 files through the exact private
        // reader. Retain each read and every refusal in the production draft.
        let start = cpu_ns();
        let pair = TrainedExport::load_seq_dir(&seq,&public.sh,public.layers[0]).unwrap();
        let cost = cpu_ns().checked_sub(start).unwrap();
        assert_eq!(pair.0.len(),128*3072);
        assert_eq!(pair.1.len(),pair.0.len());
        println!("D65-L00-CPU repeat={repeat} pairs=1 bytes=1572864 ns={cost}");
    }
}
