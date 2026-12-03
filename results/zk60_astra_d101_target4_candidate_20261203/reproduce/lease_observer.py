"""Time the first-fold permit's wait and hold without shader counters or extra Metal buffers."""
import hashlib
import json
from pathlib import Path
import sys
import importlib.util
from stage_pair import METAL,read,save

def replace(text,anchor,value):
    assert text.count(anchor)==1,anchor
    return text.replace(anchor,value)
def main(root):
    spec=importlib.util.spec_from_file_location('d100',Path.cwd()/'results/zk60_astra_d100_20261202/reproduce/stage.py')
    d100=importlib.util.module_from_spec(spec);spec.loader.exec_module(d100)
    tree=root/'instrumented'
    record=read(root/'timers.json')
    assert d100.inventory(d100.snapshot(tree))==record['instrumented_source_sha256']
    path=tree/METAL
    raw=path.read_text()
    assert 'D101_T4_EQ_ACTIVE' not in raw and 'D101_T4_EQ_MEMORY' not in raw
    src=replace(raw,"struct FoldGpuPermit<'a> {\n    gate: &'a FoldSlotGate,", """struct FoldGpuPermit<'a> {
    gate: &'a FoldSlotGate,
    record_compact: bool,
    obtained: std::time::Instant,
    waited: std::time::Duration,""")
    src=replace(src,"    fn acquire(&self) -> FoldGpuPermit<'_> {", """    fn acquire(&self) -> FoldGpuPermit<'_> {
        let started = std::time::Instant::now();""")
    src=replace(src,'        FoldGpuPermit { gate: self }',"""        let obtained = std::time::Instant::now();
        FoldGpuPermit { gate: self, record_compact: false, obtained, waited: obtained.duration_since(started) }""")
    src=replace(src,'        let permit = FoldSlotGate::global().acquire();', '''        let mut permit = FoldSlotGate::global().acquire();
        permit.record_compact = (a_rows, h_rows, width, extent, rounds) == (36, 40, 1 << 20, 128, 7);''')
    anchor='        self.gate.ready.notify_one();'
    src=replace(src,anchor,"""        let held = self.obtained.elapsed();
        self.gate.ready.notify_one();
        drop(active);
        #[cfg(all(target_os = "macos", feature = "gpu-metal", not(feature = "gpu-cuda")))]
        if self.record_compact {
            eprintln!("D101_T4_LEASE at={:.9} wait_ns={} hold_ns={}",
            crate::gpu::metal::host_time_s(), self.waited.as_nanos(), held.as_nanos());
        }""")
    path.write_text(src)
    record.update(before_lease_inventory=record['instrumented_source_sha256'],
                  before_lease_metal_sha256=hashlib.sha256(raw.encode()).hexdigest(),
                  after_lease_metal_sha256=hashlib.sha256(src.encode()).hexdigest(),
                  instrumented_source_sha256=d100.inventory(d100.snapshot(tree)))
    record['changed'][METAL]=record['after_lease_metal_sha256']
    save(root/'timers.json',record)
if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
