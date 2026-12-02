import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
import zk60_capture_versions as V
import zk60_io_opening_translation as T
import zk60_native_capture as N
import zk60_opus_io_layout as L
import zk60_attention_native_inventory as A

SOURCE='a'*40


class Contracts(unittest.TestCase):
    def test_every_supported_profile_has_explicit_regime(self):
        self.assertEqual(len(V.PROFILES),8)
        for profile,(family,start) in V.PROFILES.items():
            c=V.Contract(profile,SOURCE)
            self.assertEqual((c.family,c.theta_start,c.historical),(family,start,start==0))
            c.check(dict(profile=profile,transcript_domain=c.transcript_domain,source_commit=SOURCE))

    def test_unknown_suffixes_and_invalid_source_pins_refused(self):
        for profile in ('ffn-v3-mr1-fresh-poc/3','ffn-v3-mr1-fresh-io-poc/4','hashline-zk-mr1/private-block-t32-poc/02'):
            with self.assertRaises(ValueError):V.Contract(profile,SOURCE)
        for source in ('a'*39,'A'*40,'../source',None):
            with self.assertRaises(ValueError):V.Contract('ffn-v3-mr1-fresh-poc/2',source)

    def test_profile_domain_source_are_all_caller_selected(self):
        c=V.Contract('ffn-v3-mr1-fresh-io-poc/3',SOURCE)
        raw=dict(profile=c.profile,source_commit=SOURCE,transcript_domain=c.transcript_domain)
        for key in raw:
            bad=dict(raw);bad[key]='wrong'
            with self.assertRaises(ValueError):c.check(bad)

    def test_source_inventory_distinguishes_archive_and_current(self):
        real=ROOT
        old=V.from_source(real,'block')
        current=V.from_source(real/'ops/zkp-mvp/gpu-metal','block')
        self.assertTrue(old['historical_pre_f12'])
        self.assertFalse(current['historical_pre_f12'])
        self.assertEqual(current['name'],'hashline-zk-mr1/private-block-t32-poc/2')

    def test_relabelled_source_regime_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/'hashline/src').mkdir(parents=True)
            (root/'hashline/src/private_block.rs').write_text('pub const PROFILE: &[u8] = b"hashline-zk-mr1/private-block-t32-poc/2";')
            (root/'hashline/src/zk.rs').write_text('fn combined_weights() { let mut th = Fp2::ONE; for f in functionals {} }')
            with self.assertRaisesRegex(ValueError,'regime disagree'):V.from_source(root,'block')

    def test_exact_helper_domain_lift_and_changed_rule_refused(self):
        path=ROOT/'ops/zkp-mvp/gpu-metal/hashline/src/private_block/layout.rs'
        raw=path.read_text()
        logs=A.parse_dom_logs(raw)
        self.assertEqual({d:logs[d] for d in ('T','Ht','L','D','Q','Kv','S','F','Tab')},
                         dict(T=5,Ht=6,L=9,D=9,Q=9,Kv=8,S=11,F=9,Tab=8))
        bad=raw.replace('carries_h_planes && natural < log_n','carries_h_planes && natural >= log_n',1)
        self.assertNotEqual(raw,bad)
        with self.assertRaisesRegex(A.RustParseError,'unsupported helper-domain lift'):A.parse_dom_logs(bad)

    def test_unsupported_shape_driven_lookup_never_falls_back_to_archive(self):
        raw=(ROOT/'ops/zkp-mvp/gpu-metal/hashline/src/private_block/layout.rs').read_text()
        with self.assertRaisesRegex(A.RustParseError,'shape-driven lookup definitions'):
            A.parse_lookup_counts(raw,A.parse_dom_logs(raw))

    def test_native_current_profile_requires_external_selection(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'capture.json'
            c=V.Contract('hashline-zk-mr1/private-block-t32-poc/2',SOURCE)
            raw=dict(schema=3,profile=c.profile,source_commit=SOURCE,transcript_domain=c.transcript_domain)
            path.write_text(json.dumps(raw))
            with self.assertRaisesRegex(ValueError,'external expected profile'):N.screen_bundle(path,SOURCE)
            with self.assertRaisesRegex(ValueError,'caller-selected'):N.screen_bundle(path,SOURCE,expected_profile='hashline-zk-mr1/private-block-t32-poc/1')

    def test_io_report_names_current_without_changing_wire_version(self):
        old=L.report()
        new=L.report(profile='hashline-zk-mr1/ffn-v3-mr1-fresh-io-poc/3')
        self.assertEqual(old['frame_bytes'],new['frame_bytes'])
        self.assertTrue(old['historical_pre_f12']);self.assertFalse(new['historical_pre_f12'])
        self.assertEqual(L.MAGIC,b'HFFNIO\0\x02')


class MaskWeights(unittest.TestCase):
    def fixture(self):
        return {'specs':[[1,2]],'theta':[3,5],
                'functionals':[{'terms':[{'slot':0,'weights':[[1,0],[0,0],[0,0],[0,0]]}],'value':[7,11]},
                               {'terms':[{'slot':0,'weights':[[0,0],[1,0],[0,0],[0,0]]}],'value':[13,17]}]}

    def test_exact_legacy_and_shifted_combinations(self):
        mask=self.fixture();C=T.C;theta=tuple(mask['theta'])
        old=T.mask_weights(mask)
        c=V.Contract('ffn-v3-mr1-fresh-io-poc/3',SOURCE)
        new=T.mask_weights(mask,contract=c)
        self.assertEqual(old[-1],C.f2_add((7,11),C.f2_mul(theta,(13,17))))
        self.assertEqual(new[-1],C.f2_mul(theta,old[-1]))
        self.assertEqual(T.transform(new[-2][0])[:2],[theta,C.f2_mul(theta,theta)])
        self.assertEqual(T.transform(old[-2][0])[:2],[C.ONE,theta])

    def test_first_functional_offset_is_no_longer_constant(self):
        C=T.C;mask=self.fixture();mask['functionals']=mask['functionals'][:1]
        c=V.Contract('ffn-v3-mr1-fresh-io-poc/3',SOURCE)
        old=T.mask_weights(mask)[-1]
        new=T.mask_weights(mask,contract=c)[-1]
        self.assertEqual(old,(7,11));self.assertNotEqual(new,old)
        mask['theta']=[9,2]
        self.assertNotEqual(T.mask_weights(mask,contract=c)[-1],new)

    def test_invalid_spec_cannot_allocate_unbounded_matrix(self):
        mask=self.fixture();mask['specs']=[[10**20,5]]
        with self.assertRaisesRegex(ValueError,'M spec bound'):T.mask_weights(mask)
        mask['specs']=[[True,2]]
        with self.assertRaisesRegex(ValueError,'M spec bound'):T.mask_weights(mask)


if __name__ == '__main__':unittest.main(verbosity=2)
