import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import HTTPError

from proven_media import sepolia_bridge as B
from proven_media.publisher import PublishError


class PacedRPCTests(unittest.TestCase):
    def error(self, status):
        error = PublishError('RPC failed')
        error.__cause__ = HTTPError('https://example.invalid', status, 'error', {}, None)
        return error

    def test_rate_limit_recovers_with_the_same_request(self):
        with patch.object(B.time, 'sleep'), patch.object(B.BaseSepoliaRPC, 'call',
                side_effect=[self.error(429), '0x14a34']) as call:
            B.TestnetRPC('https://example.invalid', B.L2_CHAIN).check_chain()
        self.assertEqual(call.call_count, 2)
        self.assertTrue(all(c.args == ('eth_chainId', []) for c in call.call_args_list))

    def test_permanent_error_is_not_retried(self):
        with patch.object(B.time, 'sleep'), patch.object(B.BaseSepoliaRPC, 'call',
                side_effect=self.error(403)) as call:
            with self.assertRaises(PublishError):
                B.TestnetRPC('https://example.invalid', B.L2_CHAIN).check_chain()
        self.assertEqual(call.call_count, 1)


class FakeRPC:
    def __init__(self, chain):
        self.chain = self.expected_chain = chain
        self.balance = 505 * 10**15 if chain == B.L1_CHAIN else 0
        self.nonce = 0
        self.sent = []
        self.known = set()
        self.receipt = None
        self.lose_response = False
        self.calls = []
        self.pending_path = None
        self.wrong_counterpart = False

    def check_chain(self):
        B.require(self.chain == self.expected_chain, 'RPC chain differs')

    def call(self, method, params):
        self.calls.append(method)
        if method == 'eth_getCode': return '0x0102'
        if method == 'eth_call':
            address = B.MESSENGER if params[0]['data'] == '0x'+B.keccak(b'messenger()')[:4].hex() else B.L2_BRIDGE
            return '0x'+(bytes(32) if self.wrong_counterpart else bytes(12)+B.hex_bytes(address,20)).hex()
        if method == 'eth_getBalance': return hex(self.balance)
        if method == 'eth_getTransactionCount': return hex(self.nonce)
        if method == 'eth_maxPriorityFeePerGas': return hex(100_000_000)
        if method == 'eth_estimateGas': return hex(100_000)
        if method == 'eth_blockNumber': return hex(103)
        if method == 'eth_getBlockByNumber': return {'hash':'0x'+'ab'*32, 'baseFeePerGas':hex(100_000_000)}
        if method == 'eth_getTransactionReceipt':
            return self.receipt if self.receipt and self.receipt['transactionHash'] == params[0] else None
        if method == 'eth_getTransactionByHash': return self.tx
        raise AssertionError(method)


class BridgeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        for name, value in [('BRIDGE_CODE_HASH', B.keccak(bytes([1,2])).hex())]:
            patcher = patch.object(B, name, value); patcher.start(); self.addCleanup(patcher.stop)
        self.l1, self.l2 = FakeRPC(B.L1_CHAIN), FakeRPC(B.L2_CHAIN)
        self.l1.pending_path = self.directory/'bridge-canary.pending.json'
        self.tx_hash = '0x' + '31'*32
        self.bridge = B.SepoliaBridge(self.l1,self.l2,self.directory)

    def mine(self, amount=None):
        plan = json.loads(self.l1.pending_path.read_text())
        value = plan['value_wei'] if amount is None else amount
        topic = '0x'+B.keccak(b'ETHBridgeInitiated(address,address,uint256,bytes)').hex()
        address = '0x'+(bytes(12)+B.hex_bytes(B.WALLET,20)).hex()
        data = '0x'+(value.to_bytes(32,'big')+(64).to_bytes(32,'big')+bytes(32)).hex()
        request = plan['transaction']
        self.l1.tx = {k:hex(request[k]) for k in ('nonce','value','chainId','gas','maxFeePerGas','maxPriorityFeePerGas')}
        self.l1.tx.update(hash=self.tx_hash, to=B.BRIDGE, input='0x', blockHash='0x'+'ab'*32)
        self.l1.tx['from'] = B.WALLET
        self.l1.receipt = {'status':'0x1','transactionHash':self.tx_hash, 'from':B.WALLET,'to':B.BRIDGE,
            'blockNumber':'0x64','blockHash':'0x'+'ab'*32,
            'logs':[{'address':B.BRIDGE,'topics':[topic,address,address],'data':data}]}
        self.l1.nonce = 1
        return plan

    def test_existing_unsigned_request_is_stable_while_waiting_for_wallet(self):
        request = self.bridge.run('canary')
        self.assertEqual(request['status'], 'awaiting_wallet')
        self.assertEqual(self.bridge.run('canary'), request)
        self.assertEqual(self.bridge.run('canary', self.tx_hash)['status'], 'pending_l1')
        self.mine()
        self.l2.balance = B.AMOUNTS['canary']
        self.assertEqual(self.bridge.run('canary', self.tx_hash)['status'], 'credited')
        self.assertNotIn('eth_sendRawTransaction', self.l1.calls)

    def test_bulk_requires_confirmed_canary_credit(self):
        with self.assertRaisesRegex(PublishError, 'canary must complete'):
            self.bridge.run('bulk')
        self.bridge.run('canary')
        self.mine()
        self.assertEqual(self.bridge.run('canary', self.tx_hash)['status'], 'pending_base_credit')
        self.l2.balance = B.AMOUNTS['canary']
        self.bridge.run('canary', self.tx_hash)
        self.l1.balance -= B.AMOUNTS['canary']
        request = self.bridge.run('bulk')['transaction']
        self.assertEqual((request['nonce'],request['value']), (1,B.AMOUNTS['bulk']))

    def test_wrong_chain_or_counterpart_never_signs_or_broadcasts(self):
        self.l1.chain = 1
        with self.assertRaisesRegex(PublishError,'chain differs'):
            self.bridge.run('canary')
        self.l1.chain = B.L1_CHAIN; self.l1.wrong_counterpart = True
        with self.assertRaisesRegex(PublishError,'counterpart differs'):
            self.bridge.run('canary')
        self.assertFalse(self.l1.pending_path.exists()); self.assertFalse(self.l1.sent)

    def test_observed_value_must_match_requested_deposit(self):
        self.bridge.run('canary')
        self.mine()
        self.l1.tx['value'] = '0x1'
        with self.assertRaisesRegex(PublishError,'observed deposit differs'):
            self.bridge.run('canary', self.tx_hash)

    def test_receipt_event_and_actual_credit_are_required(self):
        self.l2.balance = 10**17
        self.bridge.run('canary'); self.mine(amount=1)
        with self.assertRaisesRegex(PublishError,'exact ETH bridge event'):
            self.bridge.run('canary',self.tx_hash)
        self.mine()
        self.assertEqual(self.bridge.run('canary',self.tx_hash)['status'],'pending_base_credit')
        self.l2.balance += B.AMOUNTS['canary']
        self.assertEqual(self.bridge.run('canary',self.tx_hash)['status'],'credited')
        self.l2.balance = 0
        with self.assertRaisesRegex(PublishError,'credit observation differs'):
            self.bridge.run('canary',self.tx_hash)

    def test_gas_reserve_is_preserved(self):
        self.l1.balance = B.AMOUNTS['canary'] + B.RESERVE
        with self.assertRaisesRegex(PublishError,'gas reserve'):
            self.bridge.run('canary')
        self.assertFalse(self.l1.pending_path.exists())

    def test_excessive_gas_estimate_never_creates_an_envelope(self):
        original = self.l1.call
        self.l1.call = lambda method, params: hex(800001) if method == 'eth_estimateGas' else original(method, params)
        with self.assertRaisesRegex(PublishError,'gas estimate exceeds cap'):
            self.bridge.run('canary')
        self.assertFalse(self.l1.pending_path.exists())


if __name__ == '__main__': unittest.main()
