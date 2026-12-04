"""Unsigned deployment and read-only confirmation using public RPC data."""
import hashlib
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import Mock

from proven_media.base_sepolia import CHAIN_ID, keccak
from proven_media.publisher import PublishError

APP = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('sepolia_setup', APP/'tools/sepolia_setup.py')
setup = importlib.util.module_from_spec(spec)
spec.loader.exec_module(setup)


class SetupTests(unittest.TestCase):
    def setUp(self):
        self.artifact = {'schema':'proven-media/testnet-anchor-contract/1', 'compiler':'0.8.28',
            'source_sha256':hashlib.sha256((APP/'contracts/ProvenMediaAnchor.sol').read_bytes()).hexdigest(),
            'evm':{'deployedBytecode':{'object':'face'}, 'bytecode':{'object':'fade'}}}
        self.h = '0x'+'11'*32
        block = '0x'+'22'*32
        self.responses = {'eth_getTransactionByHash':{'hash':self.h,'chainId':hex(CHAIN_ID),'to':None,
                'input':'0xfade','value':'0x0','blockHash':block},
            'eth_getTransactionReceipt':{'transactionHash':self.h,'contractAddress':'0x'+'ab'*20,
                'status':'0x1','blockNumber':'0x1','blockHash':block},
            'eth_getBlockByNumber':{'hash':block}, 'eth_blockNumber':'0x3', 'eth_getCode':'0xface'}
        self.rpc = Mock(confirmations=3, rpc_url='https://example.invalid')
        self.rpc.call.side_effect = lambda method, params: self.responses[method]

    def test_unsigned_creation_and_confirmed_permissionless_config(self):
        req, _ = setup.deployment(self.artifact)
        self.assertEqual(req, {'chainId':hex(CHAIN_ID),'value':'0x0','data':'0xfade'})
        cfg = setup.confirm_deployment(self.rpc,self.artifact,self.h)
        self.assertEqual(cfg['schema'],'proven-media/base-sepolia/2')
        self.assertEqual(cfg['runtime_code_hash'],keccak(bytes.fromhex('face')).hex())
        self.assertNotIn('key_file',cfg)
        self.rpc.check_chain.assert_called_once()

    def test_wrong_runtime_source_or_transaction_refuses(self):
        self.responses['eth_getTransactionByHash']['value'] = '0x1'
        with self.assertRaises(PublishError): setup.confirm_deployment(self.rpc,self.artifact,self.h)
        self.responses['eth_getTransactionByHash']['value'] = '0x0'
        self.responses['eth_getCode'] = '0x00'
        with self.assertRaises(PublishError): setup.confirm_deployment(self.rpc,self.artifact,self.h)
        with self.assertRaises(PublishError): setup.deployment(dict(self.artifact,source_sha256='00'*32))

    def test_missing_or_reorganized_deployment_remains_pending(self):
        self.responses['eth_getBlockByNumber'] = None
        self.assertIsNone(setup.confirm_deployment(self.rpc,self.artifact,self.h))
        self.responses['eth_getTransactionReceipt'] = None
        self.assertIsNone(setup.confirm_deployment(self.rpc,self.artifact,self.h))
