#!/usr/bin/env python3
"""Prepare wallet transactions and verify Base Sepolia deployments and anchors."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP))
from proven_media import config
from proven_media.base_sepolia import BaseSepoliaRPC, CHAIN_ID, hex_bytes, keccak
from proven_media.publisher import make_publisher, PublishError
from proven_media.testnet_publisher import atomic_json


def deployment(artifact):
    source = (APP / 'contracts/ProvenMediaAnchor.sol').read_bytes()
    if (artifact['schema'] != 'proven-media/testnet-anchor-contract/1' or artifact['compiler'] != '0.8.28'
            or artifact['source_sha256'] != hashlib.sha256(source).hexdigest()):
        raise PublishError('compiled artifact differs from the pinned contract source or compiler')
    code = artifact['evm']['deployedBytecode']
    if code.get('immutableReferences') or not code['object'] or not artifact['evm']['bytecode']['object']:
        raise PublishError('expected a permissionless anchor contract')
    return {'chainId': hex(CHAIN_ID), 'value': '0x0', 'data': '0x' + artifact['evm']['bytecode']['object']}, bytes.fromhex(code['object'])


def confirm_deployment(rpc, artifact, tx_hash):
    request, runtime = deployment(artifact)
    tx_hash = '0x' + hex_bytes(tx_hash, 32).hex()
    rpc.check_chain()
    receipt = rpc.call('eth_getTransactionReceipt', [tx_hash])
    if not receipt:
        return None
    tx = rpc.call('eth_getTransactionByHash', [tx_hash])
    if (not tx or tx['hash'].lower() != tx_hash or int(tx['chainId'], 16) != CHAIN_ID
            or tx['to'] is not None or int(tx['value'], 16) != 0 or tx['input'].lower() != request['data']
            or int(receipt['status'], 16) != 1 or receipt['transactionHash'].lower() != tx_hash
            or tx['blockHash'].lower() != receipt['blockHash'].lower()):
        raise PublishError('deployment transaction or receipt differs')
    height = int(receipt['blockNumber'], 16)
    block = rpc.call('eth_getBlockByNumber', [hex(height), False])
    if (not block or block['hash'].lower() != receipt['blockHash'].lower()
            or int(rpc.call('eth_blockNumber', []), 16) - height + 1 < rpc.confirmations):
        return None
    contract = '0x' + hex_bytes(receipt['contractAddress'], 20).hex()
    if rpc.call('eth_getCode', [contract, 'latest']).lower() != '0x' + runtime.hex():
        raise PublishError('deployed runtime differs from compiled anchor contract')
    return {'schema': 'proven-media/base-sepolia/2', 'chain_id': CHAIN_ID, 'rpc_url': rpc.rpc_url,
            'contract': contract, 'runtime_code_hash': keccak(runtime).hex(), 'confirmations': rpc.confirmations,
            'deployment_tx': tx_hash, 'source_sha256': artifact['source_sha256']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest='action', required=True)
    for name in ('prepare-deployment', 'confirm-deployment'):
        sub = actions.add_parser(name)
        sub.add_argument('--artifact', type=Path, required=True)
        if name == 'confirm-deployment':
            sub.add_argument('--rpc-url', required=True)
            sub.add_argument('--tx-hash', required=True)
            sub.add_argument('--config', type=Path, required=True)
    for name in ('prepare-anchor', 'confirm-anchor'):
        sub = actions.add_parser(name)
        sub.add_argument('--config', type=Path, required=True)
        sub.add_argument('--public-dir', type=Path, default=config.PUBLIC_DIR)
        if name == 'confirm-anchor':
            sub.add_argument('--batch-id', required=True)
            sub.add_argument('--tx-hash', required=True)
    args = parser.parse_args()
    if args.action in ('prepare-deployment', 'confirm-deployment'):
        artifact = json.loads(args.artifact.read_bytes())
        if args.action == 'prepare-deployment':
            return deployment(artifact)[0]
        rpc = BaseSepoliaRPC(args.rpc_url, '00'*20, '00'*32)
        pins = confirm_deployment(rpc, artifact, args.tx_hash)
        if pins is None:
            return {'status': 'pending'}
        if args.config.exists() and json.loads(args.config.read_bytes()) != pins:
            raise PublishError('configuration already describes another deployment')
        atomic_json(args.config, pins)
        return pins
    publisher = make_publisher(args.public_dir, mode='base-sepolia', config_path=args.config)
    if args.action == 'prepare-anchor':
        return publisher.wallet_request() or {'status': 'no_pending_batch'}
    accepted = publisher.confirm_wallet_transaction(args.batch_id, args.tx_hash)
    return {'status': 'confirmed' if accepted else 'pending', 'batch_id': args.batch_id}


if __name__ == '__main__':
    try:
        print(json.dumps(main(), indent=2))
    except (PublishError, ValueError, KeyError, OSError) as exc:
        print(json.dumps({'status': 'refused', 'reason': str(exc)}))
        raise SystemExit(1)
