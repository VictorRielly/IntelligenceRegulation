# Base Sepolia publication

The default `PM_PUBLISHER=local` closes batches in a local ledger. In optional
`base-sepolia` mode the app stores receipts locally and prepares an unsigned
transaction containing the batch root, count and content-addressed batch file
hash. The wallet holder chooses whether to sign and submit it. The app uses
public RPC reads to confirm inclusion.

## Prepare a contract

Install `requirements-testnet.txt` and compile `contracts/ProvenMediaAnchor.sol`
with the pinned Solidity 0.8.28 settings through the project's build guard
using `tools/compile_anchor.py --out anchor.json`. Prepare creation calldata
and submit it from your own wallet on Base Sepolia, chain ID 84532.

```sh
python tools/sepolia_setup.py prepare-deployment --artifact anchor.json
python tools/sepolia_setup.py confirm-deployment --artifact anchor.json --tx-hash "$TX_HASH" --rpc-url "$RPC_URL" --config sepolia.json
```

After three confirmations, the second command checks the creation transaction
and deployed code, then writes public contract pins. A version 2 contract accepts
anchor calls from any wallet. Existing version 1 deployments still enforce
their original publisher address.

## Anchor a batch

Set `PM_PUBLISHER=base-sepolia` and `PM_SEPOLIA_CONFIG` to the absolute path
of the public configuration. The app accepts verified receipts with bound
verdicts. The first command below freezes a batch and prints its batch ID and
wallet transaction. Repeating it returns the same request while that batch
awaits submission.

```sh
python tools/sepolia_setup.py prepare-anchor --config sepolia.json --public-dir "$PM_PUBLIC_DIR"
python tools/sepolia_setup.py confirm-anchor --config sepolia.json --public-dir "$PM_PUBLIC_DIR" --batch-id "$BATCH_ID" --tx-hash "$TX_HASH"
```

Submit the printed transaction from a wallet set to Base Sepolia. Use its
transaction hash with `confirm-anchor`. Repeat confirmation while pending.
The reader checks the chain, contract code, destination, calldata, zero
value, canonical block, exact event and Merkle path. Check the stored
publication with `tools/verify_manifest.py MANIFEST --sepolia-config sepolia.json
--public-dir DIR --rehash`.

The October pilot used an earlier, publisher-restricted contract. Its archived
records can be verified using the original public configuration.

## Verification scope

The app suite exercises offline wallet preparation, wrong-chain and altered-code
refusals, missing events, canonical confirmations and recovery after interrupted
batch finalization. The deployment checks use synthetic RPC receipts. The app
keeps the receipt objects in the configured public store. An anchor records
the batch digests, and the pinned native verifier checks the model proof.
