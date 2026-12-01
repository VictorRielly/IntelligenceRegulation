"""Pin public, pretokenized Llama 3 T128 inputs, the trained refit and the frozen prediction."""
from decimal import Decimal
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
B3 = REPO/'results/zk60_sol_20261105_w16r3/b3'
EXPORT = B3/'d78-trained-8b-channel-refit474'
RECOVERY = HERE.parent/'a7_model_recovery_20261104'
CHECKPOINT = RECOVERY/'checkpoint'
MLX_PY = Path.home()/'venvs/mlx/bin/python'
SOURCE_SHA = '7095d887a200a819a9d4167093c45577e1cdd4580835a5669fb24da9d0e2d1d0'
PROFILE_SHA = 'd4a27934408d7d23f05e70e6754de57ae3d4ba5c588e93a561cc3f870216e2bd'
HEAD_SHA = '8c7141e5b4745ce52e67e2d201337be984f1d1d989cfa12664093da36bba34f7'
TABLES_SHA = '6eb37a45f9f88b32fd129713669b48a4fe5753f3526f3486211ba4c54ecdc45a'
LICENSE_SHA = '475211637354ce4c14b9c3dacccbefbaba735fe1b0db97d6c4fd11cd1356819f'
TOKENIZER_SHA = 'e134af98b985517b4f068e3755ae90d4e9cd2d45d328325dc503f1c6b2d06cc7'
PREDICTION = B3.parent/'b6b/classifier/d84/D86_DENSE_WIDTH_SCALING_SCREEN.txt'
PREDICTION_SHA = '3202ecbd0c49159e4eb611b1a7128dfe394d433e5f6f11830a02d49db747c522'
BLOCK = 'hashline-zk-mr1/private-block-llama-3-8b-t128-lh-w16r2/2'
LANES = int(os.environ['CLAUDE_8B_LANES'])  # outside the frozen protocol: the only intended change
LABEL = f'claude-8blanes-{LANES}-d86-8b-'
SCHEDULE = dict(prover_lanes=LANES,fork_workers=6,seal_pool=8,witness_budget_gib=32,
                shared_blocks=True,bounds_ahead=True,fused_rs=True,sparse_fold=True,oracle=False)
ENDPOINT = dict(positions=128,output_row=127,layers=32,vocabulary=128256,decision='full-vocabulary greedy argmax')
WEIGHTS = ('wq','wk','wv','wo','wg_t','wu_t','wd_t')

def need(condition, message):
    if not condition:
        raise ValueError(message)

def read(path):
    return json.loads(path.read_bytes())

def digest(path):
    with path.open('rb') as f:
        h=sha256()
        for chunk in iter(lambda:f.read(4*1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()

def prompt_digest(ids):
    need(len(ids)==128 and ids[0]==128000 and all(type(i) is int and 0<=i<128256 for i in ids),'Llama 3 T128 token IDs')
    return sha256(struct.pack('<128I',*ids)).hexdigest()

def tokenize():
    from tokenizers import Tokenizer
    need(digest(CHECKPOINT/'LICENSE')==LICENSE_SHA and digest(CHECKPOINT/'tokenizer.json')==TOKENIZER_SHA,'public text and tokenizer identities')
    tokens=Tokenizer.from_file(str(CHECKPOINT/'tokenizer.json')).encode((CHECKPOINT/'LICENSE').read_text(),add_special_tokens=False).ids
    need(len(tokens)>=8*127,'eight complete public token windows')
    return [[128000]+tokens[i:i+127] for i in range(0,8*127,127)]

def workload():
    prompts=json.loads(subprocess.check_output([MLX_PY,'-IB',__file__,'tokenize']))
    hashes=[prompt_digest(p) for p in prompts]
    need(len(set(hashes))==8,'eight distinct public prompts')
    order=[i%8 for i in range(54)]
    sequence=sha256(b''.join(bytes.fromhex(hashes[i]) for i in order)).hexdigest()
    return dict(prompts=prompts,request_order=order,prompt_sha256=hashes,sequence_sha256=sequence,
                warm=6,timed=48,positions_per_request=128,source_text_sha256=LICENSE_SHA,tokenizer_sha256=TOKENIZER_SHA)

def admission(full=False):
    source_path=RECOVERY/'evidence/source.json'
    profile_path=EXPORT/'profile.json'
    tables=EXPORT/'token_io'
    need(digest(source_path)==SOURCE_SHA and digest(profile_path)==PROFILE_SHA and digest(PREDICTION)==PREDICTION_SHA,'pinned BF16, trained export and prediction')
    source,profile=read(source_path),read(profile_path)
    original={k:v['sha256'] for k,v in source['files'].items() if k.endswith('.safetensors')}
    need(len(original)==4 and profile['model']['shards_sha256']==original and source['revision']==profile['model']['revision'] and
         profile['model']['repo']==source['model'],'same base checkpoint for both arms')
    for name,info in source['files'].items():
        f=CHECKPOINT/name
        need(f.stat().st_size==info['size'] and (not full and name in original or digest(f)==info['sha256']), 'checkpoint file '+name)
    cfg=read(CHECKPOINT/'config.json')
    shape=(cfg['num_hidden_layers'],cfg['hidden_size'],cfg['intermediate_size'],cfg['num_attention_heads'],cfg['num_key_value_heads'],cfg['vocab_size'])
    need(shape==(32,4096,14336,32,8,128256) and cfg['tie_word_embeddings'] is False and cfg['torch_dtype']=='bfloat16','original Llama geometry and separate head')
    index=read(CHECKPOINT/'model.safetensors.index.json')['weight_map']
    need(len(index)==291 and index['lm_head.weight'] in original and index['model.embed_tokens.weight'] in original,'original embedding and full head')
    need(profile['schema']=='zk60-trained-profile-export/2' and profile['accuracy_stack']=='low-h24-v1' and profile['T']==128 and
         [r['layer'] for r in profile['layers']]==list(range(32)), 'schema-v2 LowH24 refit and 32 trained layers')
    seen=set()
    count=0
    for layer in profile['layers']:
        folder=EXPORT/layer['dir']
        need(folder.name==f"layer_{layer['layer']:02d}" and digest(folder/'manifest.json')==layer['manifest_sha256'],'trained layer manifest')
        arrays=read(folder/'manifest.json')['arrays']
        matrices=tuple(arrays[name]['sha256'] for name in WEIGHTS)
        need(matrices not in seen and len(set(matrices))==7,'distinct trained matrices across layers')
        seen.add(matrices)
        for info in arrays.values():
            f=folder/info['file']
            width={'int8':1,'int16':2,'int32':4,'int64':8,'uint8':1,'uint16':2,'uint32':4}[info['dtype']]
            size=width
            for n in info['shape']:
                size*=n
            need(f.is_file() and f.stat().st_size==size and (not full or digest(f)==info['sha256']),'trained array '+f.name)
            count+=1
    need(digest(tables/'head_manifest.json')==HEAD_SHA and digest(tables/'token_io.json')==TABLES_SHA,'trained endpoint identities')
    head,table=read(tables/'head_manifest.json'),read(tables/'token_io.json')
    endpoint_hashes={}
    for filename,info,length in [('embedding_int16.bin',table['embedding_table'],128256*4096*2),
                                 ('head_int8_perrow.bin',head['head_int8_perrow.bin'],128256*4096),
                                 ('head_mult12.bin',head['head_mult12.bin'],128256*8)]:
        f=tables/filename
        need(f.stat().st_size==length and (not full or digest(f)==info['sha256']),'complete '+filename)
        endpoint_hashes[filename]=info['sha256']
    return dict(checkpoint_revision=source['revision'],shard_sha256=original,trained_export_profile_sha256=PROFILE_SHA,
                trained_layers=len(seen),trained_arrays=count,endpoint_sha256=endpoint_hashes,full_weight_bytes_rehashed=full)

def classify(raw, proof):
    raw,proof=Decimal(str(raw)),Decimal(str(proof))
    need(all(v.is_finite() and v>0 for v in (raw,proof)), 'finite positive component rates')
    ratio=raw/proof
    checks=dict(raw=1246<=raw<=1870,proof=Decimal('33.7')<=proof<=Decimal('43.1'),factor=29<=ratio<=56)
    return dict(raw_positions_per_s=float(raw),proved_positions_per_s=float(proof),factor=float(ratio),
                in_frozen_bands=checks,quantitative_pass=all(checks.values()),direction_refuted=ratio>=Decimal('70.9'))

if __name__=='__main__' and sys.argv[1:]==['tokenize']:
    print(json.dumps(tokenize()))
