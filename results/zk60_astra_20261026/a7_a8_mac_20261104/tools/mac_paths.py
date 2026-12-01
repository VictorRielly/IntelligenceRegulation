from pathlib import Path
ROOT=Path(__file__).resolve().parents[4]
ASTRA=ROOT/'results/zk60_astra_20261026'
TOOLS=Path(__file__).resolve().parent
TINY=ASTRA/'a7_a8_recovery_20261104/checkpoint'
TINY_TOKENIZER=ASTRA/'app_decision_refresh_20261104/tokenizers/tokenizer.model'
LLAMA8=ASTRA/'a7_model_recovery_20261104/checkpoint'
FINEWEB=ASTRA/'a7_a8_corpus_recovery_20261104/data/fineweb.parquet'
LAMBADA=ASTRA/'a7_a8_corpus_recovery_20261104/data/lambada.parquet'
WIKITEXT=ROOT/'results/zk60_fidelity_parity_20261019/data/wikitext2'
