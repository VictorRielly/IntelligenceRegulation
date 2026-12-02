"""Render the serial phase rankings from the portable evidence record."""
import json,sys
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_bytes())
names={'W16R2':'3B W16R2','J':'3B J','J31':'8B J31'}
for key in ('W16R2','J','J31'):
    item=d['serial'][key]
    for side in ('prove','check'):
        m=item[side]['medians'];r=item['resources_ranked_by_phase'][side]
        print(f"### {names[key]} {'prover' if side=='prove' else 'verifier'}\n")
        print('| Rank | Wall, s | CPU, core-s | GPU busy, s |\n|---:|---|---|---|')
        for i in range(3):
            cols=[]
            for j,k in enumerate(('wall_s','process_cpu_s','gpu_busy_s')):
                if i>=len(r[k]):
                    cols.append('0 (CPU-only)' if i==0 and key!='J31' and j==2 else '—')
                    continue
                n=r[k][i];v=m['phases'][n][j]
                cols.append(f'{n} {v:.3f}')
            print('| {} | {} |'.format(i+1,' | '.join(cols)))
        print()
