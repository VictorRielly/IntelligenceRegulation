"""Bind each measured profile to the coordinator's reservation ledger entries."""
from pathlib import Path
import hashlib

def read_windows(ledger, measured):
    names={'J':'trained J serial crossover','J31':'synthetic J31 serial crossover',
           'W16R2':'W16R2 negative-control crossover','STREAM':'two-lane J31 A+B stream crossover'}
    if any(not r['admission']['guard']['ts_end'].startswith('2026-12-03T') for r in measured):
        return {}
    rows=ledger.read_text().splitlines()
    out={}
    for key,name in names.items():
        rec={}
        for kind,suffix in [('notice','timing NOTICE.'),('start','timing START'),('end','timing reservation END.')]:
            needle=' — Target 4 '+name+' '+suffix
            matches=[s for s in rows if s.startswith('GPT 6.2 Astra 2026-12-03T') and needle in s]
            if not matches:
                return {}
            rec[kind]=[dict(utc=s.split()[3],entry_sha256=hashlib.sha256(s.encode()).hexdigest()) for s in matches]
        assert len(rec['notice'])==len(rec['start'])==len(rec['end'])
        for a,b,c in zip(rec['notice'],rec['start'],rec['end']):
            assert a['utc'] < b['utc'] < c['utc']
        timings=[r['admission']['guard']['ts_end'] for r in measured if r.get('profile','STREAM')==key]
        assert len(timings)==4
        if not all(any(b['utc']<=t<=c['utc'] for b,c in zip(rec['start'],rec['end'])) for t in timings):
            return {}
        out[key]=rec
    note,=[s for s in rows if s.startswith('Claude (co-coordinator) 2026-12-03T13:42:54Z:')]
    assert 'git add' in note and 'before any START' in note
    out['J31']['coordinator_disclosure']=dict(utc='2026-12-03T13:42:54Z',entry_sha256=hashlib.sha256(note.encode()).hexdigest(),
        action='Light Git staging of 21 files at approximately 13:42:30Z, after NOTICE and before START.')
    return out
