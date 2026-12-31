"""Compare all scores and retained projections on the overlapping CPU/GPU banks."""
import json,sys
from collections import Counter
from collect import HERE,run_data,save


def split_key(s):
    return s['source'],s['c'],tuple(s['order']),tuple(s['e']),tuple(s['f'])


def compare(cpu,gpu):
    a=run_data(cpu);b=run_data(gpu)
    idx={split_key(s):i for i,s in enumerate(b['split'])}
    assert len(idx)==len(b['split'])
    mapped={i:idx[split_key(s)] for i,s in enumerate(a['split'])}
    t=a['table'];u=b['table'];counts={}
    for name in ('recovery','bins','hits'):
        old=[[mapped[x[0]]]+x[1:] for x in t[name]]
        new=[x for x in u[name] if x[0] in mapped.values()]
        if sorted(old)!=sorted(new):
            raise ValueError((name,'first different entry',next((x,y) for x,y in zip(sorted(old),sorted(new),strict=True) if x!=y)))
        counts[name]=len(old)
    return dict(cpu=cpu,gpu=gpu,bank_entries=sum(v[2] for v in t['bins']),matched=counts,
                cpu_subset_mapping=mapped,exact_match=True)

if __name__=='__main__':
    result=compare(*sys.argv[1:3]);print(result);save(HERE/'lead_audit/overlap.json',result)
