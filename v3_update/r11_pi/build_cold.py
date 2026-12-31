"""Prepare cold verification of winners and every earlier class at the same weights."""
import json,sys
from collect import completed_payload
from guard import check,HERE,ROOT
from package import refs,pack


def build(tag, gpu=False):
    a=completed_payload(tag); table=a['table']; seeds=a['split']
    out=[]
    for x in a['result']['saved']:
        i,rank,idx,score,*f=table['hits'][x['hit']]
        assert score==x['A12']
        s=seeds[i]
        out.append(dict(x, c=s['c'],e=s['e'],f=f))
    pool=json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    req={x['A12'] for x in out}
    against=[]
    for p in pool:
        if p['A12'] in req:
            rows=json.loads((ROOT/p['representative_file']).read_text())['rows']
            against.append(dict(A12=p['A12'],rows=rows))
    baseline=json.loads((ROOT/'best_world_record_code72.json').read_text())['rows']
    # Include the original projection and one minimum of each nonempty bank.
    samples={}
    for i,r,j,score,*f in table['hits']:
        key=(i,r)
        if key not in samples or score<samples[key][2]:samples[key]=[i,r,score,f]
    for i,r,n,score,dist in table['bins']:
        assert score==337 or samples[(i,r)][2]==score
    data=dict(baseline=baseline,known=[p['wl_hash'] for p in pool],against=against,codes=out,
              seeds=[{k:s[k] for k in ('e','c','f','a12','fixed')} for s in seeds],
              samples=list(samples.values()),recovery=table['recovery'])
    files=refs()|{p:(HERE/p).read_text() for p in ('cold.py','remote.py','seeds.py','obstruction.py','shortened.cpp')}
    files['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    if gpu:
        files['glue.cu']=(HERE/'glue.cu').read_text()
        files['expected.json']=json.dumps(table,separators=(',',':'))
        files['entry.py']='''import json
from pathlib import Path
from remote import checked,gpu_run
import cold
raw=checked(['nvidia-smi','--query-gpu=compute_cap,name','--format=csv,noheader']).splitlines()[0]
print('DEVICE',raw,flush=True)
arch='sm_'+raw.split(',')[0].strip().replace('.','')
checked(['nvcc','-std=c++17','-O3','-arch='+arch,'glue.cu','-o','glue'],110)
seeds=json.loads(Path('cold.json').read_text())['seeds']
for s in seeds:s['pure']=0
expected=json.loads(Path('expected.json').read_text())
for i,orig,pure,other in expected['recovery']:seeds[i]['pure']=pure
actual=json.loads(json.dumps(gpu_run(seeds)))
assert actual==expected
print('COLD_GPU_PARITY',len(actual['bins']),sum(b[2] for b in actual['bins']),flush=True)
cold.main()
'''
    files['cold.json']=json.dumps(data,separators=(',',':'))
    print('winners',len(out),'same-weight references',len(against))
    pack(files,HERE/('job_cold_gpu.py' if gpu else 'job_cold.py'),'entry.py' if gpu else 'cold.py')

if __name__=='__main__':
    print(check());build(sys.argv[1],'--gpu' in sys.argv)
