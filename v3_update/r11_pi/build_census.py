"""Assemble the tuple census without uploading remote logs or prior result digests."""
import json,sys
from collections import Counter
from package import refs,pack
from guard import HERE,ROOT,check
from collect import completed_payload
from stage_kaggle import stage
from census import low_counts


def payload(tag):
    a=completed_payload(tag);t=a['table'];seeds=a['split']
    old=json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    prior=[];known=[x['wl_hash'] for x in old]
    for i,x in enumerate(old):
        if x['A12']>=264:continue
        rows=json.loads((ROOT/x['representative_file']).read_text())['rows']
        prior.append(dict(id='r10:'+str(i),rows=rows,A12=x['A12']))
    for x in a['result']['saved']:
        known.append(x['wl_hash'])
        if x['A12']<264:prior.append(dict(id=tag+':'+str(x['hit']),rows=x['rows'],A12=x['A12']))
    assert all(len(p['rows'])==36 and all(len(r)==72 and set(r)<={'0','1'} for r in p['rows']) for p in prior)
    assert len(set(known))==len(known)
    counts=low_counts(t['bins'])
    hits14=[h for h in t['hits'] if h[1]==8 and h[3]<264]
    assert Counter((h[0],h[1],h[3]) for h in hits14)=={k:v for k,v in counts.items() if k[1]==8}
    assert len({tuple(h[:3]) for h in hits14})==len(hits14)
    keys=('e','c','a12','f','fixed')
    return dict(base=tag,seeds=[{k:s[k] for k in keys} for s in seeds],bins=t['bins'],hits14=hits14,
                baseline=json.loads((ROOT/'best_world_record_code72.json').read_text())['rows'],
                prior=prior,known=known,recovery=t['recovery'])


if __name__=='__main__':
    print(check());data=payload(sys.argv[1])
    print('banks',len(data['bins']),'sub264',sum(low_counts(data['bins']).values()),'prior',len(data['prior']))
    files=refs()|{s:(HERE/s).read_text() for s in ('all_low.cu','glue.cu','all_inv.cpp','census.py','remote.py',
                                                   'seeds.py','cold.py','shortened.cpp','obstruction.py')}
    files['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    files['census.json']=json.dumps(data,separators=(',',':'))
    pack(files,HERE/'job_census.py','census.py',3450)
    stage('job_census.py','kg_census.py',3450)
