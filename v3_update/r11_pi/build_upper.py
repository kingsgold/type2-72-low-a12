"""Complement of the audited c5y band. Preserve the exact c5y sources and
materialize only the changed bounds/timeouts in the new cloud snapshot.
"""
import json,sys
from collections import Counter
from collect import completed_payload,HERE
from guard import check,ROOT
from package import pack,refs
from stage_kaggle import stage


def counts(bins):
    return {(i,k,int(v)):n for i,k,_,_,d in bins for v,n in d.items() if 264<=int(v)<=336}


def replace_once(s,before,after):
    assert s.count(before)==1,before
    return s.replace(before,after)


def build(base,lower):
    a=completed_payload(base);t=a['table'];seeds=a['split']
    census=json.loads((HERE/f'lead_audit/census_{lower}.json').read_text())
    assert census['base']==base and census['all_passed']
    high=counts(t['bins']);scores={s for i,k,s in high};hits=[h for h in t['hits'] if h[1]==8 and 264<=h[3]<=336]
    assert len({tuple(h[:3]) for h in hits})==len(hits)
    assert Counter(tuple(h[:2]+h[3:4]) for h in hits)=={k:v for k,v in high.items() if k[1]==8}
    assert sum(high.values())+census['entries']==sum(n-d.get('337',0) for i,k,n,q,d in t['bins'])
    prior=[];pool=json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    known=[x['wl_hash'] for x in pool]
    for i,x in enumerate(pool):
        if x['A12'] not in scores:continue
        rows=json.loads((ROOT/x['representative_file']).read_text())['rows']
        assert len(rows)==36 and all(len(r)==72 and set(r)<={'0','1'} for r in rows)
        prior.append(dict(id='r10:'+str(i),A12=x['A12'],rows=rows))
    extra=list(a['result']['saved'])+[json.loads((HERE/y['file']).read_text()) for y in census['new_verified']]
    assert all(x['A12']<264 for x in extra)
    known.extend(x['wl_hash'] for x in extra);assert len(known)==len(set(known))
    keys=('e','c','a12','f','fixed')
    data=dict(base=base,lower=lower,seeds=[{k:s[k] for k in keys} for s in seeds],bins=t['bins'],hits14=hits,
              baseline=json.loads((ROOT/'best_world_record_code72.json').read_text())['rows'],
              prior=prior,known=known,recovery=t['recovery'])
    f=refs()|{s:(HERE/s).read_text() for s in ('all_low.cu','glue.cu','all_inv.cpp','census.py','remote.py',
                                               'seeds.py','cold.py','shortened.cpp','obstruction.py')}
    f['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    f['census.json']=json.dumps(data,separators=(',',':'))
    f['all_low.cu']=replace_once(f['all_low.cu'],'if(v>=264)continue;','if(v<264 || v>336)continue;')
    f['all_inv.cpp']=replace_once(f['all_inv.cpp'],'hit[3]>=0 && hit[3]<264','hit[3]>=264 && hit[3]<=336')
    s=f['census.py']
    for old,new in [('all sub-264 bank entries','all 264..336 bank entries'),('if int(k)<264','if 264<=int(k)<=336'),
                    ('h[3]<264','264<=h[3]<=336'),('timeout=1550','timeout=3550'),('timeout=1000','timeout=2950')]:
        s=replace_once(s,old,new)
    f['census.py']=s
    return f

if __name__=='__main__':
    print(check());files=build(*sys.argv[1:3]);data=json.loads(files['census.json'])
    print('upper',sum(counts(data['bins']).values()),'same score prior',len(data['prior']))
    pack(files,HERE/'job_upper.py','census.py',7760)
    stage('job_upper.py','kg_upper.py',7760)
