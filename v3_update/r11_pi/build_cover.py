"""Group exactly equal cost rows; include one actual A12=66 control per row type."""
from collect import completed_payload,run_data,lifecycle,HERE
import json,sys


def cover_source(search,cold):
    assert lifecycle(cold)['return_code']==0
    base=completed_payload(search);fresh=run_data(cold)
    assert fresh['blind']==base['table'] and fresh['cold']==base['cold']
    controls={}
    for i,r,idx,score,*f in base['table']['hits']:
        if r==11 and score==66:controls.setdefault(i,f)
    groups={}
    for x in fresh['relaxation']['rows']:
        if x['lower']>=66:continue
        assert x['lower']==x['base']==6 and x['source'] in controls
        groups.setdefault(tuple(x['delta']),[]).append(x['source'])
    rows=[dict(ids=ids,delta=list(delta),f=controls[ids[0]]) for delta,ids in groups.items()]
    assert sorted(len(x['ids']) for x in rows)==[1,51]
    return {'zero_cover.py':(HERE/'zero_cover.py').read_text(),
            'zero_check.py':(HERE/'lead_audit/zero_check.py').read_text(),
            'cover.json':json.dumps(rows,separators=(',',':'))}


if __name__=='__main__':
    # CPU fallback when no GPU can be allocated. Do not resubmit the GPU workload.
    from package import pack,refs,ROOT,check
    print(check());f=refs()|cover_source(sys.argv[1],sys.argv[2])
    f.update({p:(HERE/p).read_text() for p in ('seeds.py','remote.py','obstruction.py')})
    f['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    pack(f,HERE/'job_cover.py','zero_cover.py',240)
