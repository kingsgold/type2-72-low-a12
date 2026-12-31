"""Package only the declared representative matrices and numerical claims."""
import json
from package import refs,pack,check,HERE,ROOT
from stage_kaggle import stage


def cases(records):
    data=[]
    for rec in records:
        x=json.loads((HERE/rec['file']).read_text())
        assert len(x['rows'])==36 and all(len(r)==72 and set(r)<={'0','1'} for r in x['rows'])
        assert all(rec[k]==x[k] for k in ('aut_order','A12','pair_upper','N0246'))
        data.append({k:x[k] for k in ('rows','A12','N0246','aut_order','pair_upper')})
    return data


if __name__=='__main__':
    print(check());recs=json.loads((HERE/'verified.json').read_text())
    items=cases(recs)
    print('incidence cases',len(items),'residual',sum(x['pair_upper'] is None for x in items))
    src=refs()|{k:(HERE/k).read_text() for k in ('flag_replay.py','remote.py','seeds.py','obstruction.py')}
    src['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    src['flags.json']=json.dumps(items,separators=(',',':'))
    pack(src,HERE/'job_flags.py','flag_replay.py',900)
    stage('job_flags.py','kg_flags.py',900)
