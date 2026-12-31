"""Pack the fixed-constituent GPU scan and a fresh CPU witness replay."""
from guard import HERE,ROOT,check
from package import refs,payload,pack
from stage_kaggle import stage
import json


def reference_pool():
    baseline=json.loads((ROOT/'best_world_record_code72.json').read_text())['rows']
    pool=json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    entries=[]
    for p in pool:
        if p['A12']<=336:
            rows=json.loads((ROOT/p['representative_file']).read_text())['rows']
            assert len(rows)==36 and all(len(x)==72 and set(x)=={'0','1'} for x in rows)
            entries.append(dict(A12=p['A12'],rows=rows))
    return json.dumps(dict(baseline=baseline,refs=entries),separators=(',',':'))


def sources():
    print(check())
    files=refs()|{p:(HERE/p).read_text() for p in ('remote.py','seeds.py','glue.cu','preselect.cpp','obstruction.py','shortened.cpp','cold.py','combine.py')}
    files['input.json']=payload()
    files['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    files['prior.json']=reference_pool()
    return files

if __name__=='__main__':
    pack(sources(),HERE/'combined.py','combine.py')
    stage('combined.py','kg_combined.py',3500)
