"""Bundle the fixed-slice LP and, optionally, its independent source sweep first."""
import sys,json
from collect import completed_payload,HERE
from package import pack,refs
from stage_kaggle import stage


def lp_source(tag):
    a=completed_payload(tag);t=a['table'];f={}
    for i,r,j,score,*rows in t['hits']:
        if r==11 and (i not in f or f[i][0]>score):f[i]=[score,rows]
    records=[]
    for i,r,n,score,dist in t['bins']:
        if r!=11:continue
        assert score==f.get(i,[337])[0]
        records.append(dict(id=i,e=a['split'][i]['e'],score=score,f=f.get(i,[337,[]])[1],extremes=t['recovery'][i][2:]))
    return {'lp.json':json.dumps(records,separators=(',',':'))}|{p:(HERE/p).read_text() for p in ('frame_lp.py','pair_cost.cpp')}

if __name__=='__main__':
    f=refs()|lp_source(sys.argv[1])|{p:(HERE/p).read_text() for p in ('remote.py','seeds.py')}
    pack(f,HERE/'job_lp.py','frame_lp.py',1700)
    stage('job_lp.py','kg_lp.py',1700)
