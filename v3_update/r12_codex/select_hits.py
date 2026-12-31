"""Screen retained labelled constructions. A separate program rebuilds the evidence."""
from inputs import *
from collections import Counter,defaultdict
import concurrent.futures as cf
import tempfile,os
def counts(w,words):
    c=Counter((w&v).bit_count() for v in words)
    return c[0],c[2],c[4],c[6]
def fast(rows,s):
    with tempfile.TemporaryDirectory(dir='build') as d:
        mat=Path(d)/'g'
        mat.write_text('36 72\n'+'\n'.join(rows)+'\n')
        r=json.loads(subprocess.check_output(['build/extract',mat],timeout=15))
        assert [r[k] for k in ('A4','A8','A12')]==[0,0,s]
        words=[integer(w['word']) for w in r['w12']]
        inc=[[j for j in range(72) if w>>j&1] for w in words]
        co=[[0]*72 for _ in range(72)]
        for pts in inc:
            for i in pts:
                row=co[i]
                for j in pts:row[j]+=1
        byword=tuple(sorted(counts(w,words) for w in words))
        return s,tuple(sorted(tuple(sorted(r)) for r in co)),byword
def item(p):
    rows,s=p
    return fast(rows,s)
def saved():
    seeds=[list(map(int,line.split())) for line in Path('seeds.in').read_text().splitlines()]
    walk={i:g for i,s,b,g in get_walk()}
    for track in ('sweep','walk'):
        for line in Path(track+'.txt').read_text().splitlines():
            if not line.startswith('HIT '):continue
            i,mode,seq,s,*f=map(int,line.split()[1:])
            if track=='sweep':
                if seeds[i][0]==-1:continue
                rows=crows(seeds[i][3:],f)
            else:rows=wrows(f,walk[i])
            yield rows,s,dict(track=track,index=i,mode=mode,seq=seq,projection=f)
def run():
    hits=list(saved());scores={s for r,s,src in hits}
    print('SCREEN',len(hits),'scores',sorted(scores),flush=True)
    controls=[(matrix(p),s) for s,a,p in pool if s in scores]
    new=[]
    with cf.ProcessPoolExecutor(4) as ex:
        seen=set(ex.map(item,controls,chunksize=6))
        for (rows,s,src),key in zip(hits,ex.map(item,[(r,s) for r,s,src in hits],chunksize=6),strict=True):
            if key in seen:continue
            seen.add(key)
            n=[sum(r[i] for r in key[-1])//2 for i in range(4)]
            new.append(dict(rows=rows,A12=s,origin=src,N0246=n))
    new.sort(key=lambda d:(d['A12'],d['N0246']))
    files=[]
    for idx,d in enumerate(new):
        path=Path(f"codes/c{idx:04d}_w{d['A12']}.json")
        path.write_text(json.dumps(d,indent=1)+'\n')
        files.append(str(path))
    Path('screen.json').write_text(json.dumps(dict(retained=len(hits),known_compared=len(controls),witnesses=files),indent=1)+'\n')
    print('SELECTED',len(new),Counter(d['A12'] for d in new),flush=True)
if __name__=='__main__':run()
