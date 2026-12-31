"""Cloud: partition all sub-264 bank entries by the exact tuple used in cold.py.
A tuple is an invariant, not a complete equivalence test. Matching tuples stay unresolved.
"""
from pathlib import Path
from collections import Counter,defaultdict
import json,shutil,subprocess
from cold import inv
from remote import checked,emit,pack_planes,extract,verify_hit
from seeds import expand


def rows_for(seeds,hit):
    i,rank,idx,score,*f=hit
    s=seeds[i];c=s['c']
    assert len(f)==36-2*c and (c,rank) in {(12,11),(12,12),(14,8)}
    return [format(w,'072b')[::-1] for w in [int(t,16) for t in s['e']]+[expand(t,c) for t in f]]


def low_counts(bins):
    return {(i,r,int(k)):v for i,r,n,best,d in bins for k,v in d.items() if int(k)<264}


def unpack_tuple(score,values):
    assert len(values)==72*72+score*4
    co=tuple(tuple(values[j:j+72]) for j in range(0,72*72,72))
    inter=tuple(tuple(values[j:j+4]) for j in range(72*72,len(values),4))
    n=tuple(sum(x[k] for x in inter)//2 for k in range(4))
    return score,n,co,inter


def recover(seeds,h):
    a=extract(rows_for(seeds,h),False)
    assert (a['A4'],a['A8'],a['A12'])==(0,0,h[3])
    return inv(a)


def main():
    src=json.loads(Path('census.json').read_text());seeds=src['seeds']
    raw=checked(['nvidia-smi','--query-gpu=compute_cap,name','--format=csv,noheader']).splitlines()[0]
    print('DEVICE',raw,flush=True)
    checked(['nvcc','-std=c++17','-O3','-arch=sm_'+raw.split(',')[0].strip().replace('.',''),'all_low.cu','-o','all_low'],120)
    for name in ('all_inv','extract','aut'):
        checked(['g++','-std=c++20','-O3','-march=native',name+'.cpp','-o',name])
    checked(['gcc','-std=c11','-O3','-march=native','exact_d16.c','-o','exact_d16'])
    with open('basis','w') as a,open('batch','w') as b:
        for i,s in enumerate(seeds):
            if s['c']!=12:continue
            e=[int(x,16) for x in s['e']]
            print(i,*e,file=a);print(i,s['a12'],*(pack_planes(w,12) for w in e),*s['f'],file=b)
    subprocess.run(['./all_low'],check=True,timeout=550)
    expect={(i,r):d for i,r,n,best,d in src['bins'] if r!=8};actual={}
    for line in Path('bins.txt').read_text().splitlines():
        i,r,*d=line.split();k=int(i),int(r);assert k not in actual
        actual[k]={p.split(':')[0]:int(p.split(':')[1]) for p in d}
        assert actual[k]==expect[k],k
    assert actual==expect
    subprocess.run(['./all_inv'],check=True,timeout=1550)
    counts={}
    for line in Path('counts').read_text().splitlines():
        i,r,s,n=map(int,line.split());assert (i,r,s) not in counts;counts[i,r,s]=n
    items={}
    with open('tuples') as f:
        for line in f:
            n,*hit=map(int,line.split());key=unpack_tuple(hit[3],list(map(int,next(f).split())))
            assert len(hit)==16 and key not in items and recover(seeds,hit)==key
            items[key]=dict(first=hit,counts=[0,n])
    assert sum(x['counts'][1] for x in items.values())==sum(counts.values())
    used=set()
    for h in src['hits14']:
        i,r,idx,score,*f=h;assert r==8 and h[3]<264 and (i,r,idx) not in used;used.add((i,r,idx))
        key=recover(seeds,h);items.setdefault(key,dict(first=h,counts=[0,0]))['counts'][0]+=1
        counts[i,r,score]=counts.get((i,r,score),0)+1
    assert counts==low_counts(src['bins'])
    print('CENSUS_PARTITION',sum(counts.values()),len(items),flush=True)
    old=defaultdict(list)
    for ref in src['prior']:
        a=extract(ref['rows'],False);assert (a['A4'],a['A8'],a['A12'])==(0,0,ref['A12'])
        old[inv(a)].append(ref['id'])
    known=set(src['known']);entries=[];codes=[];samples=[];unresolved=[]
    for key,x in items.items():
        score,n,co,inter=key;hit=x['first'];i,r,idx,_,*f=hit;j=len(entries)
        entries.append(dict(**x,N0246=n,against=old.get(key,[]),
                            co_rows=sorted(Counter(co).items()),word_rows=sorted(Counter(inter).items())))
        samples.append([i,r,score,f])
        if key in old:continue
        rows=rows_for(seeds,hit);a=extract(rows);b=verify_hit(rows,score)
        assert inv(a)==key and a['aut_certified'] and a['aut_order']%5==0
        assert all(a[k]==b[k] for k in ('wl_hash','aut_order','wl_orbits','aut_certified'))
        if a['wl_hash'] in known:unresolved.append(j);continue
        known.add(a['wl_hash']);s=seeds[i]
        codes.append(dict(hit=j,rows=rows,c=s['c'],e=s['e'],f=f,
                          **{k:a[k] for k in ('A12','wl_hash','aut_order','wl_orbits','aut_certified')}))
    print('CENSUS_NEW',len(codes),'unresolved',len(unresolved),flush=True)
    emit('census',dict(entries=entries,counts=[[i,r,s,v] for (i,r,s),v in sorted(counts.items())],
                       gpu=raw,banks=len(actual),unresolved=unresolved,codes=codes))
    fresh=Path('fresh');fresh.mkdir()
    for name in ('cold.py','remote.py','seeds.py','shortened.cpp','aut.cpp','extract.cpp','obstruction.py','drat.cpp','verify.py','exact_d16.c'):
        shutil.copyfile(name,fresh/name)
    data=dict(known=src['known'],codes=codes,baseline=src['baseline'],against=src['prior'],
              seeds=seeds,samples=samples,recovery=src['recovery'])
    (fresh/'cold.json').write_text(json.dumps(data,separators=(',',':')))
    subprocess.run(['python3','-B','-u','cold.py'],cwd=fresh,timeout=1000,check=True)
    print('CENSUS_COMPLETE',len(entries),len(codes),flush=True)

if __name__=='__main__':main()
