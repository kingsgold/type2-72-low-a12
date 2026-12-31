"""Colab only. Inputs: binary matrices and integer reference invariants, no credentials."""
from pathlib import Path
import base64, collections, json, os, re, subprocess, time, zlib
from seeds import decompose, expand, group, rref


def emit(name,obj):
    data=base64.b64encode(zlib.compress(json.dumps(obj,separators=(',',':')).encode(),9)).decode()
    for i in range(0,len(data),6000):
        print(f'R11:{name}:{i}:{data[i:i+6000]}:END',flush=True)
    print('BLOCK',name,len(data),flush=True)


def checked(cmd,limit=90):
    p=subprocess.run(cmd,capture_output=True,text=True,timeout=limit)
    if p.returncode:
        raise RuntimeError((cmd[0],p.returncode,p.stdout[-500:],p.stderr[-2500:]))
    return p.stdout.strip()


def compile_tools():
    if Path('highmem').exists():
        raw='Colab CPU standard' if Path('standard').exists() else 'Colab CPU high-RAM'
    else:
        raw=checked(['nvidia-smi','--query-gpu=compute_cap,name','--format=csv,noheader']).splitlines()[0]
        arch='sm_'+raw.split(',')[0].strip().replace('.','')
    print('DEVICE',raw,flush=True)
    import obstruction
    checked(['g++','-std=c++20','-O2','drat.cpp','-o','drat_check'])
    print(checked(['./drat_check','--self-test']),flush=True)
    emit('parity',obstruction.check('./drat_check'))
    if Path('highmem').exists():
        checked(['g++','-std=c++20','-O3','-march=native','-fopenmp','-x','c++','glue.cu','-o','glue'])
    else:
        checked(['nvcc','-std=c++17','-O3','-arch='+arch,'glue.cu','-o','glue'],110)
        print('NVCC OK',flush=True)
    for binary in ('extract','aut','preselect'):
        checked(['g++','-std=c++20','-O3','-march=native',binary+'.cpp','-o',binary])
    checked(['gcc','-std=c11','-O3','-march=native','exact_d16.c','-o','exact_d16'])
    baseline=checked(['python3','-B','verify.py','--self-test'])
    assert 'SELF_TEST_PASS' in baseline
    print('BASELINE',baseline,flush=True)
    return raw


def extract(rows,aut=True):
    Path('matrix.txt').write_text('36 72\n'+'\n'.join(rows)+'\n')
    return json.loads(checked(['./extract']+(['--with-aut'] if aut else [])+['matrix.txt']))


def split_all(roots):
    out=[]
    for i,p in enumerate(roots):
        a=extract(p['rows'])
        assert a['aut_certified'] and a['wl_hash']==p['wl_hash'], (i,a['wl_hash'],p['wl_hash'])
        if not i%40:print('SPLIT progress',i,flush=True)
        out.extend(decompose(p,p['rows'],a))
    out.sort(key=lambda e:(e['a12'],-e['c']))
    if Path('highmem').exists():
        # Bounded fallback: prioritize both 66s, all 14-cycle parents and the odd groups.
        out=[s for s in out if s['c']==14 or s['a12']<=198 or s['aut']%2]
        if Path('standard').exists():
            out=[s for s in out if s['a12']==66 or (s['aut']%2 and s['a12']<=282)]
    print('SPLIT',len(out),collections.Counter(x['c'] for x in out),flush=True)
    return out


def pack_planes(x,c):
    assert x>>(5*c)==0 and all((x>>(5*i)&31).bit_count()%2==0 for i in range(c))
    return sum((x>>(5*i+j)&1)<<(16*j+i) for j in range(4) for i in range(c))


def gpu_run(seeds):
    with open('batch','w') as out:
        for i,s in enumerate(seeds):
            print(i,s['c'],s['a12'],*(pack_planes(int(x,16),s['c']) for x in s['e']),*s['f'],file=out)
    subprocess.run(['./glue','batch','results','--sym-layers','1'],check=True,timeout=720)
    bins=[]; recovery=[]; hits=[]
    for line in Path('results').read_text().splitlines():
        tag,*parts=line.split()
        if tag=='RECOVER':
            idx,a,pure,other=map(int,parts)
            assert (a,pure)==(seeds[idx]['a12'],seeds[idx]['pure'])
            recovery.append([idx,a,pure,other])
        elif tag=='BIN':
            idx,rank,n,best=map(int,parts[:4]); dist=dict(tuple(map(int,p.split(':'))) for p in parts[4:])
            assert sum(dist.values())==n and min(dist)==best
            bins.append([idx,rank,n,best,dist])
        else:
            assert tag=='HIT'
            hits.append(list(map(int,parts)))
    for i,s in enumerate(seeds):
        if not any(b[0]==i and s['a12'] in b[4] for b in bins):
            print('MISSING_PARENT',i,s['a12'],[b[1:4] for b in bins if b[0]==i],flush=True)
    print('CPU_DONE' if Path('highmem').exists() else 'GPU_DONE',len(recovery),'bins',len(bins),'tests',sum(b[2] for b in bins),'best',min(b[3] for b in bins),'retained',len(hits),flush=True)
    return dict(bins=bins,recovery=recovery,hits=hits)


def verify_hit(rows,score):
    Path('code.json').write_text(json.dumps({'rows':rows}))
    line=checked(['python3','-B','verify.py','--score','code.json'])
    assert line==f'TYPEII_72_SCORE k=36 A4=0 A8=0 A12={score} d={12 if score else 16}',line
    if not score: assert 'EXACT_CODE72_EXTREMAL_PASS' in checked(['python3','-B','verify.py','code.json'])
    b=json.loads(checked(['./aut','--verify-aut','code.json']))
    assert b['A4']==b['A8']==0 and b['A12']==score
    return b


def candidates(seeds,table,known):
    hits=table['hits']; used=set(known); saved=[]; checked_hits=0; aut_c=collections.Counter()
    # Round-robin by score/parent and rank. This is a witness sampler, not a classification.
    queues=collections.defaultdict(list)
    for j,h in enumerate(hits):queues[h[3],h[0],h[1]].append(j)
    schedule=sorted((0 if score<=60 else 1 if score<264 else 2,order,score,i,rank,j)
                    for (score,i,rank),q in queues.items() for order,j in enumerate(q))
    def matrix(j):
        h=hits[j]; s=seeds[h[0]];f=h[4:]
        w=[int(v,16) for v in s['e']]+[expand(x,s['c']) for x in f]
        assert len(w)==36 and len(rref(w))==36
        return [format(x,'072b')[::-1] for x in w]
    shortlist=[]; tested=set(used)
    for off in range(0,len(schedule),128):
        batch=schedule[off:off+128]
        if off>=4096 and batch[0][0]>0:break
        batch_in=''.join(str(j)+'\n'+'\n'.join(matrix(j))+'\n' for *_,j in batch)
        proc=subprocess.run(['./preselect'],input=batch_in,text=True,capture_output=True,timeout=145,check=True)
        for item,line in zip(batch,proc.stdout.splitlines(),strict=True):
            js,w,key=line.split(); j=int(js); checked_hits+=1
            assert j==item[-1] and int(w)==hits[j][3]
            if key not in tested:
                shortlist.append(item);tested.add(key)
        if not off%512:print('SCREENED',checked_hits,len(shortlist),flush=True)
    print('SHORTLIST',checked_hits,len(shortlist),flush=True)
    for tier,order,score,i,rank,j in shortlist:
        if tier and len(saved)>=140:break
        if tier==2 and len(saved)>=50:break
        h=hits[j]; rows=matrix(j);a=extract(rows,score>0)
        assert (a['A4'],a['A8'],a['A12'])==(0,0,score),(h,a['A12'])
        if score:
            if a['wl_hash'] in used:continue
            assert a['aut_certified'] and a['aut_order']%5==0
            if score>264 and a['aut_order'] not in (5,15):continue
        b=verify_hit(rows,score)
        if score:
            assert all(a[k]==b[k] for k in ('wl_hash','aut_order','aut_certified','wl_orbits'))
            group(a['aut_generators'],a['aut_order'])
        used.add(b['wl_hash']);aut_c[b['aut_order']]+=1
        saved.append(dict(hit=j, rows=rows, wl_hash=b['wl_hash'],aut_order=b['aut_order'],
                          A12=score,wl_orbits=b['wl_orbits'],aut_certified=b['aut_certified']))
        if len(saved)<=8: print('CANDIDATE',i,score,b['aut_order'],flush=True)
    print('NOVEL',len(saved),'aut',aut_c,'screened',checked_hits,flush=True)
    return dict(saved=saved,screened=checked_hits)


def main():
    start=time.monotonic()
    source=json.loads(Path('input.json').read_text())
    raw=compile_tools()
    seeds=split_all(source['parents']);emit('split',seeds)
    table=gpu_run(seeds); emit('table',table)
    assert all(any(b[0]==i and s['a12'] in b[4] for b in table['bins']) for i,s in enumerate(seeds))
    results=candidates(seeds,table,source['known'])
    results['gpu']=raw;results['elapsed_s']=round(time.monotonic()-start,2)
    emit('result',results)
    print('R11_COMPLETE',flush=True)

if __name__=='__main__':main()
