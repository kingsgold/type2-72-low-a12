"""Orthogonal orbit changes, followed by the 66-class delta frame search."""
from pathlib import Path
from collections import Counter
import json,subprocess,time
from remote import checked,emit,candidates
from seeds import rref,rotate,expand,span,projection


def rank12(parents,targets):
    banks=[]; samples=[]
    for line in Path('rank12').read_text().splitlines():
        tag,*fields=line.split()
        if tag=='BIN':
            i,r,n,best=map(int,fields[:4]);dist={p.split(':')[0]:int(p.split(':')[1]) for p in fields[4:]}
            assert r==12 and i==len(banks) and n==sum(dist.values())==4328052 and min(map(int,dist))==best
            banks.append([n,best,dist])
        else:
            i,r,idx,score,*f=map(int,fields)
            assert tag=='HIT' and i==len(banks)-1 and r==12 and len(f)==12
            if i and score<=306:samples.append([*targets[i-1],idx,score,0,*f])
    assert len(banks)==len(targets)+1 and banks[0]==parents[0]['bank12']
    for k,(_,best,_) in enumerate(banks[1:]):
        if best<=306:assert any(x[:2]==targets[k] and x[3]==best for x in samples)
    return banks, samples


def replay(e,v):
    assert projection(v,12)==0 and 0<v<1<<60 and v.bit_count()%4==0
    m=[v]
    for _ in range(4):m.append(rotate(m[-1],12))
    assert all((x&v).bit_count()%2==0 for x in m) and rotate(m[-1],12)==v
    def act(t):
        x=t
        for y in m:
            if (y&t).bit_count()%2:x^=y
        return x
    assert all(act(act(x))==x for x in e)
    new=rref([act(x) for x in e],60)
    assert len(new)==24 and new!=e and rref([rotate(x,12) for x in new],60)==new
    return new


def main():
    start=time.monotonic()
    source=json.loads(Path('input.json').read_text())
    params=json.loads(Path('motion.json').read_text())
    if params.get('host'):
        raw='cloud host CPU (OpenMP)';print('DEVICE',raw,flush=True)
        checked(['g++','-O3','-march=native','-std=c++20','-fopenmp','host_frames.cpp','-o','frames'],135)
    else:
        raw=checked(['nvidia-smi','--query-gpu=compute_cap,name','--format=csv,noheader']).splitlines()[0]
        print('DEVICE',raw,flush=True)
        arch='sm_'+raw.split(',')[0].strip().replace('.','')
        checked(['nvcc','-O3','-std=c++17','-arch='+arch,'frames.cu','-o','frames'],135)
        print('NVCC OK',flush=True)
    parents=params['parents']
    with open('basis','w') as out:
        for i,s in enumerate(parents):
            print(i,s['min11'],s['pure'],*(int(y,16) for y in s['e']),file=out)
    subprocess.run(['./frames','basis','motion',str(params['limit']),str(params['seconds']),str(params['rng'])],
                   check=True,timeout=params['seconds']+(900 if params.get('host') else 420))
    good=[];ctrl=[];totals=None;profile=None;targets=[]
    for line in Path('motion').read_text().splitlines():
        tag,*bits=line.split()
        if tag=='CTRL':ctrl.append(list(map(int,bits)))
        elif tag=='TOTAL':totals=list(map(int,bits[:4]))+[float(bits[4])]
        elif tag=='PROFILE':profile=list(map(int,bits))
        elif tag=='TARGET':targets.append(list(map(int,bits)))
        else:
            assert tag=='MOVE';good.append(list(map(int,bits)))
    assert ctrl==[[i,p['min11'],p['pure']] for i,p in enumerate(parents)] and totals and totals[2]==len(good)
    short,thirty,uniform,distinct=profile
    assert len(targets)==distinct<=min(128,uniform) and uniform<=thirty<=totals[0]-short
    banks,extra=rank12(parents,targets)
    print('FRAME_PROFILE',profile,'FULL_CONTROL_OK',len(extra),flush=True)
    assert totals[0]>0 and totals[1]+len(good)<=totals[0]
    assert totals[3]==min((x[3] for x in good),default=337)
    print('FRAME_TOTAL',totals,flush=True)
    seen=set();seeds=[];hits=[];maps=[]
    queue=[(11,x) for x in good]+[(12,x) for x in extra]
    for r,entry in sorted(queue,key=lambda p:(p[1][3],-p[0],p[1][4],p[1][2])):
        par,v,idx,score,lb,*f=entry
        key=(par,v,r,idx if r==12 else None)
        if key in seen:continue
        seen.add(key)
        if len(hits)>=4096 and score>60:break
        e=replay([int(y,16) for y in parents[par]['e']],v)
        a=len(seeds);seeds.append(dict(c=12,e=[hex(x) for x in e]))
        hits.append([a,r,idx,score,*f]);maps.append([par,v,idx,lb])
    meta=dict(totals=totals,ctrl=ctrl,histogram=dict(Counter(x[3] for x in good)),selected=len(hits),gpu=raw,
              profile=profile,targets=targets,banks12=banks)
    emit('motion',meta)
    for name in ('preselect','aut','extract'):
        checked(['g++','-O3','-march=native','-std=c++20',name+'.cpp','-o',name])
    checked(['gcc','-O3','-march=native','exact_d16.c','-o','exact_d16'])
    result=candidates(seeds,dict(hits=hits),source['known']+params['prior_wl'])
    # Replay every save and keep up to 24 directly scored probes, even if all were duplicates.
    probes=set(range(min(len(hits),24)))|{x['hit'] for x in result['saved']}
    remap={old:n for n,old in enumerate(sorted(probes))}
    for x in result['saved']:x['hit']=remap[x['hit']]
    subset=[];records=[];bins=[];paths=[]
    for j in sorted(probes):
        i=remap[j]; s=seeds[j];_,r,idx,score,*f=hits[j]
        s.update(f=f,a12=score,fixed=sum(expand(t,12).bit_count()==12 for t in span(f)))
        subset.append(s);records.append([i,r,idx,score,*f]);paths.append(maps[j])
        bins.append([i,r,1,score,{score:1}])
    checked(['g++','-std=c++20','-march=native','-O3','shortened.cpp','-o','shortened'])
    payload=''.join(str(i)+' '+' '.join(str(int(r,16)) for r in s['e'])+'\n' for i,s in enumerate(subset))
    proc=subprocess.run(['./shortened'],input=payload,text=True,capture_output=True,timeout=120,check=True)
    recovered=[]
    for line in proc.stdout.splitlines():
        i,pure,a48,a52,a56=map(int,line.split())
        if records[i][1]==11:assert a52==a56==0
        else:assert pure==30
        recovered.append([i,subset[i]['a12'],pure,337 if a52 or a56 else min(a48,337)])
    assert len(recovered)==len(subset)
    emit('split',subset);emit('table',dict(hits=records,bins=bins,recovery=recovered,transforms=paths))
    result.update(gpu=raw,elapsed_s=round(time.monotonic()-start,2));emit('result',result)
    print('R11_COMPLETE',flush=True)

if __name__=='__main__':main()
