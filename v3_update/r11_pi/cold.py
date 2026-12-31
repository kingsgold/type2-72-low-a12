"""Standalone Colab cold replay of the saved witnesses and their comparison set."""
import collections, json, subprocess
from pathlib import Path
import obstruction
from remote import checked, emit, extract, verify_hit
from seeds import group, perm, rref, expand


def verify_space(rows,generators):
    a=[int(x[::-1],2) for x in rows]
    rr=rref(a)
    assert len(rr)==len(a)==36
    assert all(x.bit_count()%4==0 and all((x&y).bit_count()%2==0 for y in a) for x in a)
    for p in generators:
        assert sorted(p)==list(range(72))
        assert rref([perm(x,p) for x in a])==rr


def inv(a):
    # Exact integer invariants, no digest comparison.  Coordinates and words both unordered.
    words=[int(x['word'][::-1],2) for x in a['w12']]
    assert len(set(words))==len(words)==a['A12']
    masks=[sum(((w>>i)&1)<<j for j,w in enumerate(words)) for i in range(72)]
    assert all(x.bit_count()*6==len(words) for x in masks)
    co=tuple(sorted(tuple(sorted((x&y).bit_count() for y in masks)) for x in masks))
    inter=[]
    for w in words:
        v=[0]*13
        for t in words:v[(w&t).bit_count()]+=1
        assert v[12]==1 and sum(v[::2])==len(words) and v[8]+v[10]==0
        inter.append(tuple(v[:8:2]))
    n=tuple(sum(x[i] for x in inter)//2 for i in range(4))
    assert sum(n)==len(words)*(len(words)-1)//2
    return len(words),n,co,tuple(sorted(inter))


def pair_bound(a):
    # Independent upper bound by individualizing successive points in the pair matrix.
    # Any stabilizer preserves all successive colors. A discrete coloring closes the chain.
    words=[int(x['word'][::-1],2) for x in a['w12']]
    incidence=[sum(((w>>i)&1)<<j for j,w in enumerate(words)) for i in range(72)]
    co=[[ (x&y).bit_count() for y in incidence] for x in incidence]
    labels=[0]*72;bound=1
    while True:
        signatures=[(labels[i],tuple(sorted(zip(labels,row)))) for i,row in enumerate(co)]
        index={k:i for i,k in enumerate(sorted(set(signatures)))}
        new=[index[k] for k in signatures]
        if len(index)>len(set(labels)):
            labels=new;continue
        if len(index)==72:return bound
        sizes=collections.Counter(new)
        n,cl=min((n,cl) for cl,n in sizes.items() if n>1)
        bound*=n
        if bound>a['aut_order']:return None
        labels=new;labels[labels.index(cl)]=len(index)


def reject(rows):
    Path('bad.json').write_text(json.dumps({'rows':rows}))
    Path('bad.txt').write_text('36 72\n'+'\n'.join(rows)+'\n')
    result=[]
    for args in [['python3','-B','verify.py','--score','bad.json'],['./aut','--verify-aut','bad.json'],['./extract','bad.txt']]:
        p=subprocess.run(args,capture_output=True,text=True,timeout=20)
        assert 0<p.returncode<10,(args,p.returncode,p.stderr[:120])
        result.append(p.returncode)
    return result


def controls(rows):
    bad=rows.copy();bad[0]=('0' if bad[0][0]=='1' else '1')+bad[0][1:]
    rank=rows[:-1]+rows[:1]
    # Exchange a one and a zero in a single row: weight is unchanged, Gram matrix is not.
    gram=rows.copy();t=list(rows[0])
    i,j=next((i,j) for i in range(72) for j in range(i) if t[i]!=t[j] and any(x[i]!=x[j] for x in rows[1:]))
    t[i],t[j]=t[j],t[i];gram[0]=''.join(t)
    return dict(flipped_bit=reject(bad),rank_defect=reject(rank),nonorthogonal=reject(gram))


def shortened(data):
    checked(['g++','-std=c++20','-O3','-march=native','shortened.cpp','-o','shortened'])
    items={i:s for i,s in enumerate(data['seeds']) if s['c']==12}
    batch=''.join(str(i)+' '+' '.join(str(int(r,16)) for r in s['e'])+'\n' for i,s in items.items())
    proc=subprocess.run(['./shortened'],input=batch,text=True,capture_output=True,timeout=95,check=True)
    out=[]
    for line in proc.stdout.splitlines():
        i,pure,complement,a52,a56=map(int,line.split())
        other=337 if a52 or a56 else min(337,complement)
        assert data['recovery'][i]==[i,items[i]['a12'],pure,other]
        assert (pure+complement)%5==0
        z=(pure+complement)//5
        out.append([i,pure,complement,a52,a56,z,6+30*((z+2)//4)])
    assert [x[0] for x in out]==list(items)
    return out


def replay_slices(data):
    originals=[[i,0,s['a12'],s['f']] for i,s in enumerate(data['seeds'])]
    census=[]; totals=collections.Counter()
    for i,rank,score,f in originals+data['samples']:
        s=data['seeds'][i]; c=s['c']
        rows=[format(t,'072b')[::-1] for t in [int(y,16) for y in s['e']]+[expand(u,c) for u in f]]
        a=extract(rows,False)
        assert (a['A4'],a['A8'],a['A12'])==(0,0,score)
        if rank:
            b=verify_hit(rows,score)
            assert all(a[k]==b[k] for k in ('A4','A8','A12'))
        totals[rank]+=1
        if c!=12:continue
        counts=collections.Counter();fixed=collections.Counter()
        for w in a['w12']:
            word=w['word'];h=word[60:].count('1')
            if all(len(set(word[j:j+5]))==1 for j in range(0,60,5)):fixed[h]+=1
            else:counts[h]+=1
        if not rank:assert sum(fixed.values())==s['fixed']
        if not fixed[12]:
            assert rank!=11
            continue
        assert rank!=12 and set(fixed)<={2,12} and fixed[12]==1
        assert set(counts)<={0,2,4,6} and all(x%5==0 for x in counts.values()) and counts[6]%10==0
        z,u,v,w=counts[0]//5,counts[2]//5,counts[4]//5,counts[6]//10
        idx,orig,pure,other=data['recovery'][i]
        assert idx==i and counts[0]==pure+other and z==1+v+4*w
        assert score==1+fixed[2]+5*(z+u+v+2*w)
        assert 2*u+4*v+12*w<=12*((score//6-1)//5)
        assert score>=6+30*((z+2)//4)
        census.append([i,rank,score,fixed[2],z,u,v,w])
    print('COLD_SLICES',dict(totals),'fixed-dodecad',len(census),flush=True)
    return dict(samples=dict(totals),fixed_dodecad=census,shortened=shortened(data))


def main():
    data=json.loads(Path('cold.json').read_text())
    for name in ('aut','extract','drat'):
        checked(['g++','-std=c++20','-O3','-march=native',name+'.cpp','-o',name])
    checked(['gcc','-std=c11','-O3','-march=native','exact_d16.c','-o','exact_d16'])
    baseline=checked(['python3','-B','verify.py','--self-test'])
    assert baseline.startswith('SELF_TEST_PASS')
    drat_self=checked(['./drat','--self-test']); assert 'SELF_TEST_PASS' in drat_self
    parity=obstruction.check('./drat')
    base=data['baseline']; ref=verify_hit(base,66)
    assert ref['aut_order']==600
    negative=controls(base)
    print('COLD_BASE',baseline,negative,flush=True)
    slices=replay_slices(data)
    seen=set();wl=set(data['known']);entries=[]
    for prev in data['against']:
        a=extract(prev['rows'],False)
        assert (a['A4'],a['A8'],a['A12'])==(0,0,prev['A12'])
        seen.add(inv(a))
    print('COLD_AGAINST',len(data['against']),len(seen),flush=True)
    old=len(seen)
    for i,x in enumerate(data['codes']):
        rows=x['rows']; score=x['A12']
        a=extract(rows); b=verify_hit(rows,score)
        assert all(a[k]==b[k] for k in ['A4','A8','A12','wl_hash','aut_certified','aut_order','wl_orbits'])
        assert all(a[k]==x[k] for k in ['A12','wl_hash','aut_order','wl_orbits'])
        assert b['aut_certified'] and b['wl_hash'] not in wl
        gens=a['aut_generators']; g=group(gens,b['aut_order']); verify_space(rows,gens)
        c=x['c']; p=[5*(j//5)+(j+1)%5 if j<5*c else j for j in range(72)]
        assert bytes(p) in g
        assert rows==[format(t,'072b')[::-1] for t in [int(y,16) for y in x['e']]+[expand(u,c) for u in x['f']]]
        iv=inv(a)
        # Distinct tuples prove separation; a collision is not proof of equivalence.
        sep=iv not in seen
        wl.add(b['wl_hash']);seen.add(iv)
        orbits=sorted(set(tuple(sorted({p[j] for p in g})) for j in range(72)))
        assert sum(map(len,orbits))==72
        if i==0:
            # Same code, different coordinates and row basis: the invariants must NOT split.
            t=rows.copy();t[0]=format(int(t[0],2)^int(t[1],2),'072b')
            t=[row[::-1] for row in reversed(t)]; again=extract(t)
            assert inv(again)==iv and again['wl_hash']==b['wl_hash'] and again['aut_order']==b['aut_order']
        bound=pair_bound(a)
        assert bound is None or bound==len(g)
        entries.append(dict(hit=x['hit'],wl_hash=b['wl_hash'],A12=score,aut_order=len(g),pair_upper=bound,
                            generators=gens,orbit_sizes=sorted(map(len,orbits)),N0246=iv[1],exact_separated=sep))
        if i%20==0:print('COLD_VERIFIED',i+1,score,len(g),sep,flush=True)
    emit('cold',dict(replay=entries,slices=slices,controls=negative,baseline=baseline,reference_aut=ref['aut_order'],
                     against=len(data['against']),reference_tuples=old,drat_self=drat_self,parity=parity))
    print('COLD_COMPLETE',len(entries),flush=True)

if __name__=='__main__':main()
