"""Frozen pool and reproducible inputs. Run from r12_codex with bytecode disabled."""
from pathlib import Path
import json, subprocess, collections
def read(p):return json.loads(Path(p).read_text())
def matrix(p):
    data=read(p)
    if isinstance(data,dict):data=data.get('rows',data.get('G'))
    assert len(data)==36
    return [''.join(map(str,row)) for row in data]
root=Path('..')
old=read('../r10/pool_r10.json')['all_unique_codes']
added=read('../r11_pi/verified.json')
assert (len(old),len(added))==(1192,151)
pool=[(v['A12'],v['aut_order'],root/v['representative_file']) for v in old]+[(v['A12'],v['aut_order'],root/'r11_pi'/v['file']) for v in added]
assert sum(s<264 for s,a,p in pool)==137
def integer(s):return int(s[::-1],2)
def bs(x,n=72):return format(x,f'0{n}b')[::-1]
def basis(rows):
    d={}
    for x in rows:
        for b,y in sorted(d.items(),reverse=True):
            if x>>b&1:x^=y
        if x:d[x.bit_length()-1]=x
    return list(d.values())
def span(a):
    w=[0]
    for x in a:w.extend([x^y for y in w])
    return w
def get_walk():
    entries=[]
    for i,o in enumerate(old):
        if o['family']!='camp_2_o3' or o['A12']>=264:continue
        rows=matrix(pool[i][2])
        assert all(r[::3]==r[1::3]==r[2::3] for r in rows[:12])
        b=[integer(r[::3]) for r in rows[:12]]
        g=[sum((r[j:j+3]!='000')<<(j//3) for j in range(0,72,3)) for r in rows[12:24]]
        if len(basis(g))<12 or min(x.bit_count() for x in span(g)[1:])!=8:continue
        if min(x.bit_count() for x in span(b)[1:])!=8:continue
        # Build a binary lift directly from the supports. Test that every
        # column has a single common nonzero F4 symbol on the first 12 rows.
        if any(len({r[j:j+3] for r in rows[12:24]}-{'000'})>1 for j in range(0,72,3)):continue
        assert len(basis(b))==12
        entries.append((i,o['A12'],b,g))
    assert entries
    return sorted(entries,key=lambda e:(e[3],e[0]))
def wrows(f,g):
    return [''.join(('111' if x>>i&1 else '000') for i in range(24)) for x in f]+[
       ''.join((sym if x>>i&1 else '000') for i in range(24)) for sym in ['011','101'] for x in g]
def crows(e,f):
    return [bs(x) for x in e]+[bs(sum(31<<(5*i) for i in range(12) if x>>i&1)|((x>>12)<<60)) for x in f]
def extra_inputs():
    for i,(s,a,p) in enumerate(pool[:1192]):
        if not (s>336 and a%5==0 and a<=100):continue
        rows=matrix(p)
        Path('build/parent.txt').write_text('36 72\n'+'\n'.join(rows)+'\n')
        d=json.loads(subprocess.check_output(['build/extract','--with-aut','build/parent.txt'],timeout=30))
        assert d['A12']==s and d['aut_order']==a
        identity=bytes(range(72))
        def comp(x,y):return bytes(y[j] for j in x)
        group=[identity]
        for p0 in group:
            for v in d['aut_generators']:
                z=comp(p0,v)
                if z not in group:group.append(z)
        assert len(group)==a
        seen={identity}
        for k,x in enumerate(group):
            if x in seen:continue
            x2=comp(x,x)
            if comp(x,comp(x2,x2))!=identity:continue
            for y in group:
                iy=bytes(y.index(j) for j in identity)
                for z in (x,x2,comp(x2,x),comp(x2,x2)):
                    seen.add(comp(comp(y,z),iy))
            cycles=[]
            for t in identity:
                if x[t]==t:continue
                c=[t]
                for _ in range(4):c.append(x[c[-1]])
                if t==min(c):cycles.extend(c)
            if len(cycles)!=60:continue
            g=[]
            for r in rows:
                z=integer(''.join(r[j] for j in cycles))
                for j in range(12):
                    if ((z>>(5*j))&31).bit_count()%2:z^=31<<(5*j)
                g.append(z)
            e=basis(g);assert len(e)==24
            yield -2-i,k,0,e
def check_e(e):
    assert len(basis(e))==24
    assert all(x<1<<60 and x.bit_count()%4==0 and all((x&y).bit_count()%2==0 for y in e) for x in e)
    ends=sum(16<<(5*i) for i in range(12))
    assert len(basis(e+[((x&~ends)<<1)|((x&ends)>>4) for x in e]))==24
    assert all(((x>>(5*i))&31).bit_count()%2==0 for x in e for i in range(12))
if __name__=='__main__':
    with open('walk.in','w') as out:
        for i,s,b,g in get_walk():print(i,s,*b,*g,file=out)
    ref=read('../r11_pi/runs/c5o/split.json')
    with open('seeds.in','w') as out:
        for i in [5,27,28]:
            e=[int(x,16) for x in ref[i]['e']];check_e(e)
            print(-1,i,0,*e,file=out)
        for i,j,c,e in extra_inputs():
            check_e(e);print(i,j,c,*e,file=out)
        total=0
        for line in Path('orbits.txt').read_text().splitlines():
            i,j,c,*e=map(int,line.split());check_e(e);total+=c
            rot=[sum(((x>>(5*m))&31)<<(5*(m//3*3+(m+1)%3)) for m in range(12)) for x in e]
            assert len(basis(e+rot))==24
            print(line,file=out)
        assert total==325*(70161+2*4369+2)
    print('SEEDS',len(Path('seeds.in').read_text().splitlines()),'WALK',len(get_walk()),flush=True)
