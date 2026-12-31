from inputs import *
from collections import Counter
def centralizers():
    found={}
    for idx,s,b,g in get_walk():
        if old[idx]['aut_order']<=6:continue
        rows=wrows(b,g)
        file=Path('build/triples.txt')
        file.write_text('36 72\n'+'\n'.join(rows)+'\n')
        d=json.loads(subprocess.check_output(['build/extract','--with-aut',file],timeout=30))
        assert d['A12']==s and d['aut_order']==old[idx]['aut_order']
        h=[tuple(range(72))]
        for p in h:
            for q in d['aut_generators']:
                r=tuple(q[j] for j in p)
                if r not in h:h.append(r)
        assert len(h)==d['aut_order']
        for p in h:
            u=tuple(j//3 for j in p[::3])
            if not all(p[j]//3==u[j//3] for j in range(72)):continue
            typ=[];seen=set()
            for j in range(24):
                if j in seen:continue
                c=[];k=j
                while k not in seen:c.append(k);seen.add(k);k=u[k]
                typ.append(len(c))
            typ=tuple(sorted(typ))
            if max(typ) not in [2,3] or typ in found:continue
            if any(len(basis(a+[sum(((x>>j)&1)<<u[j] for j in range(24)) for x in a]))!=12 for a in (b,g)):continue
            found[typ]=idx,u
    return found
with open('commute.in','w') as out:
    for t,(i,p) in sorted(centralizers().items()):print(i,*p,file=out)
