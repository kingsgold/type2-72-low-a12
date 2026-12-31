"""Extract C5-split seeds from frozen representatives.  Bits are coordinate little-endian."""
import collections
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ID = bytes(range(72))

def rref(rows, n=72):
    a = list(rows)
    k = 0
    for j in range(n):
        p = next((i for i in range(k, len(a)) if a[i] >> j & 1), None)
        if p is not None:
            a[k], a[p] = a[p], a[k]
            for i in range(len(a)):
                if i != k and a[i] >> j & 1:
                    a[i] ^= a[k]
            k += 1
    return a[:k]

def span(g):
    s = [0]
    for x in g:
        s += [y ^ x for y in s]
    return s

def perm(x, p):
    return sum(((x >> j) & 1) << i for i, j in enumerate(p))

def expand(x,c):
    return sum(31 << (5*i) for i in range(c) if x>>i & 1) | ((x>>c)<<(5*c))

def projection(x,c):
    return sum(((x >> (5*i) & 31).bit_count() % 2) << i for i in range(c)) | ((x>>(5*c))<<c)

def rotate(x,c):
    ends = sum(16 << (5*i) for i in range(c))
    return ((x & ~ends) << 1) | ((x & ends) >> 4)

def group(gens, order):
    gens = [bytes(p) for p in gens]
    g = {ID}
    todo = [ID]
    while todo:
        x = todo.pop()
        for y in gens:
            z = x.translate(y + bytes(range(72, 256)))
            if z not in g:
                todo.append(z)
                g.add(z)
    assert len(g) == order
    return sorted(g)

def comp(x,y):
    return bytes(x[i] for i in y)

def powers(x,n):
    a = ID
    for _ in range(n):
        a = comp(x,a)
        yield a

def classes(g):
    # One representative for each conjugacy class of cyclic subgroups of order 5.
    used = {ID}
    for x in g:
        if x in used or list(powers(x,5))[-1] != ID:
            continue
        yield x
        for y in g:
            inv = bytes(y.index(j) for j in ID)
            used.update(powers(comp(y,comp(x,inv)),4))

def split(x):
    cyc = []
    for i in ID:
        if x[i] == i: continue
        c = [i]
        for _ in range(4): c.append(x[c[-1]])
        if min(c) == i: cyc.append(c)
    return cyc, [i for i in ID if x[i] == i]

def read_seed(rec, d):
    p = ROOT/rec['representative_file']
    raw = json.loads(p.read_text())
    rows = raw['rows'] if isinstance(raw, dict) else raw
    mat = d/f'{p.stem}.txt'
    mat.write_text('36 72\n' + '\n'.join(rows)+'\n')
    a = json.loads(subprocess.check_output([ROOT/'r04/track_b/w12_extract', '--with-aut', mat], timeout=25))
    yield from decompose(rec,rows,a,(14,))

def decompose(rec,rows,a,cycles=(12,14)):
    ints = [int(r[::-1], 2) for r in rows]
    assert (a['A4'],a['A8'],a['A12'],a['aut_order']) == (0,0,rec['A12'],rec['aut_order'])
    g = group(a['aut_generators'], a['aut_order'])
    for x in classes(g):
        cyc, fix = split(x)
        c=len(cyc)
        if c not in cycles: continue
        order = sum(cyc, []) + fix
        w = [perm(t,order) for t in ints]
        f = rref([projection(r,c) for r in w],72-4*c)
        e = rref([r ^ expand(projection(r,c),c) for r in w],5*c)
        assert len(e)==2*c and len(f)==36-2*c and rref(e+[expand(z,c) for z in f]) == rref(w)
        assert rref([rotate(r,c) for r in e]) == e
        cw = [perm(int(t['word'][::-1],2),order) for t in a['w12']]
        pure = sum(projection(t,c) == 0 for t in cw)
        extra = []
        for u in g:
            if u != ID and comp(u,x)==comp(x,u) and comp(comp(u,u),u)==ID:
                extra = [order.index(u[i]) for i in order]
                break
        yield dict(source=rec['representative_file'], a12=a['A12'], aut=a['aut_order'],
                   c=c, order=order, f=f, e=[hex(r) for r in e], pure=pure,
                   fixed=sum(expand(t,c).bit_count()==12 for t in span(f)), c3=extra)

if __name__ == '__main__':
    os.chdir(HERE)
    d = HERE/'seed_matrices'
    d.mkdir(exist_ok=True)
    pool = json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    selected = [x for x in pool if x['aut_order'] and x['aut_order']%5==0 and x['A12']<=366]
    seeds = [s for rec in selected for s in read_seed(rec,d)]
    print('parents',len(selected),'C5 splittings',len(seeds),'commuting C3',sum(bool(s['c3']) for s in seeds))
    print('pure A12 histogram',sorted(collections.Counter(s['pure'] for s in seeds).items()))
    print('projected fixed A12',collections.Counter(s['fixed'] for s in seeds))
    for i,s in enumerate(seeds[:25]): print(i,*(s[k] for k in ('a12','aut','pure','fixed')),bool(s['c3']))
    (HERE/'seeds.json').write_text(json.dumps(seeds,indent=1)+'\n')
