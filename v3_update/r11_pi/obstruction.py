"""Construct a DRAT certificate for the Z=0, A12=36 projection obstruction.

There must be 7 free orbits. For h_i = |support on the 12 fixed points|,
orthogonality to 1_fixed forces even h_i. Adding 1_fixed forces h_i<=6.
The uniform incidence equation gives sum_i h_i=12. Without a zero support,
each step propagates L_i := sum_{j<i} h_j >= 2i. The CNF is a relaxation:
we only need forward implications and not all models are actual codes.
"""
from pathlib import Path
import re, subprocess


def instance(no_zero):
    # Bits of h_i: 3i+1,3i+2,3i+3. Prefix L_i:22+i. Extension e_i:30+i.
    clauses=[[22],[-29]]
    for i in range(7):
        p,x,y=3*i+1,3*i+2,3*i+3
        clauses.extend([[-p],[-(22+i),-x,23+i],[-(22+i),-y,23+i]])
        if no_zero:clauses.append([p,x,y])
    return clauses


def proof():
    out=[]
    # Extended resolution: e <-> (x or y), RAT on fresh e or tautological resolvents.
    for i in range(7):
        x,y,e=3*i+2,3*i+3,30+i
        out.extend([[-e,x,y],[e,-x],[e,-y]])
    for i in range(7):
        e=30+i
        out.extend([[-(22+i),-e,23+i],[e]])
    return out+[[]]


def text(clauses):
    return ''.join(' '.join(map(str,c+[0]))+'\n' for c in clauses)


def check(binpath):
    cnf=instance(True); deriv=proof()
    h=[0]+[2]*6
    model={3*i+j+1:bool(x>>j&1) for i,x in enumerate(h) for j in range(3)}
    model.update({22+i:sum(h[:i])>=2*i for i in range(8)})
    sat=lambda c: all(any(model[abs(l)]==(l>0) for l in row) for row in c)
    assert sum(h)==12 and sat(instance(False)) and not sat(cnf)
    def run(c,d,ok):
        Path('in.cnf').write_text(f'p cnf 29 {len(c)}\n'+text(c))
        Path('p.drat').write_text(text(d))
        r=subprocess.run([binpath,'in.cnf','p.drat'],capture_output=True,text=True,timeout=10)
        if ok:
            assert r.returncode==0 and 'DRAT_VERIFIED' in r.stdout and 'empty_verified=1' in r.stdout
            assert all(int(re.search(r'\b'+k+r'=(\d+)',r.stdout)[1])>0 for k in ('rat','rup'))
        else: assert r.returncode!=0 and 'DRAT_REJECT' in r.stderr
        return (r.stdout+r.stderr).strip()
    return dict(check=run(cnf,deriv,True),positive_h=h,mutations=[run(cnf,[[]],False),
                run(instance(False),deriv,False),run(cnf,deriv[:-1],False)],
                cnf=f'p cnf 29 {len(cnf)}\n'+text(cnf),drat=text(deriv))
