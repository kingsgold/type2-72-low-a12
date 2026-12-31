"""Cloud only: independent moment relaxation for lifts containing the fixed dodecad.
Use a floating point LP only to propose signed multipliers. Recompute the lower bound
in integer arithmetic, and independently check it with unbounded Python integers.
"""
from pathlib import Path
import json,subprocess,time
import numpy as np
from scipy.optimize import linprog
from remote import checked,emit
from seeds import span

MASKS=[x for x in range(2048) if x.bit_count()%2==0]
POINTS=[x for x in MASKS if x.bit_count()%4==2]
assert len(MASKS)==1024 and len(POINTS)==528

def rhs(x):
    if not x:return 66
    return 36 if x.bit_count()%4==2 else 32


def matrix_entry(t,x):
    if not t:return 1
    return ((t&x).bit_count()%2)+16*int(x==t)


def verify_row(base,d,entry):
    # For every scaled multiplier y and every 0-1 x with A x=b,
    # D*(base+d*x) >= D*base+y*b+sum_j min(0,D*d_j-y*A_j).
    den=entry['D'];y=entry['y']
    assert den>0 and all(t in MASKS for t,c in y)
    numer=den*base+sum(c*rhs(t) for t,c in y)
    for pt,v in zip(POINTS,d,strict=True):
        numer+=min(0,den*v-sum(c*matrix_entry(t,pt) for t,c in y))
    assert numer==entry['num'] and entry['lower']==6*(-(-numer//(den*6)))


def selection(f):
    # Read off the 66 pair classes *from the generator*, independently of the frame table.
    a=[min(t&4095,(t&4095)^4095) for t in span(f) if (t>>12).bit_count()==2]
    pairs=set(a)
    assert len(pairs)==66 and len(a)==132 and all(a.count(x)==2 for x in pairs) and pairs<=set(POINTS)
    return np.array([int(x in pairs) for x in POINTS],dtype=np.int64)


def main():
    start=time.monotonic(); data=json.loads(Path('lp.json').read_text())
    checked(['g++','-std=c++20','-O3','-march=native','pair_cost.cpp','-o','pair_cost'])
    payload=''.join(str(i)+' '+' '.join(str(int(r,16)) for r in s['e'])+'\n' for i,s in enumerate(data))
    result=subprocess.run(['./pair_cost'],input=payload,check=True,timeout=350,capture_output=True,text=True)
    a=np.array([[matrix_entry(t,x) for x in POINTS] for t in MASKS],dtype=np.int64)
    b=np.array([rhs(t) for t in MASKS],dtype=np.int64)
    # Identity frame, then a deliberately corrupted selector with the same size.
    control=selection([(1<<i)|(1<<11)|(((1<<i)|(1<<11))<<12) for i in range(11)]+[4095<<12])
    assert np.array_equal(a@control,b)
    control[np.nonzero(control)[0][0]]=0;control[np.nonzero(control==0)[0][-1]]=1
    assert not np.array_equal(a@control,b)
    entries=[];pairs=0;solved=0
    for expected,line in enumerate(result.stdout.splitlines()):
        i,base,pure,comp,*d=map(int,line.split());s=data[i];assert i==expected
        assert [pure,comp]==s['extremes'] and len(d)==528
        dc=np.array(d,dtype=np.int64)
        if s['f']:
            recovered=selection(s['f']);assert np.array_equal(a@recovered,b)
            assert base+int(dc@recovered)==s['score'];pairs+=1
        # Rows with weight 2 modulo 4 and total cardinality suffice as an LP relaxation.
        rows=[i for i,x in enumerate(MASKS) if x==0 or x.bit_count()%4==2]
        lp=linprog(dc,A_eq=a[rows],b_eq=b[rows],bounds=(0,1),method='highs-ds',options={'time_limit':8})
        best=None
        if lp.success:
            y=lp.eqlin.marginals;solved+=1
        else:
            y=np.zeros(len(rows))
        for den in (1,2,4,8,16,32,64,256,4096,1000000):
            m=np.rint(y*den).astype(np.int64)
            assert abs(m).max()<10**10 and abs(dc).max()<2000
            num=den*base+int(m@b[rows])+int(np.minimum(0,den*dc-m@a[rows]).sum())
            if best is None or num*best['D']>best['num']*den:
                best=dict(D=den,num=num,lower=6*(-(-num//(6*den))),
                          y=[[MASKS[rows[j]],int(m[j])] for j in np.nonzero(m)[0]])
        verify_row(base,d,best)
        assert best['lower']<=s['score'] or s['score']==337
        entries.append(dict(source=s['id'],base=base,delta=d,proposal_status=int(lp.status),**best))
        if i%16==0:print('LP_ROW',i,best['lower'],flush=True)
    assert entries and len(entries)==len(data)
    emit('relaxation',dict(rows=entries,positive=pairs,corrupt_rejected=True,solved=solved,elapsed_s=round(time.monotonic()-start,1)))
    print('LP_COMPLETE',len(data),pairs,solved,flush=True)

if __name__=='__main__':main()
