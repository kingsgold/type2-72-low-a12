"""Reconstruct the catalogue and audit the nine independent Lean modules."""
from collections import Counter
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SIZES = {'A': 1192, 'B': 151, 'C': 5}
LEMMAS = {'FixedSlice': 10, 'FrameBound': 6, 'FrameCount': 8, 'FullRank': 13,
          'Labels16': 7, 'Moment': 6, 'OrbitCount': 10, 'Uniform': 7, 'ZeroCover': 5}


def require(test, why):
    if not test:
        raise ValueError(why)


def run(command, work, expected=0, env=None):
    p = subprocess.run(command, cwd=work, env=env, capture_output=True,
                       encoding='utf-8', timeout=1200)
    if p.returncode != expected:
        raise RuntimeError(f'{Path(command[0]).name}: exit {p.returncode}\n{p.stdout[-300:]}\n{p.stderr[-800:]}')
    return p.stdout, p.stderr


def read_data(files):
    records = []
    for path, size in zip(files, (500, 500, 348)):
        lines = path.read_text('ascii').splitlines()
        require(len(lines) == 37*size, 'record count')
        for pos in range(0, len(lines), 37):
            h, *matrix = lines[pos:pos+37]
            require(re.fullmatch(r'[ABC][0-9]{3,4} [1-9][0-9]* [1-9][0-9]*', h), 'header format')
            require(all(re.fullmatch('[01]{36}', row) for row in matrix), 'matrix format')
            records.append((h, matrix))
    require([h.split()[0] for h, _ in records] ==
            [f'{s}{i:03d}' for s, k in SIZES.items() for i in range(1, k+1)], 'identifier order')
    return records


def controls(binary, records, work):
    head, mat = records[0]
    name, score, order = head.split()
    other = records[1][0].split()[0]
    first = mat[0]
    flipped = ('0' if first[0]=='1' else '1') + first[1:]
    i, j = first.index('0'), first.index('1')
    swapped = list(first)
    swapped[i], swapped[j] = swapped[j], swapped[i]
    transform = [r[::-1] for r in mat]
    changed = work/'test.txt'
    path = [str(binary), str(changed)]
    case = lambda h, a: '\n'.join([h]+a)+'\n'
    # A coordinate reversal on just the right half must preserve the results.
    changed.write_text(case(head,transform), encoding='ascii')
    ok, _ = run(path, work)
    require(ok.splitlines() == [head, 'OK 1 1 0'], 'permuted control')
    invalid = {
        'single_bit': (case(head,[flipped]+mat[1:]), 'row weight'),
        'weight_preserving': (case(head,[''.join(swapped)]+mat[1:]), 'orthogonality'),
        'truncated': (case(head,mat[:-1]), 'row'),
        'wrong_score': (case(f'{name} {int(score)+6} {order}',mat), 'A12'),
        'wrong_order': (case(f'{name} {score} {int(order)+1}',mat), 'group order:'),
        'equivalent_copy': (case(head,mat)+case(f'{other} {score} {order}',transform), 'equivalent to '+name),
    }
    results = {}
    for key,(data,reason) in invalid.items():
        changed.write_text(data,encoding='ascii')
        _, error = run(path,work,1)
        require(error.startswith('reject ') and (': '+reason) in error, 'wrong rejection: '+key)
        results[key] = 1
    return results


def formal(work):
    version = (ROOT/'lean-toolchain').read_text('ascii').strip()
    require(version == 'leanprover/lean4:v4.36.0', 'toolchain pin')
    env = dict(os.environ, ELAN_TOOLCHAIN=version, LEAN_NUM_THREADS='1', LEAN_PATH=str(work))
    info, _ = run(['lean','--version'], work, env=env)
    require('version 4.36.0,' in info, 'Lean version')
    require({p.stem for p in (ROOT/'lean').glob('*.lean')} == set(LEMMAS), 'module list')
    for module, count in LEMMAS.items():
        filename = module+'.lean'
        source = (ROOT/'lean'/filename).read_text('utf-8')
        require(re.findall(r'^import (.*)$',source,re.M)==['Init'], 'unexpected import')
        names = re.findall(r'^theorem (\w+)',source,re.M)
        require(len(names)==len(set(names))==count, module+' theorem count')
        (work/filename).write_text(source, encoding='utf-8')
        out, err = run(['lean','-j1','--trust=0','-o',module+'.olean',filename],work,env=env)
        require(not err.strip() and len(out.splitlines())==count, module+' diagnostics')
        for line, name in zip(out.splitlines(), names):
            prefix = f"'{module}.{name}' "
            require(line.startswith(prefix), 'declaration '+name)
            deps = line[len(prefix):]
            if deps != 'does not depend on any axioms':
                m = re.fullmatch(r'depends on axioms: \[([^\]]+)\]',deps)
                require(m and set(m[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, name+' dependencies')
        out, err = run(['leanchecker','--fresh','-v',module],work,env=env)
        require(f'replaying {module} with --fresh' in (out+err).splitlines(), module+' kernel replay')
        print('KERNEL',module,count,flush=True)
    return sum(LEMMAS.values())


def catalogue(binary,records,files,work):
    out, _ = run([str(binary), *map(str,files)],work)
    *body, last = out.splitlines()
    require(body==[r[0] for r in records], 'matrix claims')
    verdict, count, keys, ties = last.split()
    require(verdict=='OK' and int(count)==len(records), 'catalogue length')
    require(int(keys)==len(records) and int(ties)==0, 'invariant separation')
    z = [(h,int(s),int(o)) for h,s,o in (line.split() for line in body)]
    def low(group):
        return sum(s<264 for _,s,_ in group)
    def best(group,order):
        return min(s for _,s,o in group if o==order)
    def hist(group):
        return dict(sorted(Counter(o for _,_,o in group).items()))
    a,b,c = ([x for x in z if x[0].startswith(letter)] for letter in 'ABC')
    require([low(g) for g in (a,b,c)]==[130,7,5], 'threshold')
    require([best(g,10) for g in (a,z)]==[246,186], 'order ten')
    require([best(g,144) for g in (a+b,z)]==[270,258], 'order 144')
    require([s for _,s,_ in c]==[258]*5 and [o for _,_,o in c]==[6,12,12,12,144], 'block C')
    require(min(s for _,s,_ in z)==66 and sorted(o for _,s,o in z if s==66)==[100,600], 'minimum')
    require(hist(b)=={5:71,10:70,20:8,40:1,120:1}, 'block B')
    require(sum(o%2 for _,_,o in z)==591 and min(s for _,s,o in z if o%2)==216, 'odd orders')
    for order,size,minimum in [(1,501,330),(5,80,276),(10,129,186),(15,7,216),(144,6,258)]:
        require((hist(z)[order],best(z,order))==(size,minimum), 'order summary')
    band = {k:sum(s==k for _,s,_ in z) for k in sorted({s for _,s,_ in z if s<264})}
    return dict(codes=len(z), distance=12, pairs=math.comb(len(z),2), keys=int(keys),
                tied_pairs=int(ties), below_264=low(z), low_scores=band, low_pairs=math.comb(low(z),2),
                odd=sum(o%2 for _,_,o in z), odd_min=min(s for _,s,o in z if o%2),
                order_stats={k:[hist(z)[k],best(z,k)] for k in (1,5,10,15,144)},
                B_orders=hist(b), C_orders=[o for _,_,o in c],
                minima=[r for r in z if r[1]==66],
                landmarks=[r for r in z if r[0] in ('A021','A037','A140','B001','B008','C005')])


def main():
    require(len(sys.argv)==1,'no arguments expected')
    files=[ROOT/f'part{i}.txt' for i in (1,2,3)]
    records=read_data(files)
    with tempfile.TemporaryDirectory(prefix='codes-') as directory:
        work=Path(directory).resolve()
        exe=work/'check'
        run(['c++','-std=c++17','-O3','-march=native',str(ROOT/'check.cpp'),'-o',str(exe)],work)
        tests=controls(exe,records,work)
        print('REJECT',json.dumps(tests,sort_keys=True),flush=True)
        result=catalogue(exe,records,files,work)
        print('CATALOGUE',json.dumps(result,sort_keys=True),flush=True)
        num=formal(work)
    print('PASS codes=%d below264=%d negative=%d modules=%d theorems=%d' %
          (result['codes'],result['below_264'],len(tests),len(LEMMAS),num))

if __name__=='__main__':
    main()
