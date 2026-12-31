"""One cloud submission: search, then recompile the baseline tools in a clean child directory."""
import base64,json,re,shutil,subprocess,zlib
from pathlib import Path
from remote import emit


def make_cold(source,refs,blocks):
    table=blocks['table'];seeds=blocks['split']
    out=[];samples={}
    for x in blocks['result']['saved']:
        i,rank,idx,score,*f=table['hits'][x['hit']]
        assert x['A12']==score
        s=seeds[i];out.append(dict(x,c=s['c'],e=s['e'],f=f))
    for i,r,j,score,*f in table['hits']:
        key=i,r
        if key not in samples or score<samples[key][2]:samples[key]=[i,r,score,f]
    for i,r,n,score,dist in table['bins']:
        assert score==337 or samples[(i,r)][2]==score
    req={x['A12'] for x in out}
    return dict(baseline=refs['baseline'],known=source['known'],
                against=[p for p in refs['refs'] if p['A12'] in req],codes=out,
                seeds=[{k:s[k] for k in ('e','c','f','a12','fixed')} for s in seeds],
                samples=list(samples.values()),recovery=table['recovery'])


def main():
    outputs={}
    entry='mobile.py' if Path('motion.json').exists() else 'remote.py'
    with subprocess.Popen(['python3','-u','-B',entry],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) as p:
        for line in p.stdout:
            print(line,end='',flush=True)
            if line.startswith('R11:'):
                _,k,i,b,end=line.strip().split(':')
                assert end=='END' and len(outputs.get(k,''))==int(i)
                outputs[k]=outputs.get(k,'')+b
        if p.wait():raise RuntimeError('search child failed')
    blocks={k:json.loads(zlib.decompress(base64.b64decode(s))) for k,s in outputs.items()}
    data=make_cold(json.loads(Path('input.json').read_text()),json.loads(Path('prior.json').read_text()),blocks)
    fresh=Path('cold_child');fresh.mkdir()
    for n in ('cold.py','remote.py','seeds.py','obstruction.py','shortened.cpp','extract.cpp','aut.cpp','drat.cpp','exact_d16.c','verify.py'):
        shutil.copyfile(n,fresh/n)
    (fresh/'cold.json').write_text(json.dumps(data,separators=(',',':')))
    print('COLD_NEW_CHILD',len(data['codes']),len(data['against']),flush=True)
    subprocess.run(['python3','-B','-u','cold.py'],cwd=fresh,check=True,timeout=950)

if __name__=='__main__':main()
