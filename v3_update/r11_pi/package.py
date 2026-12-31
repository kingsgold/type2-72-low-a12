"""Assemble a self-contained Colab script from an explicit math-only allow list."""
import base64,json,sys,zlib
from pathlib import Path
from guard import HERE,ROOT,check

def pack(files,path,entry,seconds=1250):
    assert isinstance(seconds,int) and 60<=seconds<=19000
    for name,s in files.items():
        if name.endswith('.py'):compile(s,name,'exec')
        assert '/home/' not in s and '.env' not in s and 'PRIVATE KEY' not in s
    blob=base64.b64encode(zlib.compress(json.dumps(files,separators=(',',':')).encode(),9)).decode()
    body=f'''import base64,json,tempfile,zlib,subprocess,threading
from pathlib import Path
with tempfile.TemporaryDirectory(prefix="r11pi_") as job:
    files=json.loads(zlib.decompress(base64.b64decode("{blob}")))
    for name,data in files.items():
        (Path(job)/name).write_text(data)
    with subprocess.Popen(['python3','-u','-B','{entry}'],cwd=job,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) as proc:
        guard=threading.Timer({seconds},proc.kill)
        guard.start()
        try:
            for line in proc.stdout:
                print(line.rstrip(),flush=True)
            rc=proc.wait()
            if rc: raise RuntimeError(f'Colab job exited {{rc}}')
        finally:
            guard.cancel()
'''
    path.write_text(body)
    print('pack',path.name,len(body),'bytes')

def refs():
    return {k:(ROOT/p).read_text().replace(str(ROOT),'.') for k,p in {
        'extract.cpp':'r04/track_b/w12_extract.cpp','aut.cpp':'r01/track_c/aut_census.cpp',
        'verify.py':'verify.py','exact_d16.c':'exact_d16.c'}.items()}

def payload():
    pool=json.loads((ROOT/'r10/pool_r10.json').read_text())['all_unique_codes']
    parents=[]
    for i,s in enumerate(pool):
        if not s['aut_order'] or s['aut_order']%5 or s['A12']>336:continue
        rows=json.loads((ROOT/s['representative_file']).read_text())['rows']
        assert len(rows)==36 and all(len(r)==72 and set(r)=={'0','1'} for r in rows)
        parents.append(dict(representative_file=i,rows=rows,**{k:s[k] for k in ('A12','aut_order','wl_hash')}))
    return json.dumps({'parents':parents,'known':[s['wl_hash'] for s in pool]},separators=(',',':'))

if __name__=='__main__':
    print(check())
    files=refs()|{p:(HERE/p).read_text() for p in ('remote.py','seeds.py','glue.cu','preselect.cpp')}
    files['input.json']=payload()
    files['drat.cpp']=(ROOT/'r04/track_b/drat_check.cpp').read_text()
    files['obstruction.py']=(HERE/'obstruction.py').read_text()
    if sys.argv[1:] in (['--high-mem'],['--standard']):
        files['cpu_scan.h']=(HERE/'cpu_scan.h').read_text()
        files['highmem']='1'
        if sys.argv[1]=='--standard':files['standard']='1'
        pack(files,HERE/('job_standard.py' if 'standard' in files else 'job_cpu.py'),'remote.py')
    else:
        pack(files,HERE/'job.py','remote.py')
