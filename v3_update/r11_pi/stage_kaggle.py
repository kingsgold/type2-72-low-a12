"""Repackage an allow-listed numeric job as an offline, private Kaggle kernel."""
import ast, base64, json, re, sys, zlib
from guard import HERE,check
from package import refs


def stage(source, out, seconds):
    src=(HERE/source).read_text()
    blob,=re.findall(r'b64decode\("([A-Za-z0-9+=/]+)"\)',src)
    files=json.loads(zlib.decompress(base64.b64decode(blob,validate=True)))
    assert all(files[name]==data for name,data in refs().items())
    assert all(re.fullmatch(r'[a-zA-Z0-9_]+(?:\.(?:cpp|h|cu|py|c|json|txt))?',n) for n in files)
    assert not any('/home/' in v or '.env' in v or 'PRIVATE KEY' in v for v in files.values())
    entry,=re.findall(r"\['python3','-u','-B','([a-z_0-9]+.py)'\]",src)
    body=f'''# Numeric data and source files only. No input mounts, external calls, or submissions.
import base64, json, pathlib, subprocess, tempfile, threading, zlib
out=pathlib.Path('/kaggle/working')
assert out.is_dir()
with (out/'r11-return.txt').open('w',buffering=1) as log, tempfile.TemporaryDirectory(dir=out,prefix='stage_') as td:
    files=json.loads(zlib.decompress(base64.b64decode("{blob}")))
    for name,data in files.items():
        (pathlib.Path(td)/name).write_text(data)
    with subprocess.Popen(['python3','-u','-B','{entry}'],cwd=td,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) as proc:
        timer=threading.Timer({seconds},proc.kill)
        timer.start()
        try:
            for line in proc.stdout:
                log.write(line)
                if not line.startswith('R11:'): print(line.rstrip()[:320],flush=True)
            rc=proc.wait()
        finally:
            timer.cancel()
    print('REMOTE_EXIT',rc,file=log)
    print('REMOTE_EXIT',rc,flush=True)
'''
    ast.parse(body)
    (HERE/out).write_text(body)
    print('offline package',out,len(body),'bytes',len(files),'components')

if __name__=='__main__':
    print(check());stage(sys.argv[1],sys.argv[2],int(sys.argv[3]))
