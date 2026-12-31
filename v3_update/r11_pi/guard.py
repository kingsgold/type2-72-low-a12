"""Record file metadata, not digests, of read-only inputs; recheck protected files in memory."""
import ast
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MANIFEST = HERE / "frozen.json"

def snapshot():
    entries = {}
    for top in ROOT.iterdir():
        if top == HERE or not (top.is_file() or top.name in {f'r{i:02d}' for i in range(11)}):
            continue
        for p in ([top] if top.is_file() else top.rglob('*')):
            if p.is_file():
                s = p.stat()
                entries[str(p.relative_to(ROOT))] = [s.st_size, s.st_mtime_ns, s.st_ino]
    return entries

def check():
    ref = json.loads(MANIFEST.read_text())
    now = snapshot()
    changed = [k for k in set(now) | set(ref) if now.get(k) != ref.get(k)]
    if changed:
        raise ValueError(f'frozen inputs changed: {changed[:6]}')
    tree = ast.parse((ROOT/'r10/lead_audit/run_audit_r10.py').read_text())
    known, = (ast.literal_eval(n.value) for n in tree.body if isinstance(n, ast.Assign)
              and getattr(n.targets[0], 'id', '') == 'PROTECTED_SHA256')
    if len(known) != 8 or not all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest() == h
                                 for p,h in known.items()):
        raise ValueError('baseline reference mismatch')
    return dict(unchanged_file_metadata=len(ref), reference_bytes_checked=len(known))

if __name__ == '__main__':
    if not MANIFEST.exists():
        with MANIFEST.open('x') as f:
            json.dump(snapshot(), f, sort_keys=True, indent=1)
    print(check())
