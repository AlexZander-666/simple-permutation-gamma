"""Check the supplied, read-only mathlib cache against the pinned Git dependencies."""
from pathlib import Path
import json, sys, subprocess as sp, os
root=Path(sys.argv[1]).resolve()
lock=json.loads(Path('lake-manifest.json').read_text())
def cmd(*args):
    return sp.check_output(args, text=True, env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'}).strip()
lean=cmd('lean','--version')
toolchain=Path('lean-toolchain').read_text().strip().split(':v')[-1]
if 'version '+toolchain+',' not in lean: raise SystemExit(lean)
allowed=set(x['name'] for x in lock['packages'])
cache={x.name for x in root.glob('*') if (x/'.lake/build/lib/lean').exists()}
if not cache<=allowed or 'mathlib' not in cache:
    raise SystemExit('unexpected dependency path')
print(lean)
for obj in lock['packages']:
    name=obj['name']
    d=root/name
    rev=cmd('git','-C',str(d),'rev-parse','HEAD')
    if obj['type']!='git' or rev!=obj['rev']: raise SystemExit(name+' revision mismatch')
    # Do not write to the dependencies or update their Git indices.
    changed=cmd('git','-C',str(d),'status','--porcelain','--untracked-files=no')
    if changed: raise SystemExit(name+' tracked changes: '+changed[:2000])
    print(name,rev,'clean tracked files','cache' if name in cache else 'source only',flush=True)
