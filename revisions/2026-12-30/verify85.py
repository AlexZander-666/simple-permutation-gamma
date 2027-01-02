"""Read the exact cold-build result and replay the supplemental manuscript claims."""
import os,sys,subprocess,json,hashlib,re,shutil
from pathlib import Path as P
def need(ok,msg):
 if not ok:raise ValueError(msg)
def h(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def check(root,items):
 for n,d in items.items():
  p=root/n;need(p.resolve().is_relative_to(root) and p.is_file() and h(p)==d,n)
def manifest(f):return {n:d for d,n in [r.split('  ',1) for r in f.read_text().splitlines()]}
os.umask(0o077)
root,cold,out,pkgs,tool=map(lambda x:P(x).resolve(),sys.argv[1:])
check(root,manifest(root/'INPUTS'))
s=root/'S';v=root/'V';report=json.loads((cold/'result.json').read_text())
need(report['mode']=='full' and report['strict_reference'] and report['source_manifest_sha256']==h(s/'SHA256SUMS'),'cold build')
def coverage(files):
 need(isinstance(files,dict)and len(files)==423,'incomplete cold report')
 required={'commands.jsonl','dependencies.txt','external.sha256'}|{'logs/'+k+'.log'for k in ['G21HAudit','G21HTypes','G21HNegative','AdditionalTypes','G21HRead']}
 for line in (s/'modules.tsv').read_text().splitlines()[1:]:
  k=line.split('\t')[0]
  required.update(['code/'+k+'.lean','objects/'+k+'.olean','logs/compile.'+k+'.log','logs/replay.'+k+'.log','logs/deps.'+k+'.log'])
 need(set(files)==required,('cold file set',sorted(required-set(files))[:3],sorted(set(files)-required)[:3]))
coverage(report['files'])
check(cold,report['files'])
for line in (s/'modules.tsv').read_text().splitlines()[1:]:
 k,_,sig,*_=line.split('\t')
 need(h(cold/'code'/(k+'.lean'))==sig,k)
 need((cold/'logs'/('replay.'+k+'.log')).read_text()==f'start replay {k}\npassed replay {k}\n',k)
for mutation in [{},{key:val for key,val in report['files'].items() if key!='logs/replay.Claim.log'}]:
 try:coverage(mutation)
 except ValueError:continue
 raise ValueError('invalid cold manifest accepted')
for file in ('external.sha256','tool.sha256'):
 for n,d in manifest(v/file).items():
  k,name=n.split('/',1)
  check({'PACKAGES':pkgs,'TOOL':tool}[k],{name:d})
libs=[pkgs/x/'.lake/build/lib/lean' for x in sorted(x['name'] for x in json.loads((s/'lake-manifest.json').read_text())['packages'] if x['name']!='Cli')]
out.mkdir(mode=0o700)
for d in ['home','cache','tmp','objects','src']:(out/d).mkdir()
src=out/'src';obj=out/'objects'
env=dict(HOME=str(out/'home'),PATH=str(tool/'bin')+':/usr/bin:/bin',LANG='C.UTF-8',TMPDIR=str(out/'tmp'),LEAN_NUM_THREADS='1',LAKE_CACHE_DIR=str(out/'cache'),GIT_OPTIONAL_LOCKS='0',LEAN_PATH=':'.join(map(str,[obj,cold/'objects']+libs)))
def run(label,args,extra={}):
 cmd=[str(tool/'bin/lean'),'-j1','-DwarningAsError=true',*map(str,args)]
 r=subprocess.run(cmd,env=env|extra,cwd=src,capture_output=True,text=True)
 b=r.stdout+r.stderr
 (out/(label+'.log')).write_text(b)
 with (out/'commands.jsonl').open('a')as f:print(json.dumps([cmd,extra,r.returncode]),file=f)
 need(r.returncode==0 and 'warning:' not in b and 'error:' not in b,label)
 return b
names=[]
for k in ['Seat','Paper']:
 fn=k+'.lean'
 shutil.copyfile(root/fn,src/fn)
 text=(src/fn).read_text()
 names+=[k+'.'+n for n in re.findall(r'^(?:def|theorem) (\w+)',text,re.M)]
 deps=run('deps'+k,['--deps',fn]).splitlines()
 expected=[str((obj if n=='Seat' else cold/'objects')/(n+'.olean')) for n in re.findall(r'^import (\w+)',text,re.M)]
 need(deps[2:]==expected and len(expected)==(5 if k=='Seat' else 1),'imports')
 run('compile'+k,['-o',obj/(k+'.olean'),fn])
 need(run('replay'+k,[s/'checks/Replay.lean'],{'LEAN_SUBJECT':k})==f'start replay {k}\npassed replay {k}\n','kernel')
audit=(s/'checks/G21HAudit.lean').read_text()
audit='import Paper\n'+audit.replace('`G21KDelta, `G21T]','`G21KDelta, `G21T, `G21HTriangle, `Seat, `Paper]').replace('4000000','9000000')
audit=audit.replace('IO.println s!"EDGE\\t{n}\\t{dep}"','IO.println s!"EDGE\\t{n}\\t{dep}"\n        else\n          IO.println s!"EXTERN\\t{n}\\t{dep}"')
audit=audit.replace('let env ← getEnv','let env ← getEnv\n  let out ← IO.FS.Handle.mk "deps.tsv" .write').replace('IO.println s!"EXTERN', 'out.putStrLn s!"EXTERN').replace('IO.println "G21H-COMPLETE"', 'out.flush\n  IO.println "G21H-COMPLETE"')
audit+='\n' +'\n'.join('#check @SimpleTwoSided.'+n+'\n#print axioms SimpleTwoSided.'+n for n in names)+'\n'
audit+="""example : ∀ n : ℕ, 1 ≤ n →
    ∃! f : {a : ℕ × ℕ // 2*a.1 + a.2 ≤ n-1} → ℕ,
      enumerator n = expansion n (G21H.extend (n := n) f) :=
  @Paper.triangle
"""
(src/'Audit.lean').write_text(audit)
log=run('audit',['Audit.lean'])
paths={l.split('\t')[1]:l.split('\t')[2]for l in log.splitlines()if l.startswith('PATH\t')}
base=[line.split('\t')[0]for line in (s/'modules.tsv').read_text().splitlines()[1:]]
for k in base+['Seat','Paper']:need(paths[k]==str((obj if k in ('Seat','Paper') else cold/'objects')/(k+'.olean')),k)
got={l.split('\t')[2] for l in log.splitlines() if l.startswith('CONST\t')}
need('G21H-COMPLETE' in log and len(got)==2171 and len(names)==59 and all('SimpleTwoSided.'+n in got for n in names),'declarations')
import csv,collections
graph=collections.defaultdict(set)
for l in log.splitlines():
 if l.startswith('EDGE\t'):
  _,n,d=l.split('\t')
  graph[n].add(d)
for row in csv.DictReader((root/'roots.tsv').open(),delimiter='\t'):
 todo=['SimpleTwoSided.'+row['root']];seen=set()
 while todo:
  a=todo.pop()
  if a not in seen:seen.add(a);todo.extend(graph[a])
 need(len(seen)==int(row['count']),row['root'])
 for fld,val in [('required',True),('excluded',False)]:
  for de in row[fld].split():
   if de not in ['-','∅']:need(('SimpleTwoSided.'+de in seen)==val,(de,val))
 print('PASS closure',row['root'],len(seen))
check(root,manifest(root/'INPUTS'))
rows=lambda title:list(csv.DictReader((root/(title+'.tsv')).open(),delimiter='\t'))
def ax(s):
 vals=set(re.findall(r'[\w.]+',re.sub(r'\.\{[^}]*\}','',s)))
 need(vals<={'propext','Classical.choice','Quot.sound'},s)
 return ' '.join(sorted(vals)) or '∅'
def proj(xs):
 return ' '.join(sorted(x.removeprefix('SimpleTwoSided.') for x in xs))
def closure(name):
 todo=[name];res=set()
 while todo:
  k=todo.pop()
  if k not in res:
   res.add(k);todo.extend(graph[k]-res)
 return res
def same(a,b,label):
 need(a==b,label)
def control(f):
 try:f()
 except ValueError:return
 raise ValueError('invalid input accepted')
mods=collections.defaultdict(set);axs={};external=collections.defaultdict(set)
for line in log.splitlines()+(src/'deps.tsv').read_text().splitlines():
 if line.startswith('CONST\t'):
  _,mod,key,raw=line.split('\t')
  need(mod not in mods[key] and axs.get(key,ax(raw))==ax(raw),key)
  mods[key].add(mod);axs[key]=ax(raw)
 if line.startswith('EXTERN\t'):
  _,key,dep=line.split('\t');external[key].add(dep)
kern=rows('kernel')
need(len(kern)==len(got)==len({r['constant']for r in kern}) and set(graph)<=got,'kernel records')
for r in kern:
 k=r['constant']
 need(k in got and graph[k]<=got and r['modules']==' '.join(sorted(mods[k])) and r['axioms']==axs[k],k)
 same(r['direct_project_dependencies'],proj(graph[k]),k)
 need(int(r['external_use_count'])==len(external[k]),('external',k,r['external_use_count'],len(external[k])))
need(sum(map(len,graph.values()))==12155,'edge count')
roots=rows('roots')
need(len(roots)==len({r['root']for r in roots})==11,'roots')
for r in roots:
 c=closure('SimpleTwoSided.'+r['root'])
 same(r['project_closure'],proj(c),r['root'])
def swap(xs):
 x=xs.split();x[0]='X_MISSING';return ' '.join(sorted(x))
control(lambda:same(swap(roots[0]['project_closure']),proj(closure('SimpleTwoSided.'+roots[0]['root'])),'replaced root member'))
k=next(k for k in got if graph[k])
control(lambda:same(swap(proj(graph[k])),proj(graph[k]),'replaced edge'))
shutil.copyfile(root/'Types.lean',src/'Types.lean')
raw=run('types',['Types.lean'])
same((out/'types.log').read_bytes(),(root/'types.log').read_bytes(),'type transcript')
decls=rows('types')
need(len(decls)==len({r['declaration']for r in decls})==1233,'names')
lines=raw.splitlines();start=1;tab={}
for num,r in enumerate(decls,2):
 k=r['declaration'];m=re.fullmatch(r'types.log:(\d+)-(\d+)',r['transcript'])
 need(m and int(m[1])==start and int(r['id'])==num,k)
 end=int(m[2]);last=lines[end-1];body=' '.join(' '.join(lines[start-1:end-1]).split())
 a=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",last)
 need(a and a[1]==k and ax(a[2] or '')==axs[k]==r['axioms'],k)
 need(re.sub(r'\.\{[^}]*\}$','',body.split(' : ',1)[0].lstrip('@'))==k and body==r['type'],k)
 need(r['direct_project_dependencies']==proj(graph[k]) and int(r['closure_size'])==len(closure(k)),k)
 need(mods[k]=={r['module']},k);tab[k]=r;start=end+1
need(start==len(lines)+1,'end of transcript')
refs=rows('claim-types');maps=rows('formal-map')
need(len(refs)==596 and len(maps)==len({r['id']for r in maps})==95,'claim coverage')
buckets=collections.defaultdict(list)
sets={k:closure('SimpleTwoSided.'+n)for k,n in [('in_paper','Paper.triangle'),('in_G21H','G21H.triangle'),('in_archive','simple_two_sided')]}
for r in refs:
 k=r['declaration'];t=tab[k];buckets[r['id']].append(r)
 need(all(t[y]==r[y]for y in ['declaration','kind','type','axioms','transcript']),k)
 need(t['id']==r['type_id']and t['direct_project_dependencies']==r['project_direct_dependencies'],k)
 need(all(r[field]==str(int(k in st))for field,st in sets.items()),k)
 fn=t['module']+'.lean';fn=fn if t['module'] in ('Paper','Seat')else 'S/formal/'+fn
 need(r['source']==fn+':'+t['line']and 1<=int(t['line'])<=len((root/fn).read_text().splitlines()),k)
tex=(root/'main.tex').read_text().splitlines()
for row in maps:
 i=row['id'];seq=buckets.pop(i,[])
 need(all(x['tex_lines']==row['tex_lines']for x in seq),i)
 need(' '.join(x['type_id']for x in seq)==row['types_tsv_rows'],i)
 ns=[x['declaration']for x in seq]
 need(' '.join(n.removeprefix('SimpleTwoSided.')for n in ns)==row['declarations'],i)
 need(' '.join(tab[n]['module']+':'+tab[n]['line']for n in ns)==row['source_module_lines'],i)
 need(int(row['project_closure_count'])==len(set().union(*(closure(n)for n in ns))),i)
 need(all(row[field]==proj(set(ns)&st)for field,st in sets.items()),i)
 zone=set()
 for part in row['tex_lines'].split(','):
  pair=part.split('-');zone.update(range(int(pair[0]),int(pair[-1])+1))
 need(hashlib.sha256('\n'.join(tex[j-1] for j in sorted(zone)).encode()).hexdigest()==row['tex_excerpt_sha256'],i)
need(not buckets,'unmapped references')
print('PASS 2171 constants, 12155 edges, 11 closures, 1233 types, 596 cross-references, 95 claims')

rec=dict(inputs=h(root/'INPUTS'),cold=h(cold/'result.json'),constants=len(got),names=names,modules=len(base)+2,files={str(p.relative_to(out)):h(p)for p in out.rglob('*')if p.is_file()})
(out/'result.json').write_text(json.dumps(rec,indent=2)+'\n')
print('PASS',len(base),'base modules and Seat + Paper with',len(names),'explicit additions and',len(got),'kernel constants')
