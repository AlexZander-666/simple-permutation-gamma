"""Read records offline or run the Lean compiler in a new private directory."""
import argparse, collections, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tomllib
from pathlib import Path as P

S=P(__file__).resolve().parent
TRI='G21HTriangle'
FLAGS=['-j1','-DwarningAsError=true']
AX={'Classical.choice','Quot.sound','propext'}
def need(ok,why):
    if not ok: raise ValueError(why)
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def lines(p):return p.read_text(encoding='utf8').splitlines()
def load(p):return json.loads(p.read_text(encoding='utf8'))
def hashes(p):
    d={}
    for line in lines(p):
        h,k=line.split('  ',1)
        need(re.fullmatch('[a-f0-9]{64}',h) and k not in d and not P(k).is_absolute()
             and '..' not in P(k).parts and str(P(k))==k,k)
        d[k]=h
    return d
def sealed(root):
    files={}
    for p in root.rglob('*'):
        need(not p.is_symlink(),p)
        if p.is_dir():continue
        need(p.is_file(),p)
        if p!=root/'SHA256SUMS':files[str(p.relative_to(root))]=digest(p)
    need(files==hashes(root/'SHA256SUMS'),'file set or digest mismatch in '+root.name)
    return digest(root/'SHA256SUMS')
def rows(p):return [line.split('\t') for line in lines(p)]
def source():
    global mods,core,imports,names,inventory,lock
    sid=sealed(S)
    table=rows(S/'modules.tsv')[1:]
    mods=[r[0] for r in table];core=mods[:-1]
    need(len(set(mods))==len(mods)==83 and mods[-1]==TRI,'module list')
    need({p.stem for p in (S/'formal').glob('*.lean')}==set(mods),'formal files')
    old=load(S/'baseline.json')['old_inputs']
    stages=['archived','supplement21','supplement11','triangle']
    need([sum(r[1]==k for r in table) for k in stages]==[50,21,11,1],'cohorts')
    imports={}; ext=set(); stage={}
    for m,g,h,local,external in table:
        p=S/'formal'/(m+'.lean')
        need(re.fullmatch('[A-Za-z][A-Za-z_0-9]*',m) and digest(p)==h,m)
        need((g=='archived' and old.get('formal/'+p.name)==h) or
             (g!='archived' and 'formal/'+p.name not in old),m)
        src=p.read_text()
        need(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|run_cmd)\b|#eval|debug\.skipKernelTC',src),m)
        im=re.findall(r'^import (\S+)$',src,re.M)
        need(len(im)==len(re.findall(r'^\s*(?:(?:meta|public|private)\s+)*import\b',src,re.M)),m)
        pr=[k for k in im if k in mods]; dep=[k for k in im if k not in mods]
        need(','.join(pr)==local and ','.join(dep)==external,m)
        need(all(k in stage and stage[k]<=stages.index(g) for k in pr),m)
        need(all(k.startswith('Mathlib.') for k in dep),m)
        imports[m]=im;stage[m]=stages.index(g);ext.update(dep)
    need(len(ext)==43 and imports[TRI]==['G21HMain'],'import closure')
    inventory=rows(S/'inventory.tsv');names=[r[3] for r in inventory]
    need(len(names)==len(set(names))==1170 and names[1007]=='no_simple_counterexample','inventory')
    code={m:lines(S/'formal'/(m+'.lean')) for m in core}
    for m,i,kind,n in inventory:
        need(1<=int(i)<=len(code[m]),n)
        found=re.search(r'\b'+re.escape(kind)+r'\s+([^ (:{]+)',code[m][int(i)-1])
        need(found and (n==found[1] or n.endswith('.'+found[1])),n)
    for f,ns in [('G21HTypes',names[:1007]),('AdditionalTypes',names[1008:])]:
        text=(S/'checks'/(f+'.lean')).read_text()
        need(text.endswith(''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in ns)),f)
    lock=load(S/'lake-manifest.json')['packages']
    need(len(lock)==9 and all(k['type']=='git' for k in lock),'dependencies')
    lake=tomllib.loads((S/'lakefile.toml').read_text())
    mathlib=next(x for x in lock if x['name']=='mathlib')
    need(lake['require']==[dict(name='mathlib',git=mathlib['url'],rev=mathlib['rev'])],'Lake dependency')
    for k in ['lake-manifest.json','lean-toolchain']:need(old['formal/'+k]==digest(S/k),k)
    print('PASS S',sid,'83 modules, 43 explicit Mathlib imports, 1170 source locations')
    return sid
def dep_lines(m):
    return ['TOOL/lib/lean/Init.olean']*2+[
        'OBJECTS/'+k+'.olean' if k in mods else
        'PACKAGES/mathlib/.lake/build/lib/lean/'+k.replace('.','/')+'.olean' for k in imports[m]]
def clean(text,m):
    need(not re.search('error:|warning:|sorryAx',text),m)
def replay(text,m):
    need(text==f'start replay {m}\npassed replay {m}\n','replay '+m)
def script(name):
    return S/'checks'/(name+'.lean')
def audit_logs(audit,identity):
    text=audit['G21HAudit']
    for k,v in audit.items():
        if k!='G21HNegative':clean(v,k)
    neg=audit['G21HNegative']
    need(neg.count('error:')==1 and 'type mismatch' in neg.lower() and 'G21H.main' in neg,'negative test')
    need(text.count('G21H-COMPLETE')==1 and text.rstrip().endswith('G21H-COMPLETE'),'audit truncated')
    graph=collections.defaultdict(set);occ=collections.defaultdict(set);paths={};used=set()
    for line in text.splitlines():
        fields=line.split('\t')
        if fields[0]=='PATH':
            _,m,p=fields
            need(m not in paths,m);paths[m]=p
            if m in core:need(p=='OBJECTS/'+m+'.olean',m)
            else:need(p.startswith(('TOOL/lib/lean/','PACKAGES/')) and p.endswith('.olean'),p)
        elif fields[0]=='CONST':
            _,m,n,ax=fields
            need(m in core and m not in occ[n] and (not occ[n] or (n.endswith('.eq_1') and n not in names)),n)
            need(ax.startswith('#[') and ax.endswith(']'),n)
            used.update(ax[2:-1].split(', ') if ax[2:-1] else [])
            occ[n].add(m)
        elif fields[0]=='EDGE':
            _,n,d=fields;graph[n].add(d)
    need(used==AX and len(occ)==2085 and len(paths)==4309+82,'axioms / constants / paths')
    need(set(core)<=paths.keys() and set.union(*occ.values())==set(core),'module coverage')
    for m,_,_,n in inventory:need(occ.get(n)=={m},n)
    for n,d in graph.items():need(n in occ and d<=occ.keys(),n)
    closures={}
    for rule in lines(S/'closures.txt'):
        key,yes,no=rule.split('\t')
        pre='SimpleTwoSided.';todo=[pre+key];seen=set()
        while todo:
            n=todo.pop()
            if n not in seen:seen.add(n);todo.extend(graph[n])
        for d in yes.split()+no.split():
            need(pre+d in occ and ((pre+d in seen)==(d in yes.split())),(key,d))
        closures[key]=sorted(seen)
    spec=importlib.util.spec_from_file_location('audit_check',S/'checks/audit_check.py')
    ck=importlib.util.module_from_spec(spec);spec.loader.exec_module(ck)
    ck.names=names[:1007]+names[1008:]
    types=audit['G21HTypes']+audit['AdditionalTypes']
    need(ck.check(types)==(1169,sorted(AX)),'typed declarations')
    ck.controls(types)
    ck.target='SimpleTwoSided.G21F.claim_from_rows'
    ck.check(types)
    bad=types.replace(ck.target+' : SimpleTwoSided.Claim',ck.target+' : False → SimpleTwoSided.Claim')
    need(types!=bad,'control unchanged')
    try:ck.check(bad)
    except ValueError:print('PASS rejected extra premise')
    else:raise ValueError('accepted extra premise')
    need("'no_simple_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]" in identity.splitlines(),'Identity')
    for n in ['Index','extend','restrict_expansion','triangle']:
        head="'SimpleTwoSided.G21H."+n+"' "
        need(any(head+tail in audit['G21HRead'].splitlines() for tail in
             ['does not depend on any axioms','depends on axioms: [propext, Classical.choice, Quot.sound]']),n)
    print('PASS 2085 distinct kernel constants, 1169 type/axiom entries + Identity, 4 triangle entries')
    print('PASS closure sizes', {k:len(v) for k,v in closures.items()},'and rejected unrestricted uniqueness')
    return closures,{v for k,v in paths.items() if k not in core}
def commands(records):
    expected=[(p,m) for m in core for p in ('deps','compile')]+[('replay',m) for m in core]
    expected += [('audit',m) for m in ['G21HAudit','G21HTypes','G21HNegative']]
    expected += [(p,TRI) for p in ('deps','compile','replay')]+[('audit','G21HRead')]
    for (phase,m),row in zip(expected,records,strict=True):
        late=m in (TRI,'G21HRead')
        fn=m+'.lean'
        args={'deps':['--deps',fn],'compile':['-o',('' if late else 'OBJECTS/')+m+'.olean',fn],
              'replay':['CHECKS/Replay.lean'],'audit':[('CHECKS/' if late else 'AUDIT/')+fn]}[phase]
        need((row['phase'],row['module'])==(phase,m) and row['exit']==int(m=='G21HNegative'),m)
        need(row['argv']==[('lean' if late else 'TOOL/bin/lean'),*FLAGS,*args],m)
        need(row['env']==({'LEAN_SUBJECT':m} if phase=='replay' else {}),m)
def records(V,sid):
    vid=sealed(V);run=load(V/'run.json')
    need(run['source_manifest_sha256']==sid and run['source_commit'] is None,'S/V binding')
    need(run['source_inputs']==hashes(S/'SHA256SUMS'),'S file map')
    need(run['evidence']=={k:v for k,v in hashes(V/'SHA256SUMS').items() if k!='run.json'},'V file map')
    commands(load(V/'commands.json'))
    delta=load(V/'dependency-delta.json')
    old={n for m,g,*_ in rows(S/'modules.tsv')[1:] if g=='archived' for n in imports[m] if n.startswith('Mathlib.')}
    new={n:m for m in mods for n in imports[m] if n.startswith('Mathlib.') and n not in old}
    need(len(old)==39 and len(new)==4 and new==delta['additional_direct_imports'],'import delta')
    need(delta['prior_71']['main_closure_sha256']==digest(V/'audit/G21H.main.closure'),'prior closure')
    need(run['historical']['compiled_and_replayed']==len(core) and run['historical']['separate_replayed']==[TRI],'scope')
    need(run['additional_types']['exit']==0 and run['additional_types']['log']=='audit/AdditionalTypes.log','additional audit')
    direct=set()
    for m,(name,h,obj) in zip(mods,rows(V/'objects.tsv')[1:],strict=True):
        need(m==name and h==digest(S/'formal'/(m+'.lean')) and re.fullmatch('[0-9a-f]{64}',obj),m)
        logs={p:(V/'logs'/(p+'.'+m+'.log')).read_text() for p in ('compile','deps','replay')}
        need(logs['deps'].splitlines()==dep_lines(m),'direct dependencies '+m)
        direct.update(x for x in dep_lines(m) if not x.startswith('OBJECTS/'))
        replay(logs['replay'],m);clean(logs['compile'],m)
    audit={k:(V/'audit'/(k+'.log')).read_text() for k in ['G21HAudit','G21HTypes','G21HNegative','AdditionalTypes']}
    audit['G21HRead']=(V/'audit/triangle.log').read_text()
    closures,ext=audit_logs(audit,(V/'logs/compile.Identity.log').read_text())
    for k,ns in closures.items():need(ns==lines(V/'audit'/(k+'.closure')),k)
    allfiles=hashes(V/'external.sha256')
    need(set(allfiles)=={x+s for x in ext for s in ('','.private','.server')},'transitive dependencies')
    need({k:allfiles[k] for k in direct}==hashes(V/'direct.sha256'),'direct hashes')
    need(lines(V/'dependencies.txt')[1:]==[k['name']+' '+k['rev']+' clean tracked files '+('source only' if k['name']=='Cli' else 'cache') for k in lock],'dependency revisions')
    print('PASS V',vid,'253 historical commands, 82 + 1 replay logs, 4309 external modules')

def build(args,sid,V):
    tool=args.toolchain.resolve(strict=True);pkgs=args.packages.resolve(strict=True)
    out=args.out.resolve()
    need(not any(out.is_relative_to(p) for p in [S,tool,pkgs]+([V] if V else [])),'use a separate output directory')
    need(all(':' not in str(p) and '\n' not in str(p) for p in [tool,pkgs,out]),'path separator')
    out.mkdir(mode=0o700)
    obj=out/'objects';src=out/'code';logs=out/'logs'
    for p in [obj,src,logs,out/'tmp',out/'cache',out/'home']:p.mkdir()
    libs=[pkgs/k/'.lake/build/lib/lean' for k in sorted(x['name'] for x in lock if x['name']!='Cli')]
    need(all(p.is_dir() for p in libs),'eight prebuilt dependency libraries required')
    lean=tool/'bin/lean';corelib=tool/'lib/lean'
    need(lean.is_file() and (corelib/'LeanChecker.olean').is_file(),'Lean installation incomplete')
    for m in mods:
        need(not any((p/(m+'.olean')).exists() for p in libs+[corelib]),'shadow module '+m)
    env=dict(HOME=str(out/'home'),PATH=str(tool/'bin')+':/usr/bin:/bin',LANG='C.UTF-8',
             TMPDIR=str(out/'tmp'),LEAN_NUM_THREADS='1',LAKE_CACHE_DIR=str(out/'cache'),
             GIT_OPTIONAL_LOCKS='0',LEAN_PATH=':'.join(map(str,[obj]+libs)))
    def dependencies():
        data=subprocess.check_output([sys.executable,'-IB',S/'checks/dependencies.py',pkgs],
                                     cwd=S,env=env,text=True)
        need('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in data,'Lean commit')
        return data
    start=dependencies()
    (out/'dependencies.txt').write_text(start)
    if args.strict:
        need(V and start==(V/'dependencies.txt').read_text(),'reference environment required')
        for f in ['tool.sha256','external.sha256']:
            files=hashes(V/f)
            for k,h in files.items():
                top,part=k.split('/',1)
                base={'TOOL':tool,'PACKAGES':pkgs}[top]
                q=base/part
                need(q.resolve().is_relative_to(base) and digest(q)==h,k)
            print('PASS reference bytes',f,len(files))
    def norm(txt):
        for root,label in [(obj,'OBJECTS'),(pkgs,'PACKAGES'),(tool,'TOOL'),(S/'checks','CHECKS')]:
            txt=txt.replace(str(root)+'/',label+'/')
        return txt
    def run(label,argv,subject=None,negative=False):
        overrides={'LEAN_SUBJECT':subject} if subject else {}
        cmd=[str(lean),*FLAGS,*map(str,argv)]
        r=subprocess.run(cmd,cwd=src,env=env|overrides,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        txt=norm(r.stdout)
        (logs/(label+'.log')).write_text(txt)
        with (out/'commands.jsonl').open('a') as f:
            print(json.dumps(dict(command=cmd,env=overrides,exit=r.returncode)),file=f)
        need(r.returncode==int(negative),label+' exit '+str(r.returncode))
        if not negative:clean(txt,label)
        return txt
    def compile_module(m):
        fn=m+'.lean';q=src/fn;target=obj/(m+'.olean')
        need(not q.exists() and not target.exists(),m)
        shutil.copyfile(S/'formal'/fn,q)
        need(digest(q)==digest(S/'formal'/fn),fn)
        paths=run('deps.'+m,['--deps',fn]).splitlines()
        need(paths==dep_lines(m),'unexpected dependency path '+m)
        run('compile.'+m,['-o',target,fn])
        need(target.is_file() and target.stat().st_size and target.stat().st_nlink==1,m)
        print('compiled',m,flush=True)
    def kernel(m):
        replay(run('replay.'+m,[script('Replay')],subject=m),m)
        print('replayed',m,flush=True)
    def audit(k):return run(k,[script(k)],negative=k=='G21HNegative')
    need(not any(obj.iterdir()) and not any((out/'cache').iterdir()),'dirty output')
    if args.mode=='smoke':
        # Include each new direct Mathlib import in a throwaway import check.
        old={n for m,g,*_ in rows(S/'modules.tsv')[1:] if g=='archived' for n in imports[m]}
        extra=sorted({n for m in mods for n in imports[m] if n.startswith('Mathlib.')}-old)
        need(len(extra)==4,extra)
        test=src/'Probe.lean'
        test.write_text(''.join('import '+n+'\n' for n in extra))
        paths=run('probe.deps',['--deps',test.name]).splitlines()
        need(paths[2:]==['PACKAGES/mathlib/.lake/build/lib/lean/'+n.replace('.','/')+'.olean' for n in extra],paths)
        run('probe',[test.name])
        compile_module('Claim');kernel('Claim')
        print('PASS four extra imports and one root module')
    else:
        for m in core:compile_module(m)
        for m in core:kernel(m)
        checks={k:audit(k) for k in ['G21HAudit','G21HTypes','G21HNegative','AdditionalTypes']}
        compile_module(TRI);kernel(TRI)
        checks['G21HRead']=audit('G21HRead')
        closures,external=audit_logs(checks,(logs/'compile.Identity.log').read_text())
        with (out/'external.sha256').open('w') as f:
            for ref in sorted(external):
                top,part=ref.split('/',1);root={'TOOL':tool,'PACKAGES':pkgs}[top]
                for suffix in ['','.server','.private']:
                    path=root/(part+suffix)
                    if suffix and not path.exists():continue
                    need(path.resolve().is_relative_to(root),ref)
                    print(digest(path),ref+suffix,sep='  ',file=f)
        if V:
            for k,ns in closures.items():need(ns==lines(V/'audit'/(k+'.closure')),k)
            if args.strict:need(hashes(out/'external.sha256')==hashes(V/'external.sha256'),'external bytes')
    need(dependencies()==start,'dependency change')
    need(sealed(S)==sid,'source change')
    files={str(p.relative_to(out)):digest(p) for p in sorted(out.rglob('*')) if p.is_file()}
    report=dict(mode=args.mode,source_manifest_sha256=sid,strict_reference=args.strict,files=files)
    (out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    print('PASS',args.mode,'S',sid)
def main():
    os.umask(0o077)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['records','smoke','full'])
    for key in ['records','toolchain','packages','out']:parser.add_argument('--'+key,type=P)
    parser.add_argument('--strict',action='store_true',help='compare reference compiler and external binary hashes before Lean runs')
    args=parser.parse_args()
    V=args.records.resolve(strict=True) if args.records else None
    if args.mode=='records' and (not V or args.strict):parser.error('records needs --records V and no --strict')
    if args.mode!='records' and not (args.toolchain and args.packages and args.out):parser.error('provide --toolchain --packages --out')
    if args.strict and not V:parser.error('--strict requires --records V')
    sid=source()
    if V:records(V,sid)
    if args.mode!='records':build(args,sid,V)
if __name__=='__main__':main()
