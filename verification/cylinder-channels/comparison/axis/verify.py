"""Verify both AxisCylinder source graphs and their recorded checks.

The default mode uses the repository's sparse comparison checkout. Use
--upstream to reapply the published 4.35 port recipe to a pinned lean/ tree.
--prepare DIR materializes one complete graph. Add --selected for the trimmed
graph, --build to recompile, and --fresh to run a fresh kernel replay.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from graphlib import TopologicalSorter
from pathlib import Path

base = Path(__file__).resolve().parent
evidence = base / 'evidence'
root = 'AxisCylinder'
goal = 'FieldTarget.PrimePairs.AxisCylinder.supplied_erh'
commit = '0a7d702ba75db81ba09de7600adeefcd637588c1'
lean_commit = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
recipe_hash = '2e3cebe4c49b1144c68ff8b2e63c780690ebb875a32a810f6f8820246dff9758'
width = 'OAI.LinearAlgebra.SpectralBooks.AngularWidth'
valid = re.compile(r'[\w]+(?:\.[\w]+)*')
digest = re.compile('[a-f0-9]{64}')
standard = {'propext','Classical.choice','Quot.sound'}
report = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)

def read(p):
    return p.read_text(encoding='utf8')

def record(name):
    return json.loads(read(evidence/(name+'.json')))

def sha(body):
    return hashlib.sha256(body.encode('utf8')).hexdigest()

def matches(body,h):
    return h in {sha(body),sha(body.replace('\n','\r\n'))}

def path(home,n,suffix='.lean'):
    assert valid.fullmatch(n),n
    return home.joinpath(*n.split('.')).with_suffix(suffix)

def imports(body):
    return sorted(set(re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',body)))

def check_reports(n,body,log):
    assert not re.search(r'error:|warning:|sorryAx|Lean.ofReduceBool',log),n
    names=re.findall(r'^\s*#print axioms (\S+)',body,re.M)
    rows=report.findall(log)
    assert len(names)==len(rows),n
    for (name,axioms),expected in zip(rows,names,strict=True):
        assert name==expected or name.endswith('.'+expected),(name,expected)
        assert {x.strip() for x in axioms.split(',') if x.strip()}<=standard,name
    return len(names)

def upstream_source(upstream,port,n,m):
    body=read(path(upstream,n))
    assert sha(body)==m['upstream'],('original',n)
    if n in port:
        recipe=port[n]
        assert sha(body)==recipe['before'],n
        for start,end,text in reversed(recipe['edits']):
            assert 0<=start<=end<=len(body)
            body=body[:start]+text+body[end:]
        assert sha(body)==recipe['after'],('4.35 port',n)
    return body

def select(body,n,m):
    assert sha(body)==m['stock'] and digest.fullmatch(m['originalSha256']),n
    lines=body.splitlines()
    ls=[]
    if n==width:
        ls.append('/- Selection from OpenAI math '+commit+', Apache-2.0.\n'
                  '   This version omits the independent spherical integral results. -/')
    assert all(valid.fullmatch(x) for x in m['addImports'])
    ls.extend('import '+x for x in m['addImports'])
    last=0
    for start,end in m['ranges']:
        assert last<start<=end<=len(lines),n
        ls.extend(lines[start-1:end])
        last=end
    return '\n'.join(ls)+'\n'

def order(graph,suppliers):
    seen=set()
    pending=[root]
    side=set()
    while pending:
        n=pending.pop()
        if n in seen: continue
        seen.add(n)
        for k in graph[n]:
            if k in graph: pending.append(k)
            elif k.split('.')[0] not in {'Mathlib','Batteries','Lean'}: side.add(k)
    assert side==set(suppliers),sorted(side^set(suppliers))
    assert not any(n.endswith(('.Primes.Theorem','.ExtendedRiemannHypothesis.Main')) for n in seen)
    return list(TopologicalSorter({n:sorted(set(graph[n])&seen) for n in sorted(seen)}).static_order())

def verify(upstream,recipe):
    manifest=record('sources')
    assert (manifest['root'],manifest['target'])==(root,goal)
    assert manifest['upstreamCommit']==commit and manifest['portRecipe']==recipe_hash
    assert 'version 4.35.0,' in manifest['compiler'] and lean_commit in manifest['compiler']
    graph=record('imports')
    assert sha(json.dumps(graph,sort_keys=True,separators=(',',':')))==manifest['importsHash']
    modules=manifest['modules']
    edits=manifest['selected']
    assert set(modules)==set(graph) and set(edits)<=set(graph)
    assert {n for n in edits if n.startswith('OAI.')}=={width}
    if upstream:
        recipe_body=read(recipe)
        assert matches(recipe_body,recipe_hash)
        port=json.loads(recipe_body)
    shared=json.loads(read(base.parent/'evidence/modules.json'))['modules']
    stock=record('build')
    assert set(stock['objects'])==set(graph)
    assert all(digest.fullmatch(h) for h in stock['objects'].values())
    bodies={}
    added=set()
    count=0
    for n,m in modules.items():
        assert valid.fullmatch(n) and digest.fullmatch(m['sha256']),n
        assert graph[n]==sorted(set(graph[n])) and all(valid.fullmatch(x) for x in graph[n])
        if n.startswith('OAI.'):
            assert digest.fullmatch(m['upstream']),n
            if not upstream: continue
            body=upstream_source(upstream,port,n,m)
        else:
            own=n.startswith('Axis')
            assert m['source']==('source/' if own else '../source/')+n+'.lean',n
            body=read(base/m['source'])
            if own:
                added.add(n)
                row=stock['reports'][n]
                assert sha(body)==row['source'] and digest.fullmatch(row['originalSha256']),n
                checked=check_reports(n,body,row['log'])
                assert checked>0 and row['replay']=='KERNEL_REPLAY '+n
                assert row['axioms']=='AXIOM_ALLOWLIST_PASS '+str(checked)
                count+=checked
            else:
                assert shared[n]['sha256']==m['sha256'] and shared[n]['oleanSha256']==stock['objects'][n],n
        assert sha(body)==m['sha256'] and imports(body)==graph[n],n
        bodies[n]=body
    assert added==set(stock['reports'])
    assert {p.stem for p in (base/'source').glob('*.lean')}==added|{'AngularWidth'}
    suppliers=manifest['suppliers']
    for n,m in suppliers.items():
        assert valid.fullmatch(n) and not n.startswith('OAI.') and digest.fullmatch(m['object'])
        assert re.fullmatch(r'[\w./-]+\.lean',m['path']) and not m['path'].startswith('/') and '..' not in m['path'].split('/')
    stock_order=order(graph,suppliers)
    assert len(stock_order)==len(graph)
    selected_graph=dict(graph)
    selected_bodies=dict(bodies)
    for n,m in edits.items():
        if n==width:
            assert m['source']=='source/AngularWidth.lean'
            body=read(base/m['source'])
            if upstream: assert body==select(bodies[n],n,m),n
        else:
            assert m['originalSha256']==shared[n]['originalSha256'],n
            body=select(bodies[n],n,m)
        assert sha(body)==m['sha256'] and imports(body)==m['imports'],n
        selected_graph[n]=m['imports']
        selected_bodies[n]=body
    trimmed=order(selected_graph,suppliers)
    affected=set()
    for n in trimmed:
        if n in edits or affected.intersection(selected_graph[n]): affected.add(n)
    assert set(edits)<=affected
    for label,names in [('Stock',stock_order),('Selected',trimmed)]:
        print(label,'source graph',len(names),'modules,',sum(n.startswith('OAI.') for n in names),'OpenAI')
    print('Verified',len(added),'new stock module replays and',count,'axiom reports')
    print('Source selection',len(edits),'edited modules,',len(affected),'affected')
    if (evidence/'selected-build.json').is_file():
        built=record('selected-build')
        assert set(built['objects'])==set(trimmed) and set(built['reports'])==affected
        assert all(digest.fullmatch(h) for h in built['objects'].values())
        checks=0
        for n in trimmed:
            if n not in affected:
                assert built['objects'][n]==stock['objects'][n],n
                continue
            info=built['reports'][n]
            assert info['sha256']==edits.get(n,modules[n])['sha256'],n
            assert digest.fullmatch(info['logHash']) and info['warnings']>=0
            if not n.startswith('OAI.'):
                assert sha(info['log'])==info['logHash'] and info['warnings']==0,n
                checks+=check_reports(n,selected_bodies[n],info['log'])
        print('Selected build verified',len(affected),'modules,',checks,'axiom reports')
    return (stock_order,bodies),(trimmed,selected_bodies)

def materialize(directory,order,bodies,lean,build,fresh,selected):
    directory.mkdir(parents=True,exist_ok=False)
    src=directory/'src'
    lib=directory/'lib'
    for n in order:
        p=path(src,n)
        p.parent.mkdir(exist_ok=True,parents=True)
        p.write_text(bodies[n],encoding='utf8',newline='\n')
    print('Prepared',len(order),'Lean sources in',src,flush=True)
    if not build: return
    prefix=Path(subprocess.check_output([lean,'--print-prefix'],text=True).strip()).resolve()
    exe=prefix/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    version=subprocess.check_output([exe,'--version'],text=True)
    assert 'version 4.35.0,' in version and lean_commit in version
    lib.mkdir()
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(lib),*(str(Path(p).resolve()) for p in
        env.get('LEAN_PATH','').split(os.pathsep) if p),str(prefix/'lib/lean')])
    suppliers=record('sources')['suppliers']
    preflight=src/'CheckAxisSuppliers.lean'
    preflight.write_text(''.join('import '+n+'\n' for n in sorted(suppliers)),encoding='utf8')
    subprocess.run([exe,'-j1','--tstack=65536',preflight.name],env=env,cwd=src,check=True)
    for pos,n in enumerate(order,1):
        p=path(src,n)
        out=path(lib,n,'.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        assert read(p)==bodies[n]
        flags=['-j2','--tstack=65536','-DautoImplicit=false','-DmaxHeartbeats=4000000']
        if not n.startswith('OAI.'): flags.append('-DwarningAsError=true')
        run=subprocess.run([exe,*flags,'-o',out,p.relative_to(src)],env=env,cwd=src,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=run.stdout.decode('utf8',errors='replace')
        if run.returncode:
            print(log,flush=True)
            run.check_returncode()
        assert 'sorry' not in log,n
        if not n.startswith('OAI.'): check_reports(n,bodies[n],log)
        if pos%20==0 or n==root: print(pos,len(order),n,flush=True)
    if fresh:
        audit=directory/'audit'
        audit.mkdir()
        for name in ['dependencies.py','Trace.lean','Fresh.lean','fresh_replay.py','fresh_modules.py']:
            shutil.copyfile(base.parent/'audit'/name,audit/name)
        args=['--label','axis','--lean',str(exe),'--lean-path',env['LEAN_PATH']]
        for tool,extra in [('fresh_replay.py',['--module',root,'--target',goal]),('fresh_modules.py',[])]:
            subprocess.run([sys.executable,'-B','-X','utf8',tool,*args,*extra],env=env,cwd=audit,check=True)
        subprocess.run([exe,'-j1','--tstack=65536','-DwarningAsError=true','-DautoImplicit=false',
                        base/'AxisPaths.lean'],cwd=audit,env=env,check=True)
        check=[sys.executable,'-B','-X','utf8',base/'audit.py','--check-run',
               '--graph',audit/'graph.ndjson','--fresh',audit/'fresh_axis']
        if selected: check.append('--selected')
        subprocess.run(check,cwd=audit,env=env,check=True)
        print('Fresh replay and graph saved in',audit)

def main():
    if not __debug__: raise RuntimeError('Run Python with assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--upstream',type=Path,help='Pinned OpenAI math lean/ containing OAI/')
    p.add_argument('--port-recipe',type=Path,default=base.parents[2]/'public-comparison/port435.json')
    p.add_argument('--prepare',type=Path,help='Create a new working directory')
    p.add_argument('--selected',action='store_true',help='Use the source selection for preparation and builds')
    p.add_argument('--build',action='store_true',help='Recompile with project suppliers on LEAN_PATH')
    p.add_argument('--fresh',action='store_true',help='Replay the compiled root in an empty environment')
    p.add_argument('--lean',default='lean')
    args=p.parse_args()
    if (args.prepare and not args.upstream) or (args.build and not args.prepare) or (args.fresh and not args.build):
        p.error('--fresh needs --build, --build needs --prepare DIR, --prepare needs --upstream DIR')
    graphs=verify(args.upstream,args.port_recipe)
    subprocess.run([sys.executable,'-B','-X','utf8',base/'audit.py'],check=True)
    if args.prepare:
        materialize(args.prepare.resolve(),*graphs[int(args.selected)],args.lean,args.build,args.fresh,args.selected)
if __name__=='__main__':
    main()
