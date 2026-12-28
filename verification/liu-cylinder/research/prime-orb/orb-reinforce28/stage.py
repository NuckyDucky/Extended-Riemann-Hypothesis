"""Check cumulative one-module repairs using the original untouched consumers.
No compilation is started here. Use Run.ps1 for each generated Lean job.
"""
from ledger import *
from seal import verify,receipt
from exchange import OLD,NEW,EX
import gzip
P='OAI.NumberTheory.ExtendedRiemannHypothesis.'
T='OAI.NumberTheory.Transcendence.Tensor.Diagonal.'
# Pure helpers are compiled in the Mathlib-only scope. The public supplier
# imports them alongside the declared predecessor modules.
math_helpers={'Numeric':['OrbFuel'],'Scale':['OrbMean'],'Generate':['OrbHull']}
def added(j):return [stages[j][2]]+math_helpers.get(stages[j][0],[])
def pure_chain(j):return [m for i in range(j+1) for m in added(i)[1:]]
# Key, old module, new module, allowed immediate imports, additionally barred imports.
stages=[
    ('CenteredPrice',OLD,NEW,[],[]),
    ('ViewSum',P+'Price.View.Sum','OrbViewSum',[P+'Price.View.API',P+'Price.Soft'],[P+'Price.Sum']),
    ('LayoutSum',P+'Price.Sum','OrbLayoutSum',['OrbViewSum'],[]),
    ('Sampling',P+'Price.Sampling','OrbSampling',[P+'Price.ProductFormula'],[]),
    ('Numeric',T+'SeparatorNumeric','OrbNumeric',[T+'SeparatorGraded','OrbFuel',T+'DSLArithmetic'],[]),
    ('Scale',P+'Price.Scale','OrbPriceScale',[P+'Price.Soft','OrbMean'],[]),
    ('Residue',P+'Price.Residue','OrbResidue',[P+'Price.ProductFormula',P+'Price.Tangent',P+'Price.Basic',P+'Price.Soft','OAI.NumberTheory.Transcendence.Arith.Place.Value'],[]),
    ('Generate',P+'Price.Geometry.Generate','OrbGenerate',[P+'Price.Geometry.Base','OrbHull'],[]),
]
roots=['OrbArithmetic.'+x for x in ('ByOrbit.statement','ByFirst.statement','ByDigits.statement',
                                    'Sharp.FromChannel.chebotarev','Cylinders.orbit_paid')]
def path(j):return EX if j==0 else BASE/('step-'+stages[j][0])
def hashcheck(j):
    if j<0:
        verify()
        return sha(SUP/'sealed.json')
    root=path(j)
    seal=read(root/'sealed.json')
    check(seal['baseline' if j==0 else 'parent']==hashcheck(j-1),'parent record',j)
    for f,h in seal['files'].items():check(sha(BASE/f)==h,'sealed file changed',f)
    for m in (['OrbCharge',NEW] if j==0 else added(j)):producer(m)
    return sha(root/'sealed.json')
def producer(m):
    receipt(m)
    files=read(BASE/(m+'.receipt.json'))['outputs']
    check(m+'.olean' in files,'no main object',m)
    for f,h in files.items():check(sha(BASE/'private'/f)==h.lower(),'object changed',f)
    observed={p.name for p in (BASE/'private').glob(m+'.olean*')}
    check(set(files)>=observed,'untracked object',observed-set(files))
def graph(directory):
    p=directory/'graph.tsv'
    if p.exists():r=rows(p)
    else:
        with gzip.open(p.with_suffix('.tsv.gz'),'rt',encoding='utf-8-sig') as f:
            r=[s.rstrip('\r\n').split('\t') for s in f]
    names=[x[1] for x in r]
    check(len(set(names))==len(names),'duplicate owner')
    def listed(u):return frozenset(names[int(k)] for k in u.split(',') if k)
    return {n:(m,t,b,listed(uses),listed(ty)) for m,n,t,b,uses,ty in r}
def walk(g,r):
    todo=[r];result={r}
    for n in todo:
        for k in g[n][3]:
            if k not in result:
                todo.append(k)
                result.add(k)
    return result
def cut(j):
    key,old,new,imports,extra=stages[j]
    origin=path(j-1)
    folder=BASE/'removed'/key
    before=graph(origin)
    local={m for m,l,_ in rows(origin/'modules.tsv') if l=='true'}
    private={m for i in range(j) for m in added(i)}|{'OrbCharge'}
    gone={k for k,v in before.items() if v[0]==old}
    check(gone and not {n for n in gone if before[n][2]=='true'},'unusable withdrawal',old)
    rev=defaultdict(set)
    for n,(_,_,_,kids,_) in before.items():
        for k in kids:rev[k].add(n)
    up=set(text(origin/'resident.txt').splitlines())
    check(not up&gone,'retired names resident upstream',up&gone)
    blocked=set(gone);todo=sorted(gone)
    for n in todo:
        for k in sorted(rev[n]-blocked-up):
            blocked.add(k)
            todo.append(k)
    stay=set(before)-gone
    direct=sorted((n,before[n][0],'signature' if k in before[n][4] else 'term',k)
        for k in gone for n in rev[k]-gone)
    table(folder/'direct.tsv',[('consumer','consumer_module','role','supplier')]+direct)
    check(all(not k.startswith('_private.') for n,m,e,k in direct),'external private key',old)
    names={n:i for i,n in enumerate(before)}
    table(folder/'withdrawn.tsv',[('id','name','kind','external_consumers')]+[
        (names[n],n,'theorem' if before[n][1]=='true' else 'other',len(rev[n]-gone)) for n in sorted(gone)])
    def role(n):return 'signature' if blocked&before[n][4] else 'term'
    out=[(before[n][0],n,role(n),'original' if before[n][0] in local else
          'previous_repair' if before[n][0] in private else 'shared') for n in sorted(stay&blocked)]
    table(folder/'blocked.tsv',[('module','name','role','location')]+out)
    impacted=[(r,len((seen:=walk(before,r))&gone),
               ','.join(sorted({k for n,m,e,k in direct if n in seen}))) for r in roots]
    table(folder/'targets.tsv',[('name','withdrawn_in_closure','first_lost')]+impacted)
    counts=dict(module=old,removed=len(gone),blocked_pending=len(out),direct_consumers=len(set(t[0] for t in direct)),
        direct_edges=len(direct),direct_suppliers=len(set(t[3] for t in direct)),distinct_user_modules=len(set(t[1] for t in direct)),
        blocked_local=sum(a=='original' for m,n,b,a in out),affected_local_modules=len({m for m,n,b,a in out if a=='original'}),
        previous_repairs=sum(a=='previous_repair' for m,n,b,a in out),by_role=dict(Counter(x[2] for x in out)))
    save(folder/'counts.json',counts)
    print(counts)
    return before,gone
def edited(s,b,a):
    check(s.count(b)==1,'template not unique',b)
    return s.replace(b,a)
cascade={'Residue'}
def ancestors(j,folder,prior,apiLog):
    key,old,new,imports,extra=stages[j]
    clean={s[1] for s in stages[:j+1]}|set(extra)|{new}
    if key not in cascade:return
    observed=re.findall(r'^ANCESTOR (\S+)$',apiLog,re.M)
    need=set(imports)
    check(need<=prior,'unexpected predecessor input',need-prior)
    edges=defaultdict(set)
    for a,b in rows(path(j-1)/'imports.tsv'):
        if b in prior:edges[a].add(b)
    todo=sorted(need)
    for m in todo:
        for b in sorted(edges[m]-need):
            need.add(b);todo.append(b)
    check(not need&clean,'forbidden predecessor',need&clean)
    check(len(observed)==len(need) and set(observed)==need,'ancestor mismatch',set(observed)^need)
    count=re.findall(r'^ANCESTOR_REPLAY (\d+) modules, (\d+) safe declarations$',apiLog,re.M)
    check(len(count)==1 and int(count[0][0])==len(need) and int(count[0][1])>0,'unverified ancestors',count)
    table(folder/'ancestors.tsv',[('module','direct','parent_modules')]+[
        (m,str(m in imports).lower(),','.join(sorted(edges[m]))) for m in sorted(need)])
def interface(j):
    key,old,new,imports,extra=stages[j]
    s=text(BASE/'CheckInterface.lean')
    s=edited(s,OLD,old).replace('removed/CenteredPrice/','removed/'+key+'/')
    s=edited(s,'`OrbCentered','`'+new)
    first=s.index('    unless #[`Init,')
    last=s.index('].contains i.module',first)
    s=s[:first]+'    unless #['+', '.join('`'+m for m in ['Init',*imports])+s[last:]
    banned=[m[1] for m in stages[:j+1]]+extra
    out='  for m in #['+', '.join('`'+m for m in banned)+'] do\n'
    out+='    if env.header.moduleNames.contains m then throw <| IO.userError s!"excluded import {m}"\n'
    out+='    IO.println s!"EXCLUDED_IMPORT {m}"\n'
    s=edited(s,'  let mut expected :',out+'  let mut expected :')
    if key in cascade:
        code=text(BASE/'Ancestors.inc').replace('__SUPPLY__',new)
        code=code.replace('__PRIOR__',', '.join('(`'+a+', `'+b+')' for k,a,b,i,e in stages[:j]))
        code=code.replace('__PRIVATE__',', '.join('`'+x for x in ['OrbCharge']+[m for idx in range(j) for m in added(idx)]))
        first=s.index('  let (_,state) ← importModulesCore')
        last=s.index('  if env.header.moduleNames.contains removed',first)
        suffix=s[last:].replace('if env.header.moduleNames.contains m then','if visited.contains m || env.header.moduleNames.contains m then')
        suffix=suffix.replace('env.toKernelEnv.find?', 'env0.find?').replace('env.toKernelEnv.replay supply','env0.replay supply')
        s=s[:first]+code+suffix
    return s
def replay(j):
    key,old,new,imports,extra=stages[j]
    folder=path(j).name
    s=text(BASE/'ReplaySupported.lean').replace('"supported/','"'+folder+'/')
    swap=', '.join('(`'+a+', `'+b+')' for k,a,b,i,e in stages[:j+1])
    s=edited(s,'  let mut imports : Array Import',f'''  let swaps : Array (Name × Name) := #[{swap}]
  let patchDir := System.FilePath.mk "private"
  let mut imports : Array Import''')
    s=edited(s,'    let path ← findOLean m','''    if swaps.any (·.1 == m) then throw <| IO.userError s!"retired module {m}"
    let path ← findOLean m''')
    s=edited(s,'    let expected := (if own then localDir else shared) / rel','''    let isNew := m == `OrbCharge || swaps.any (·.2 == m)
    let expected := (if own then localDir else if isNew then patchDir else shared) / rel''')
    s=edited(s,'    for i in parts[0].1.imports do','''    for oldImport in parts[0].1.imports do
      let mut i := oldImport
      for (removed,added) in swaps do
        if oldImport.module == removed then
          if m == added then throw <| IO.userError s!"self import {m}"
          i := {oldImport with module := added}
      ''').replace('      \n      links :=','      links :=')
    s=edited(s,'  IO.println s!"LOCAL_SCOPE','''  for (removed,added) in swaps do
    unless names.contains added && !names.contains removed do
      throw <| IO.userError s!"bad substitution {removed}"
    IO.println s!"RETIRED {removed} replaced_by {added}"
  IO.println s!"LOCAL_SCOPE''')
    s=edited(s,'    IO.println s!"SUPPORTED {n}"','    IO.println s!"REFITTED {n}"')
    if pure_chain(j):
        pieces=', '.join('`'+m for m in pure_chain(j))
        s=edited(s,'let isNew := m == `OrbCharge',f'let isNew := #[{pieces}].contains m || m == `OrbCharge')
    return s
def validate(j,parent):
    key,old,new,imports,extra=stages[j]
    folder=path(j);prev=path(j-1);lost=BASE/'removed'/key
    units=added(j)+['Check'+key,'Replay'+key]
    for m in added(j):
        producer(m)
        if m!=new:
            check(read(BASE/(m+'.receipt.json'))['scope']=='clean','impure run',m)
            check(all(u.startswith('Mathlib.') for u in imported(BASE/(m+'.lean'))),'impure imports',m)
    apiLog=receipt('Check'+key);log=receipt('Replay'+key)
    before=graph(prev);after=graph(folder)
    prior={m for m,l,c in rows(prev/'modules.tsv')}
    later={m for m,l,c in rows(folder/'modules.tsv')}
    gone={n for n,v in before.items() if v[0]==old}
    inactive={a for k,a,b,i,e in stages[:j+1]}
    ancestors(j,folder,prior,apiLog)
    check(later==prior-{old}|set(added(j)),'wrong module inventory',later-prior,prior-later)
    check(not inactive&later,'old module returned')
    for k,a,b,i,e in stages[:j+1]:check('RETIRED '+a+' replaced_by '+b+'\n' in log,'swap',a)
    check(all('EXCLUDED_IMPORT '+m+'\n' in apiLog for m in inactive|set(extra)),'barred imports not checked')
    check(all(m not in inactive and p not in inactive for m,p in rows(folder/'imports.tsv')),'old edge')
    check(all(t==th=='true' for m,b,n,t,d,th in rows(folder/'repeats.tsv')),'non-theorem collision')
    prevEdges=Counter((a,new if b==old else b) for a,b in rows(prev/'imports.tsv') if a!=old)
    edges=Counter((a,b) for a,b in rows(folder/'imports.tsv') if a not in added(j))
    check(prevEdges==edges,'unexpected import change',prevEdges-edges,edges-prevEdges)
    api={k for k in gone if not k.startswith('_private.')}
    matched={n:d for n,d in re.findall('^MATCH_INTERFACE (\\S+) body_equal=(true|false)$',apiLog,re.M)}
    check({n for n in matched}==api,'interface inventory',set(matched)^api)
    check(all(after[n][0]==new and after[n][2]=='false' for n in api),'public key owner')
    obsolete=gone-api
    check(not obsolete&set(after),'old private keys returned')
    stable=set(before)-gone
    drift={n for n in stable if before[n]!=after.get(n)}
    # A repeated generated lemma may be read later under a second owner.
    # Require equality of the actual ConstantInfo (including the proof body)
    # recorded by Lean, unchanged dependency lists and a named, pinned pair.
    # Never allow this for handwritten results or for changing signatures.
    allowed={'Sampling':{P+'FlexPrice.real.congr_simp':(P+'Price.Basic','OrbSampling')}}.get(key,{})
    check(drift==set(allowed),'unexpected surviving name, owner, flags, or edges',sorted(drift)[:12])
    if allowed:
        seen=rows(folder/'repeats.tsv')
        for n,(a,b) in allowed.items():
            check(n.endswith('.congr_simp') and before[n][0]==a and after[n][0]==b==new and
                  before[n][1:]==after[n][1:] and before[n][1:3]==('true','false'),'duplicate drift',n)
            check([s for s in seen if s[2]==n]==[[a,b,n,'true','true','true']],'ConstantInfo equality not proved',n)
            check(not any(s[2]==n for s in rows(prev/'repeats.tsv')),'multiple previous owners',n)
        table(folder/'identical-helpers.tsv',[('name','previous_owner','additional_owner','equal_ConstantInfo')]+[
              (n,a,b,'true') for n,(a,b) in allowed.items()])
    check(all(v[0] in added(j) for k,v in after.items() if k not in before),'unexpected additions')
    up=set(text(folder/'resident.txt').splitlines())
    check(not up&{n for n,v in after.items() if v[0] in added(j)},'upstream repair')
    checked=sum(v[2]=='false' for v in after.values())
    check(f'KERNEL_REPLAY {len(later)} modules, {checked} safe declarations, {len(up)} already in upstream' in log,'kernel')
    direct=[(a,b) for a,m,e,b in rows(lost/'direct.tsv')[1:]]
    out=[('root','parent_reached','current_reached','directly_replaced_interfaces','new_module_terms','old_module_terms')]
    for root in roots:
        check('REFITTED '+root in log,root)
        x=walk(before,root);y=walk(after,root)
        uses={b for a,b in direct if a in x}
        check(uses<=y,'lost key',root,uses-y)
        check(not {k for k in y if after[k][0] in inactive},'leak',root)
        out.append((root,len(x),len(y),len(uses),sum(after[k][0] in added(j) for k in y),0))
    table(folder/'endpoints.tsv',out)
    totals=dict(retired=old,producer=new,public=len(api),different_terms=sum(d=='false' for d in matched.values()),
        retired_private=len(obsolete),retained_names=len(stable),retained_checked=sum(before[n][2]=='false' for n in stable),
        kernel_safe=checked,modules=len(later),imports_redirected=sum(b==old for a,b in rows(prev/'imports.tsv')),
        cumulative_retired=len(inactive),total_names=len(after),resident=len(up))
    if added(j)[1:]:totals['mathlib_helpers']=added(j)[1:]
    if allowed:totals['identical_helper_owner_changes']=len(allowed)
    # Only compress a new scratch graph written here, with full round-trip verification.
    p=folder/'graph.tsv';z=folder/'graph.tsv.gz'
    if p.exists():
        check(p.stat().st_nlink==1 and not p.is_symlink(),'linked graph')
        raw=p.read_bytes()
        if not z.exists():
            with z.open('xb') as f:f.write(gzip.compress(raw,compresslevel=5,mtime=0))
        check(gzip.decompress(z.read_bytes())==raw,'lossy graph')
        p.unlink()
        check(graph(folder)==after,'compressed graph')
    files=[p for d in (folder,lost) for p in d.iterdir() if p.is_file() and p.name!='sealed.json']
    files+=[BASE/(u+'.'+ext) for u in units for ext in ['lean','log','receipt.json']]
    data=dict(totals=totals,files={f.relative_to(BASE).as_posix():sha(f) for f in files},parent=parent)
    if (folder/'sealed.json').exists():check(read(folder/'sealed.json')==data,'seal mismatch')
    else:save(folder/'sealed.json',data)
    print(totals)
def main():
    _,key,step=sys.argv
    j=next(i for i,v in enumerate(stages) if v[0]==key)
    check(j>0,'use exchange for first stage')
    folder=path(j);parent=hashcheck(j-1)
    clash=set(added(j)) & {m for m,_,_ in rows(path(j-1)/'modules.tsv')}
    check(not clash,'replacement shadows an existing module',clash)
    if (folder/'sealed.json').exists():
        check(step=='verify','sealed stage')
        hashcheck(j)
    if step=='withdraw':
        cut(j)
        emit(BASE/('Check'+key+'.lean'),interface(j))
    elif step=='prepare':
        for m in added(j):producer(m)
        check('MATCH_INTERFACE ' in receipt('Check'+key),'need type verification')
        check(text(BASE/('Check'+key+'.lean'))==interface(j),'comparison changed')
        folder.mkdir(exist_ok=True)
        emit(BASE/('Replay'+key+'.lean'),replay(j))
    elif step=='verify':
        check(text(BASE/('Check'+key+'.lean'))==interface(j) and text(BASE/('Replay'+key+'.lean'))==replay(j),'template drift')
        validate(j,parent)
    else:raise ValueError(step)
if __name__=='__main__':main()
