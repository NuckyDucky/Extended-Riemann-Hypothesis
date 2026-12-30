"""Use new producer objects in the old proof graph. Never import the retired object.

The original consumer objects remain byte identical. We expand the module graph
ourselves, as in ReplayRate, to check those exact terms against the new suppliers.
"""
from seal import verify,receipt
from ledger import *
OLD='OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice'
NEW='OrbCentered'
EX=BASE/'refitted'
def generate():
    verify()
    check((BASE/'removed/CenteredPrice/counts.json').exists(),'Run withdrawal first')
    for m in ('OrbCharge',NEW):
        receipt(m)
        r=read(BASE/(m+'.receipt.json'))
        check(m+'.olean' in r['outputs'],m,'no private object')
        for p,h in r['outputs'].items():check(sha(BASE/'private'/p)==h.lower(),m,p)
    check(not (EX/'sealed.json').exists(),'Use another work directory for a new experiment')
    EX.mkdir(exist_ok=True)
    s=text(BASE/'ReplaySupported.lean').replace('"supported','"refitted')
    def sub(old,new):
        nonlocal s
        check(s.count(old)==1,old)
        s=s.replace(old,new)
    sub('  let mut imports : Array Import',f'''  let retired := `{OLD}
  let replacement := `{NEW}
  let patchDir := System.FilePath.mk "private"
  let mut swaps := 0
  let mut imports : Array Import''')
    sub('    let path ← findOLean m','''    if m == retired then throw <| IO.userError "retired module requested"
    let path ← findOLean m''')
    sub('    let expected := (if own then localDir else shared) / rel','''    let isNew := m == replacement || m == `OrbCharge
    let expected := (if own then localDir else if isNew then patchDir else shared) / rel''')
    sub('    for i in parts[0].1.imports do','''    for original in parts[0].1.imports do
      if original.module == retired then
        if isNew then throw <| IO.userError "replacement importing itself"
        swaps := swaps+1
      let i := if original.module == retired then {original with module := replacement} else original''')
    sub('  IO.println s!"LOCAL_SCOPE', '''  unless swaps > 0 && names.contains replacement && !names.contains retired do
    throw <| IO.userError "invalid substitution"
  IO.println s!"RETIRED {retired} replaced_by {replacement} import_edges {swaps}"
  IO.println s!"LOCAL_SCOPE''')
    sub('  let rebuilt ← env.toKernelEnv.replay fresh', '''  if (env.toKernelEnv.find? `OAI.NumberTheory.ExtendedRiemannHypothesis.Price.center_copy_le).isSome then
    throw <| IO.userError "unexpected upstream replacement"
  let rebuilt ← env.toKernelEnv.replay fresh''')
    sub('    IO.println s!"SUPPORTED {n}"','    IO.println s!"REFITTED {n}"')
    emit(BASE/'ReplayExchange.lean',s)
    print('Post-removal whole-environment replay is ready.')
def readgraph(root):
    graph=rows(root/'graph.tsv')
    names=[a[1] for a in graph]
    return {n:(m,th,skip,frozenset(names[int(q)] for q in kids.split(',') if q),
                 frozenset(names[int(q)] for q in types.split(',') if q))
            for m,n,th,skip,kids,types in graph}
def validate():
    old=verify()
    lg=receipt('ReplayExchange')
    check('RETIRED '+OLD+' replaced_by '+NEW+' import_edges ' in lg,'wrong replay')
    before=readgraph(SUP)
    after=readgraph(EX)
    mods={m for m,l,c in rows(SUP/'modules.tsv')}
    later={m for m,l,c in rows(EX/'modules.tsv')}
    check(later==mods-{OLD}|{NEW,'OrbCharge'},'module inventory',later-mods,mods-later)
    check(all(m!=OLD and p!=OLD for m,p in rows(EX/'imports.tsv')),'old import')
    check(all(t==th=='true' for m,b,n,t,d,th in rows(EX/'repeats.tsv')),'non-theorem collision')
    absent={n for n,(m,*_) in before.items() if n not in after}
    check(all(before[n][0]==OLD and n.startswith('_private.') for n in absent),'absent nonprivate names',absent)
    api={n for n,(m,*_) in before.items() if m==OLD and not n.startswith('_private.')}
    check(all(after[n][0]==NEW for n in api),'unreplaced public name')
    stable={n for n,v in before.items() if v[0]!=OLD}
    drift={n for n in stable if before[n]!=after[n]}
    check(not drift,'surviving name, kind, owner, or edge changed',sorted(drift)[:12])
    check(len(before)==old['total'],'baseline size')
    checked=sum(a[2]=='false' for a in after.values())
    check(f'KERNEL_REPLAY {len(later)} modules, {checked} safe declarations' in lg,'kernel')
    roots=['ByOrbit.statement','ByFirst.statement','ByDigits.statement','Sharp.FromChannel.chebotarev','Cylinders.orbit_paid']
    tableout=[['root','prior_reached','current_reached','directly_replaced_interfaces','all_replacement_terms','old_module_terms','retired_private_names']]
    for root in roots:
        r='OrbArithmetic.'+root
        check('REFITTED '+r in lg,r)
        def walk(g):
            todo=[r];seen={r}
            for n in todo:
                for i in g[n][3]:
                    if i not in seen:seen.add(i);todo.append(i)
            return seen
        oldset=walk(before);newset=walk(after)
        hits={k for n in oldset if before[n][0]!=OLD for k in before[n][3] if k in api}
        oldhits={n for n in newset if after[n][0]==OLD}
        check(not oldhits and not newset&absent,r,'old proof leakage')
        check(hits<=newset,r,'interface lost')
        tableout.append([r,len(oldset),len(newset),len(hits),len([n for n in newset if after[n][0]==NEW]),len(oldhits),len(newset&absent)])
    table(EX/'endpoints.tsv',tableout)
    totals=dict(retired=OLD,producer=NEW,public=len(api),retired_private=len(absent),retained_names=len(stable),
                retained_checked=sum(before[n][2]=='false' for n in stable),unchanged_inputs=old['local'],kernel_safe=checked,
                original_imports_removed=sum(p==OLD for m,p in rows(SUP/'imports.tsv')),modules=len(later))
    print(totals)
    check(receipt('CheckInterface').count('MATCH_INTERFACE ')==len(api),'signature audit')
    for m in [NEW,'OrbCharge']:
        receipt(m)
        for p,h in read(BASE/(m+'.receipt.json'))['outputs'].items():
            check(sha(BASE/'private'/p)==h.lower(),'changed provider',p)
    files=[p for p in EX.iterdir() if p.is_file() and p.name!='sealed.json']
    files += [BASE/(m+'.'+ext) for m in [NEW,'OrbCharge','CheckInterface','ReplayExchange'] for ext in ['lean','log','receipt.json']]
    data=dict(totals=totals,files={p.relative_to(BASE).as_posix():sha(p) for p in files},baseline=sha(SUP/'sealed.json'))
    if (EX/'sealed.json').exists():check(read(EX/'sealed.json')==data,'seal mismatch')
    else:save(EX/'sealed.json',data)
if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='--verify':validate()
    else:generate()
