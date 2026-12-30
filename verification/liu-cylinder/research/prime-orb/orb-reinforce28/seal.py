"""Check, seal and later re-check the supported side before any removal."""
from ledger import *
def receipt(unit):
    r=read(BASE/(unit+'.receipt.json'))
    log=BASE/(unit+'.log')
    check(r['source'].lower()==sha(BASE/(unit+'.lean')) and r['log'].lower()==sha(log)
          and r['exit']==0 and r['lean']=='4.37.0','Bad receipt',unit)
    output=text(log)
    check(not re.search('error:|uncaught exception|sorryAx|warning:',output),unit,'bad log')
    return output

def verify(recheck=True):
    record=read(SUP/'sealed.json')
    for rel,h in record['baseline'].items():
        check(sha(BASE/rel)==h,'sealed baseline changed',rel)
    if recheck:
        data,roots,logs=source_pin()
        check(read(SUP/'files.json')==data and roots==text(SUP/'roots.txt').splitlines(),'originals changed')
    return record

def seal():
    if (SUP/'sealed.json').exists():return verify()
    output=receipt('ReplaySupported')
    pin=read(SUP/'pinned.json')
    modules=rows(SUP/'modules.tsv')
    own={m for m,l,n in modules if l=='true'}
    data,roots,logs=source_pin()
    check(own==set(data) and read(SUP/'files.json')==data,'source, log, object drift')
    check(len(modules)==len(own)+pin['shared'],'module totals')
    check(roots==text(SUP/'roots.txt').splitlines(),'root set')
    check([list(x) for x in logs]==rows(SUP/'axioms.tsv'),'log reports')
    graph=rows(SUP/'graph.tsv')
    names={row[1] for row in graph}
    check(len(graph)==len(names),'duplicate graph declarations')
    check(all(n in names for m,n,ax in logs),'missing axiom target')
    repeats=rows(SUP/'repeats.tsv')
    check(all(t==th=='true' for a,b,n,t,eq,th in repeats),'duplicate type or kind')
    check(sum(int(n) for m,l,n in modules)==len(graph)+len(repeats),'module count')
    up=set(text(SUP/'external.txt').splitlines())
    check(not names&up and 'sorryAx' not in up,'bad upstream')
    for m,n,t,sk,kids,ty in graph:
        deps=set(kids.split(','))-{''}
        check(set(ty.split(','))-{''}<=deps and all(0<=int(k)<len(graph) for k in deps),'edges',n)
    unsafe=sum(row[3]=='true' for row in graph)
    safe=len(graph)-unsafe
    resident=text(SUP/'resident.txt').splitlines()
    check(len(resident)==len(set(resident)) and set(resident)<=names,'bad resident')
    check(f'KERNEL_REPLAY {len(modules)} modules, {safe} safe declarations, {len(resident)} already in upstream' in output,'replay status')
    check(f'UPSTREAM_CONSTANTS {len(up)} referenced directly, all present' in output,'unresolved constants')
    for n in ['ByOrbit.statement','ByFirst.statement','ByDigits.statement','Sharp.FromChannel.chebotarev','Cylinders.orbit_paid']:
        check('SUPPORTED OrbArithmetic.'+n in output,n,'missing')
    files=[p for p in SUP.iterdir() if p.is_file()]+[BASE/('ReplaySupported.'+s) for s in ['lean','log','receipt.json']]
    record=dict(local=len(own),shared=pin['shared'],axiom_reports=len(logs),total=len(names),kernel_safe=safe,
        already_upstream=len(resident),repeats=len(repeats),repeat_data_differ=sum(q[4]=='false' for q in repeats),
        skipped=unsafe,baseline={p.relative_to(BASE).as_posix():sha(p) for p in files})
    save(SUP/'sealed.json',record)
    return record
if __name__=='__main__':
    print({k:v for k,v in seal().items() if k!='baseline'})
