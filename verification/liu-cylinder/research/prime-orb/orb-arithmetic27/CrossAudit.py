"""Compare project edges and source receipts across the three Lean snapshots.
No live build required. The embedded engine reports are for sharp437 only."""
import json
from pathlib import Path

D=Path(__file__).resolve().parent
def check(ok,*context):
    if not ok: raise ValueError("Comparison failed: "+" ".join(map(str,context)))
def rows(path):
    return [s.split('\t') for s in path.read_text(encoding="utf-8-sig").splitlines() if s.strip()]
def graph(folder):
    a=rows(D/folder/"graph.tsv")
    v={s[1]:(s[0],tuple(s[2:4]),tuple(sorted(a[int(j)][1] for j in s[4].split(',') if j))) for s in a}
    check(len(v)==len(a),"repeated name",folder)
    return v
def read(name):
    return json.loads((D/'engine'/name).read_text(encoding='utf-8-sig'))
def closure(g,r):
    out=set()
    todo=[r]
    while todo:
        v=todo.pop()
        if v in out:continue
        out.add(v)
        todo.extend(g[v][2])
    return out
def graph_check():
    r=graph('rate')
    for name in ('evidence','sharp'):
        old=graph(name)
        check(old.keys()<=r.keys(),name,"missing declarations",list(old.keys()-r.keys())[:3])
        change=[k for k in old if old[k][1:]!=r[k][1:]]
        check(not change,name,"project edges or status flags changed",change[:3])
        moved=sorted(k for k in old if old[k][0]!=r[k][0])
        previous={s[0] for s in rows(D/name/'modules.tsv') if s[1]=='true'}
        for m in previous:
            path='receipts/'+m+'.json'
            check((D/name/path).read_bytes()==(D/'rate'/path).read_bytes(),name,m)
        print(name,'in rate',len(old),'project names with identical in-project edges and flags,',
              len(previous),'identical local receipts,',len(moved),'changes of first module')
        for k in moved:
            print(' ',k,old[k][0],'->',r[k][0])
    g=old
    root='OrbArithmetic.Sharp.chebotarev'
    sub=closure(g,root)
    check(sub==closure(r,root),'Sharp scope')
    p=read('SharpAudit.engine.txt')
    f=read('SharpAll.engine.txt')
    allow={'propext','Classical.choice','Quot.sound'}
    for rec in (p,f):
        check(rec["label"]=="sharp437" and rec['name']==root and rec['status']=='loaded','archive')
        check(not rec['truncated'] and not rec['forbidden_paths'],'archived graph')
        check(set(rec['axioms'])==allow and rec['axiom_policy']=='pass','archived axioms')
    check(p['scope']=='project' and p['project_complete'] and p['required_status']=='found' and
          p['forbidden_status']=='absent_in_project' and p['skipped_in_replay']==0,'project status')
    check(len(sub)==p['project_declarations']==p['reached']+1,'archive count')
    check(len({g[n][0] for n in sub})==p['modules'],'archive modules')
    local={s[0] for s in rows(D/'sharp'/'modules.tsv') if s[1]=='true'}
    check(sum(g[n][0] in local for n in sub)==p['local_declarations'],'local count')
    check(set(p['required_paths'])=={'OrbArithmetic.Sharp.transfer','OrbArithmetic.Windows.signed_core'},'paths')
    for dest,path in p['required_paths'].items():
        check(path[0]==root and path[-1]==dest and all(b in g[a][2] for a,b in zip(path,path[1:])),'edge',dest)
    check(not sub.intersection({'OrbArithmetic.Sharp.split_interval','OrbArithmetic.Cylinders.statement','sorryAx'}),'forbidden in project')
    check(f['graph_complete'] and f['missing_count']==0 and f['missing']==[] and
          f['forbidden_status']=='absent_in_graph' and set(f['graph_axioms'])==allow and
          f['graph_axiom_policy']=='pass','full archived audit')
    print('Sharp path',len(sub),'project names including root,',p['modules'],'Sharp owners,',
          len({r[n][0] for n in sub}),'Rate owners')
    print('Full archived engine report',f['reached'],'other names,',f['missing_count'],'missing, flags',f['flags'])
    print('The portable comparison checks the recorded full report. It traverses project edges only.')
    print('PASS')
if __name__=='__main__':graph_check()
