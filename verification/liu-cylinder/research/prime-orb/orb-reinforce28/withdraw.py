"""Compute exact dependency cuts on the graph written by ReplaySupported.
The full source and all receipts stay in place. Module labels are provenance
filters. The local-only and quarantine cuts are stronger sensitivity tests.
"""
from seal import verify
from ledger import *
OUT=BASE/'removed'
EFFECTS=OUT/'indices'
targets=['ByOrbit.statement','ByFirst.statement','ByDigits.statement',
         'ByOrbit.no_excess','ByFirst.no_excess','ByDigits.no_excess',
         'ByOrbit.paired','ByFirst.supply','ByDigits.supply','PriceBridge.clash',
         'Cylinders.orbit_paid','Cylinders.orbit_cheap','Cylinders.formula',
         'Cylinders.identifies','Cylinders.statement','Width.statement',
         'Sharp.FromChannel.chebotarev','Sharp.chebotarev',
         'Points.analytic_joint','Directions.conjugacy','Channel.lower','Channel.price',
         'Selector.purchased','Selector.bound','Residual.threshold','Residual.prices',
         'ByDigits.slots_iff','ByDigits.value','Single.biggest','jet_read','price_pair','circuits',
         'Horizon.choose','Horizon.fixed','Horizon.volume_bound','Simultaneous.joint',
         'Channel.ceiling','Receiver.joint','Residual.randomize','Residual.immediate']
tests=['tensor','lemmas','machinery','local','quarantine']
def numbers(s):return tuple(int(n) for n in s.split(',') if n)
def name(x):return 'OrbArithmetic.'+x
class Graph:
    def __init__(self):
        self.local={m for m,l,c in rows(SUP/'modules.tsv') if l=='true'}
        self.classic={r[0] for r in rows(SRC/'classical/sources.tsv') if 'openai-math' in r[1].lower()}
        check(len(self.classic)==44,'unrecognized Classic inventory')
        self.noticed={m for m,p in modules().items() if re.search(r'(?i)adapted (?:from|to).*(?:openai|oai)|openai.*adapt|derived from.*openai',text(p))}
        self.n=[];self.m=[];self.th=set();self.sk=set();self.t=[];self.d=[]
        self.rev=defaultdict(list)
        for i,(m,n,th,skip,used,ty) in enumerate(rows(SUP/'graph.tsv')):
            self.n.append(n);self.m.append(m);self.d.append(numbers(used));self.t.append(numbers(ty))
            if th=='true':self.th.add(i)
            if skip=='true':self.sk.add(i)
            for j in self.d[-1]:self.rev[j].append(i)
        self.ids={s:i for i,s in enumerate(self.n)}
        self.all=set(range(len(self.n)))
        self.project={i for i,m in enumerate(self.m) if m in self.local}
        self.adapt={i for i,m in enumerate(self.m) if m in self.noticed or self.n[i].startswith('OAI.') or '.OAI.NumberTheory.' in self.n[i]}
        self.oai={i for i,m in enumerate(self.m) if m.startswith('OAI.')}
        self.supply=self.oai|{i for i,m in enumerate(self.m) if m in self.classic}
        self.locals=self.project-self.supply
        self.up={self.ids[n] for n in text(SUP/'resident.txt').splitlines()}
        self.checked={self.ids[n] for m,n,a in rows(SUP/'axioms.tsv')}
        self.extra={self.ids[n] for n in ['FieldTarget.Recovery.conclusion','FieldTarget.Recovery.line',
                   'FieldTarget.WordTrial.no_excess_of_partial','FieldTarget.OrbitReciprocity.analytic',
                   'ExtendedRiemannHypothesis.Statement'] if n in self.ids}
        self.targets=[self.ids[name(s)] for s in targets if name(s) in self.ids]+sorted(self.extra)
    def direct(self,mode):
        # Upstream duplicate declarations are already present without any project import.
        if mode=='tensor':
            remove={i for i,m in enumerate(self.m) if m.startswith('OAI.NumberTheory.Transcendence.Tensor.')}
        elif mode=='lemmas':remove=self.supply&self.th
        elif mode=='machinery':remove=self.supply
        elif mode=='local':remove=self.all-self.locals
        elif mode=='quarantine':remove=(self.all-self.locals)|self.adapt
        else:raise ValueError(mode)
        return remove-self.up
    def blocked(self,remove):
        # Least fixed point. A dependent stays in the ledger even if the chain is long.
        seen=set(remove)
        q=deque(sorted(seen))
        while q:
            i=q.popleft()
            for j in self.rev[i]:
                if j not in seen and j not in self.up:
                    seen.add(j);q.append(j)
        return seen
    def walk(self,root,stop=frozenset()):
        par={root:None};q=deque([root])
        while q:
            i=q.popleft()
            if i in stop:continue
            for j in self.d[i]:
                if j not in par:par[j]=i;q.append(j)
        return par
    def edge(self,i,j):
        return 'signature' if j in self.t[i] else 'term'
    def path(self,par,i):
        a=[]
        while i is not None:a.append(self.n[i]);i=par[i]
        return ' -> '.join(reversed(a))
    def kinds(self,i):
        if i in self.up:return 'upstream'
        if i in self.sk:return 'unsafe/partial'
        return 'theorem' if i in self.th else 'other'
    def unit(self,i):
        return self.m[i]+'::'+self.n[i]
    def classify(self,i,cut,blocked):
        if i in self.up:return 'resident'
        if i in cut:return 'withdrawn'
        if i in self.sk:return 'not replayable'
        if i not in blocked:return 'retained'
        if not blocked.isdisjoint(self.t[i]):return 'signature blocked'
        return 'term blocked'
    def affected(self,blocked):return self.locals & blocked
    def trace(self,root,stop):
        par=self.walk(root,stop|self.up)
        bedges=[(i,j) for i in par if i not in stop and i not in self.up for j in self.d[i] if j in stop]
        return par,bedges
    def specify(self,mode):
        cut=self.direct(mode)
        blocked=self.blocked(cut)
        safe=self.all-blocked-self.sk-self.up
        check(not any(j in blocked or j in self.sk for i in safe for j in self.d[i]),mode,'bad closure')
        # Keep ids for the actual replay. The indices follow the immutable supported ledger.
        table(EFFECTS/(mode+'.tsv'),[(i,self.m[i],self.n[i]) for i in sorted(safe)] if mode in ['local','quarantine'] else [(i,) for i in sorted(safe)])
        return cut,blocked,safe
    def module_test(self,target):
        group={i for i,m in enumerate(self.m) if m==target}
        check(group,'unknown module',target)
        gone=group-self.up
        blocked=self.blocked(gone)
        internal=self.all-blocked-self.sk-self.up
        direct=[]
        for i in sorted(blocked-gone):
            for j in self.d[i]:
                if j in gone:direct.append((self.n[i],self.m[i],self.edge(i,j),self.n[j]))
        return gone,blocked,internal,direct
    def single(self,target):
        gone,blocked,internal,direct=self.module_test(target)
        key=target.split('.')[-1]
        folder=OUT/key
        table(folder/'withdrawn.tsv',[['id','name','kind','external_consumers']]+[
            [i,self.n[i],self.kinds(i),len(set(self.rev[i])-gone)] for i in sorted(gone)])
        table(folder/'direct.tsv',[['consumer','consumer_module','role','supplier']]+direct)
        table(folder/'blocked.tsv',[['module','name','kind','state']]+[
            [self.m[i],self.n[i],self.kinds(i),self.classify(i,gone,blocked)] for i in sorted(blocked-gone)
            if i in self.locals])
        table(folder/'targets.tsv',[['target','affected','withdrawn_reached','first_missing']]+[
            [self.n[i],int(i in blocked),len(set(self.walk(i))&gone),
            ','.join(sorted({self.n[b] for a,b in self.trace(i,gone)[1]}))] for i in self.targets])
        data=dict(module=target,removed=len(gone),retained=len(internal),blocked_pending=len(blocked-gone),
            blocked_local=len(self.locals&blocked),affected_local_modules=len({self.m[i] for i in self.locals&blocked}),
            direct_edges=len(direct),direct_consumers=len({line[0] for line in direct}),
            direct_suppliers=len({line[3] for line in direct}),distinct_user_modules=len({line[1] for line in direct}))
        save(folder/'counts.json',data)
        print('Single module',data)
    def analyze(self):
        missing=[x for x in targets if name(x) not in self.ids]
        check(not missing,'target spelling',missing)
        keep=self.locals-self.sk-self.up
        print('Kernel eligible',len(keep),'local entries outside 44 directly ported Classic modules')
        entire={i:set(self.walk(i)) for i in self.targets}
        changed={self.ids[n] for a,b,n,eq,same,t in rows(SUP/'repeats.tsv') if same!='true'}
        summaries={};kinds={};hot={}
        checks=[['mode','root','all_project','in_OAI_modules','ported_classic','safe_retained','blocked_kept','removed_in_closure','first_missing','first_theorems','first_parents','first_edges','state','different_repeated_info']]
        bridges=[['root_id','consumer_id','role','supplier_id']]
        seams=[['root_id','consumer_id','role','supplier_id']]
        paths={}
        def record(dst,par,root,i,j,mode):
            dst.append([root,i,self.edge(i,j),j])
            while i is not None and (mode,root,i) not in paths:
                paths[mode,root,i]=par[i]
                i=par[i]
        for mode in tests:
            cut,blocked,safe=self.specify(mode)
            state={i:self.classify(i,cut,blocked) for i in self.locals|set(self.targets)}
            kinds[mode]=state
            names=Counter(state[i] for i in keep)
            summaries[mode]=dict(removed=len(cut),blocked_kept=len(blocked-cut),retained_safe=len(safe),local_eligible=len(keep),local=dict(names))
            print(mode,summaries[mode])
            check(sum(names.values())==len(keep),mode)
            hits=defaultdict(set)
            uses=defaultdict(set)
            for root in self.targets:
                par,edges=self.trace(root,cut)
                reachable=entire[root]
                boundary=set(par)&cut
                for i,j in edges:
                    if mode=='machinery':
                        hits[j].add(root)
                        uses[j].add(i)
                        if root in self.targets[:6] or root in self.targets[10:11] or root==self.targets[16]:
                            record(bridges,par,root,i,j,mode)
                    if mode=='local' and root in self.targets[:6] and j in self.blocked_machinery:
                        record(seams,par,root,i,j,mode)
                checks.append([mode,self.n[root],len(reachable),len(reachable&self.oai),len(reachable&(self.supply-self.oai)),
                    len(reachable&safe),len((reachable&blocked)-cut),len(reachable&cut),
                    len(boundary),len(boundary&self.th),len({a for a,b in edges}),len(edges),state[root],
                    len(reachable&changed)])
            if mode=='machinery':
                self.blocked_machinery=blocked
                # Reverse edge index is a complete list including paths not currently used in a headline.
                first=[['consumer_id','supplier_id','used_in']]
                for i in sorted(blocked-cut):
                    for j in self.d[i]:
                        if j in cut:first.append([i,j,self.edge(i,j)])
                table(OUT/'direct.tsv',first)
                hot={i:(len(hits[i]),len(uses[i])) for i in hits}
            if mode in ['local','quarantine']:
                for i in safe:check(self.m[i] in self.local,mode,'shared leakage')
        save(OUT/'counts.json',summaries)
        table(OUT/'roots.tsv',checks)
        table(OUT/'paths.tsv',[['mode','root','node','parent']]+[
            [md,r,i,prev if prev is not None else ''] for (md,r,i),prev in paths.items()])
        table(OUT/'interfaces.tsv',bridges)
        table(OUT/'outside.tsv',seams)
        table(OUT/'priority.tsv',[['selected_roots','distinct_consumers','kind','module','supplier']]+[(*counts,self.kinds(i),self.m[i],self.n[i])
            for i,counts in sorted(hot.items(),key=lambda x:(-x[1][0],-x[1][1],self.n[x[0]]))])
        table(OUT/'locals.tsv',[['id','module','name','kind','report']+tests]+[
            [i,self.m[i],self.n[i],self.kinds(i),int(i in self.checked)]+[kinds[mode][i] for mode in tests]
             for i in sorted(self.locals,key=lambda i:(self.m[i],self.n[i]))])
        emit(OUT/'quarantine-notices.txt','\n'.join(sorted(self.noticed))+'\n')
        # Maintain a readable index even for helpers not in the selected roots.
        table(OUT/'modules.tsv',[['module','source','safe','after_machinery','type_blocked','body_blocked','local_only','quarantine']]+[
            [m,sha(SRC/(m+'.lean')),len(units),sum(kinds['machinery'][i]=='retained' for i in units),
             sum(kinds['machinery'][i]=='signature blocked' for i in units),
             sum(kinds['machinery'][i]=='term blocked' for i in units),
             sum(kinds['local'][i]=='retained' for i in units),sum(kinds['quarantine'][i]=='retained' for i in units)]
             for m in sorted(self.local-self.classic) for units in [[i for i in keep if self.m[i]==m]]])
    def copy(self):
        # Create a literal working copy, only commenting out import lines.
        # No dependent definition, statement, proof, or attributed source header is discarded.
        here=OUT/'source'
        new=[];shut=[]
        for m,p in sorted(modules().items()):
            if m in self.classic:continue
            raw=p.read_bytes()
            body=raw.splitlines(keepends=True)
            amended=[]
            for k,b in enumerate(body,1):
                line=b.decode('utf-8-sig').strip()
                match=re.fullmatch(r'(?:public )?(?:meta )?import (?:all )?([.\w]+)',line)
                if match:
                    dep=match[1]
                    if dep in self.classic or (dep not in self.local and dep.split('.')[0] not in {'Init','Lean','Std','Mathlib','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','Cli','LeanSearchClient'}):
                        shut.append([m,k,dep])
                        b=b'-- withdrawn | '+b
                amended.append(b)
            path=here/p.name
            path.parent.mkdir(parents=True,exist_ok=True)
            new_bytes=b''.join(amended)
            if not path.exists():path.write_bytes(new_bytes)
            check(path.read_bytes()==new_bytes,m,'working file changed')
            check(not os.path.samefile(path,p),m,'must never edit a hardlink')
            recovered=b''.join(line.removeprefix(b'-- withdrawn | ') for line in path.read_bytes().splitlines(keepends=True))
            check(recovered==raw,m,'modified proof')
            new.append([m,sha(p),sha(path),sum(b.startswith(b'-- withdrawn | ') for b in amended)])
        table(OUT/'working-copy.tsv',[['module','supported_sha','working_sha','lines_commented']]+new)
        table(OUT/'disconnected.tsv',[['module','line','import']]+shut)
        print('All',len(new),'non-port source files are byte reversible.',len(shut),'disabled import lines.')
if __name__=='__main__':
    verify()
    g=Graph()
    if len(sys.argv)>1:
        root=g.ids[sys.argv[1]]; mode=sys.argv[2] if len(sys.argv)>2 else 'machinery'
        cut=g.direct(mode); par,edges=g.trace(root,cut)
        for i,j in edges:print(g.path(par,i),g.edge(i,j),g.unit(j),sep='\t')
    else:
        g.analyze()
        g.copy()
        g.single('OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice')
