from ledger import *
from seal import receipt
from withdraw import Graph, name
before=read(BASE/'diagnostic/files.json')
after=read(SUP/'files.json')
check(set(before)==set(after),'module set changed')
check(all(before[m]['source']==after[m]['source'] for m in before),'source changed')
check({m for m in before if before[m]['outputs']!=after[m]['outputs']}=={'WingDouble'},'unexpected outputs')
check(sha(SUP/'graph.tsv')=='d64bffacf247a87a117711e7fee3daf1afc23f43504cf1b8805609c20c65d338','graph changed')
check('application type mismatch' in text(BASE/'diagnostic/ReplaySupported.log'),'missing original failure')
check('DELTA_CHECKED 3217' in receipt('ReplayDelta'),'missing delta')
g=Graph()
reached=g.blocked({g.ids[name('Half.add_mirror')]})
check({g.n[i] for i in reached}=={name('Half.'+n) for n in ['add_mirror','merge','double_width','lower','sharp']},'other dependents')
for i in g.targets[:6]:check(reached.isdisjoint(g.walk(i)),g.n[i])
print('Same graph, different term. Delta accepted all 3217 including all five affected names.')
if (BASE/'ReplaySupported.receipt.json').exists():
    check('KERNEL_REPLAY 2955 modules' in receipt('ReplaySupported'),'fresh check missing')
    print('Whole supported environment also passed.')
