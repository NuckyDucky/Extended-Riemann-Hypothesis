"""Validate local proof evidence. Optional --live also rechecks compiled objects.
ReplayWidth.lean writes the project graph with implicit zero-based integer row ids.
Each row records module, declaration, theorem flag, skip flag and outgoing ids.
With --trace X, print the sorted closure for X (short or qualified name)."""
from pathlib import Path
import argparse,hashlib,sys,json,re,collections
from functools import lru_cache
D=Path(__file__).resolve().parent
E=D/'width'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--live',action='store_true')
parser.add_argument('--trace')
parser.add_argument('--prepare',action='store_true',help='Preflight while the replay is running. Does not certify the replay.')
args=parser.parse_args()
def check(ok,*context):
    if not ok: raise ValueError('Verification failed: '+' '.join(map(str,context)))
def read(p): return p.read_text(encoding='utf-8-sig')
def rows(name): return [s.split('\t') for s in read(E/(name+'.tsv')).splitlines() if s.strip()]
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest().upper()
mods=rows('modules')
local={m for m,own,n in mods if own=='true'}
shared={m for m,own,n in mods if own=='false'}
graph=rows('graph')
index={n:k for k,(m,n,*_) in enumerate(graph)}
def qualify(root): return root if root in index else 'OrbArithmetic.'+root
@lru_cache(36)
def reachable(root):
    todo=[index[qualify(root)]]
    seen=set()
    while todo:
        k=todo.pop()
        if k in seen: continue
        seen.add(k)
        todo.extend(int(z) for z in graph[k][4].split(',') if z)
    return {graph[k][1]:graph[k][0] for k in seen}
if args.trace:
    for n,m in sorted(reachable(args.trace).items(),key=lambda p:(p[1],p[0])):
        print(m,n,sep='\t')
    sys.exit(0)
check(len(index)==len(graph),'duplicate graph id')
check({f.stem for f in D.glob('*.lean') if f.stem.startswith(('Orb','Arc','Ray','Classic','Rate','Layer','Multi','Conj','Width','Sector','Wing','Channel','Horizon','Single','Span','Tower','Envelope','Residual'))}==local,'local import inventory')
check(len(mods)==len(shared|local),'module inventory')
check(not local.intersection(shared),'shadowed module')
rep=rows('repeats')
check(all(eq=='true' and th=='true' for m,m2,n,eq,same,th in rep),'conflicting duplicate type or non-theorem')
check(sum(int(n) for m,l,n in mods)==len(graph)+len(rep),'total declaration count')
check(all(m in shared|local for m,n,*_ in graph),'module missing')
forbiddenModules={'RootedComparison','RootedERH','AxisBarrier',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Final',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Amplify'}
check(not shared.intersection(forbiddenModules),'forbidden modules',shared.intersection(forbiddenModules))
allowed={'propext','Classical.choice','Quot.sound'}
receipts=(D/'.obj') if args.live else (E/'receipts')
check(receipts.is_dir(),'no receipts. Use --live when verifying local builds.')
def receipt(m):return json.loads(read(receipts/(m+'.json')))
classic={m for m in local if m.startswith('Classic')}
classIndex=[row.split('\t') for row in read(D/'classical/sources.tsv').splitlines()]
check(len(classIndex)==len(classic)==45 and {r[0] for r in classIndex}==classic,'isolated analytic imports')
check(sum(1 for r in classIndex if r[3]!='-')==7,'historical patch inventory')
for m,p,digest,patch,patchsha,modified,source in classIndex:
    check(sha(D/(m+'.lean')).lower()==source,m,'isolated source hash')
    if args.live:
        root=Path.home()/'ERH-Local'
        check(sha(root/p).lower()==digest,m,'original')
        if patch!='-':check(sha(root/patch).lower()==patchsha,m,'adaptation')
def classicParts(m):
    files=receipt(m)['parts']
    keys=[m+'.olean']
    if m!='ClassicReciprocity':keys += [m+'.olean.server',m+'.olean.private',m+'.ir']
    check(set(keys)==set(files),m,'private object parts')
    check(files[keys[0]]==receipt(m)['output'],m,'private object')
    if args.live:
        for k in keys:check(sha(receipts/k)==files[k],m,k)
    return [files[k] for k in keys]
historicalWarnings={}
axioms=[]
for m in sorted(local):
    path=D/(m+'.lean')
    lines=read(path)
    log=D/(m+'.log')
    r=receipt(m)
    if m in classic:
        imports=re.findall(r'^(?:public )?import (?:all )?(Classic\w+)\s*$',lines,re.M)
        expect=[sha(path)]+[h for dep in imports for h in classicParts(dep)]
        classicParts(m)
    else:
        imports=[dep for dep in re.findall(r'^import (\w+)$',lines,re.M) if dep in local]
        expect=[sha(path)]+[receipt(dep)['output'] for dep in imports]
    check(','.join(expect)==r['inputs'],m,'source / direct inputs')
    check(sha(log)==r['log'],m,'log')
    if args.live: check(sha(receipts/(m+'.olean'))==r['output'],m,'object')
    # Ignore a single-line module heading, such as "Type and axiom inventory".
    # Headings cannot close a comment early or place any code after it.
    code=re.sub(r'^/-! ## [^/\n-]* -/\s*$', '',lines,flags=re.M)
    check(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',code),m,'disallowed source token')
    lg=read(log)
    check(not re.search(r'error:|error\(|sorryAx|failed to|uncaught exception|declaration uses .sorry.',lg),m,'diagnostics')
    if m in classic:
        if 'warning:' in lg: historicalWarnings[m]=lg.count('warning:')
    else:check('warning:' not in lg,m,'warning')
    num=len(axioms)
    for decl,ax in re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",lg):
        check(set(filter(None,ax.split(', ')))<=allowed,decl,ax)
        check(decl in index,m,decl,'absent from graph')
        axioms.append((m,decl,ax))
    if m not in classic or m=='ClassicReciprocity':
        check(len(axioms)>num,m,'missing axiom report')
print('Historical analytic imports',len(classic),'modules, warnings in',len(historicalWarnings),'logs,',sum(historicalWarnings.values()),'warnings')
print('Local source, log and receipt checks',len(local),'modules,',len(axioms),'axiom reports')
print('All axiom reports within',sorted(allowed))
print('Imported project modules',len(shared),'plus',len(local),'local')
print('Repeated theorem entries',len(rep),'all with matching types,',sum(same=='false' for _,_,_,_,same,_ in rep),'differ in declaration data')
pin=rows('upstream')
check({m for m,br,k,p,h in pin if k=='source'}==shared,'upstream snapshot')
check(all(len(h)==64 for *_,h in pin),'incomplete digest')
print('Upstream evidence',len(pin),'digests')
unsafe={n for m,n,th,skip,edges in graph if skip=='true'}
print('Graph',len(index),'unique declarations,',len(unsafe),'partial or unsafe compiler entries skipped by Lean.replay')
print('Local entries',sum(1 for m,*_ in graph if m in local),'unique,',sum(1 for m,n,*_ in graph if m in local and n not in unsafe),'safe')
outside=read(E/'external.txt').splitlines()
check(outside and len(set(outside))==len(outside) and set(outside).isdisjoint(index),'external names')
check('sorryAx' not in outside,'upstream placeholder')
check(all(0 <= int(k) < len(graph) for *_,arcs in graph for k in arcs.split(',') if k),'dependency edge')
if not args.prepare:
    start=read(D/'ReplayWidth.log')
    rr=receipt('ReplayWidth')
    check(rr['inputs']==sha(D/'ReplayWidth.lean') and rr['log']==sha(D/'ReplayWidth.log'),'replay receipt')
    if args.live:check(sha(receipts/'ReplayWidth.olean')==rr['output'],'replay object')
    check(f'KERNEL_REPLAY {len(mods)} modules, {len(index)-len(unsafe)} safe declarations' in start,'kernel result')
    check(not re.search('error:|sorryAx|uncaught exception',start),'kernel log')
    check(f'UPSTREAM_CONSTANTS {len(outside)} referenced directly, all present' in start,'resolution')
    print(start.strip())
else: print('PRELIMINARY, kernel result not checked')
roots=['jet_read','Receiver.query','from_excess','supply_blocked','core','actual','actual_joint',
    'actual_sketch_cap','actual_partial','actual_signed','signed_floor','no_excess','no_excess_for_field',
    'Thin.fixed_expensive','Level.variable_peak','Windows.signed_block','Windows.signed_core',
    'Windows.scattered_install','Windows.near','Windows.direct','Windows.direct_joint','Windows.rare',
    'Windows.uniform_exceptions','Windows.signed_no_excess','Downstream.field','Downstream.statement',
    'Cylinders.formula','Cylinders.access','Cylinders.identifies','Cylinders.at_least','Cylinders.paid',
    'Cylinders.one_cap','Cylinders.pair_cap','Cylinders.only277','Cylinders.both277139',
    'Cylinders.control','Cylinders.field','Cylinders.statement',
    'Points.center_gain','Points.center_cost','Points.point_install','Points.mass_install',
    'Points.full_install','Points.simultaneous','Points.prime_budget','Points.trim_volume',
    'Points.correction','Points.full','Varying.fixed_expensive','Varying.uniform',
    'Varying.bands','Varying.intervals']
deeper='Late.rounded transfer many_signs find_shift two_probes pointwise parity_lower tail_bound anchor delayed sharp_window irrational_logs uniform_tail all_intervals sharp_all global_intervals mertens SmoothWeight.partial_sum Calibrated.partial_bound count_integral prime_intervals edge closed_primes transport indicator full_event split_event relative chebotarev split_interval'.split()
roots+=['Varying.bands_wide']+['Sharp.'+n for n in deeper]
added='Points.Tiles.select Points.area_install Points.measured Points.ordinary_install Points.TestAt.tighter Points.TestAt.ordinary Points.length_install Points.power_receiver Points.power_joint Cylinders.power_paid Points.qualitative Points.analytic_area Points.analytic_receiver Points.analytic_joint Cylinders.analytic_paid Simultaneous.separate Simultaneous.thermal Simultaneous.joint Layers.supports Layers.Row.bill Layers.Row.gain Layers.Row.cost Layers.supply Layers.stacked_install Layers.capacity_iff Layers.receiver Layers.joint Layers.fixed_receiver Layers.fixed_joint Cylinders.stacked_paid Directions.select Directions.lower_all Directions.gain Directions.extend Directions.cost Directions.supply Directions.hot_orbit Directions.install Directions.receiver Directions.joint Directions.powered Directions.powered_joint Directions.conjugacy Directions.full Cylinders.orbit_paid'.split()
roots+=added
recent=[name.removeprefix('OrbArithmetic.') for m,name,ax in axioms if m=='WidthIndex']
check(recent and len(recent)==len(set(recent)), 'index names')
roots+=recent
lines=['root\tmodules\tdeclarations\tlocal declarations']
for root in roots:
    deps=reachable(root)
    check(not unsafe.intersection(deps),'unsafe reachable from',root)
    check(not any('auxPrime' in n for n in deps),'auxiliary selector',root)
    lines.append('\t'.join(map(str,[qualify(root),len(set(deps.values())),len(deps),sum(m in local for m in deps.values())])))
def need(root,*targets):
    for n in targets:check(qualify(n) in reachable(root),root,'missing',n)
def avoid(root,*targets):
    for n in targets:check(qualify(n) not in reachable(root),root,'unexpected use of',n)
for root in ['Windows.direct','Windows.uniform_exceptions','Cylinders.paid','Cylinders.only277','Cylinders.both277139','Cylinders.statement']:
    need(root,'jet_read','Windows.scattered_install','Windows.signed_block','Thin.fixed_expensive','Level.variable_peak','Receiver.query')
    avoid(root,'no_excess','no_excess_for_field','actual','core','actual_signed','signed_exclusion',
          'actual_sketch_cap','supply_blocked','Windows.signed_no_excess','Downstream.statement')
for root in ['Windows.scattered_install','Windows.signed_core','Windows.direct','Cylinders.paid','Cylinders.one_cap','Cylinders.pair_cap']:
    avoid(root,'FieldTarget.WordTrial.no_excess_of_partial','Windows.rare','Windows.uniform_exceptions',
          'Cylinders.only277','Cylinders.both277139','Cylinders.control','FieldTarget.Recovery.strip')
avoid('Windows.scattered_install','Windows.signed_core','Windows.signed_block','Thin.fixed_expensive','price_pair')
need('Cylinders.paid','Cylinders.formula','Cylinders.access','Cylinders.identifies','Windows.direct_joint')
need('Cylinders.only277','Cylinders.one_cap','Cylinders.first_fiber','Cylinders.two_thirds')
need('Cylinders.both277139','Cylinders.pair_cap','Cylinders.identifies','OrbDelay.Cyclic.auto139')
need('Cylinders.statement','Cylinders.control','Cylinders.both277139','FieldTarget.Recovery.conclusion','FieldTarget.Recovery.line')
need('Windows.uniform_exceptions','Windows.rare')
for root in ['Points.full_install','Points.full','Varying.uniform','Varying.intervals']:
    need(root,'Points.center_gain','Points.point_install','Points.packing_volume','Points.prime_budget',
        'Points.trim_volume','Points.correction','Points.mass_install','Windows.signed_core','Level.variable_peak')
    avoid(root,'FieldTarget.WordTrial.no_excess_of_partial','Windows.rare','Windows.uniform_exceptions',
          'Cylinders.only277','Cylinders.both277139','Cylinders.control','FieldTarget.Recovery.strip',
          'Downstream.statement','Windows.signed_no_excess','Cylinders.statement','Windows.direct')
need('Varying.intervals','Varying.uniform','Varying.bands','Varying.fixed_expensive',
     'Varying.primeInterval_eq','Receiver.joint','jet_read')
avoid('Points.full_install','Varying.uniform','Points.full','Points.TestAt.bound')
for root in roots[roots.index('Varying.bands_wide'):roots.index(added[0])]:
    avoid(root,'Cylinders.paid','Cylinders.control','Cylinders.both277139','Cylinders.only277',
          'Cylinders.statement','Downstream.statement','FieldTarget.Recovery.line',
          'FieldTarget.Recovery.conclusion','FieldTarget.Recovery.strip','FieldTarget.WordTrial.no_excess_of_partial',
          'no_excess','no_excess_for_field','Windows.direct','Windows.signed_no_excess')
    if root.startswith('Sharp.') and root!='Sharp.many_signs':
        avoid(root,'Sharp.many_signs')
    check(not any(m.startswith('RecoveryTower') or 'AxisBarrier' in m for m in reachable(root).values()),
          'downstream modules',root)
for n in ['anchor','parity_lower','pointwise','indicator','relative','uniform_tail','Calibrated.partial_bound']:
    avoid('Sharp.'+n,'Sharp.transfer','Sharp.sharp_window','Cylinders.statement','Varying.uniform','jet_read')
for n in ['transfer','delayed','sharp_window','sharp_all','all_intervals','global_intervals','mertens',
          'prime_intervals','closed_primes','chebotarev','split_interval']:
    root='Sharp.'+n
    need(root,'Varying.bands_wide','Varying.uniform','Varying.fixed_expensive','Points.mass_install',
         'Windows.signed_core','Windows.signed_block','Level.variable_peak','Receiver.joint','jet_read')
    if n=='transfer':continue
    need(root,'Sharp.transfer','Sharp.Late.rounded','Sharp.pointwise','Sharp.find_shift',
         'Sharp.two_probes','Sharp.parity_lower','Sharp.anchor','Sharp.tail_bound')
    if n in ('delayed','sharp_window'):continue
    need(root,'Sharp.sharp_window','Sharp.irrational_logs','Sharp.uniform_tail')
need('Sharp.chebotarev','Sharp.prime_intervals','Sharp.at_edge','Sharp.edge','Sharp.indicator','Sharp.relative',
     'Sharp.Calibrated.partial_bound','Sharp.SmoothWeight.partial_sum','Sharp.count_integral','Sharp.transport')
need('Sharp.split_interval','OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.mass_one')
avoid('Sharp.chebotarev','Sharp.mertens','Sharp.closed_primes','Sharp.split_interval')
avoid('Cylinders.paid','Sharp.chebotarev','Sharp.transfer','Varying.uniform','Points.mass_install')
for root in added:
    avoid(root,'FieldTarget.WordTrial.no_excess_of_partial','Windows.direct','Windows.rare',
          'Cylinders.paid','Cylinders.only277','Cylinders.both277139','Cylinders.control',
          'Cylinders.statement','Downstream.statement','Windows.signed_no_excess',
          'FieldTarget.Recovery.conclusion','FieldTarget.Recovery.strip',
          'Sharp.chebotarev','Sharp.transfer','Points.mass_install','Varying.uniform',
          'no_excess','no_excess_for_field','actual_signed','actual_sketch_cap')
for root in ['Cylinders.power_paid','Cylinders.analytic_paid','Cylinders.stacked_paid','Cylinders.orbit_paid']:
    need(root,'jet_read','Receiver.joint','Level.variable_peak','Cylinders.access',
          'Cylinders.identifies','Cylinders.formula','OrbDelay.Cyclic.auto139')
for root in ['Cylinders.power_paid','Cylinders.analytic_paid']:
    need(root,'Points.center_cost','Points.Tiles.select','Points.area_install','Windows.add_strong')
    avoid(root,'Simultaneous.joint')
need('Cylinders.power_paid','Windows.signed_core','Thin.fixed_expensive','Windows.signed_block')
avoid('Cylinders.power_paid','Points.qualitative','FieldTarget.OrbitReciprocity.analytic')
for root in ['Cylinders.analytic_paid','Cylinders.stacked_paid','Cylinders.orbit_paid',
             'Layers.fixed_joint','Directions.full','Directions.conjugacy']:
    need(root,'FieldTarget.OrbitReciprocity.analytic','Points.qualitative','Receiver.joint','jet_read')
    avoid(root,'Windows.signed_core','Thin.fixed_expensive','Windows.signed_block','price_pair','Varying.fixed_expensive')
for root in ['Cylinders.stacked_paid','Cylinders.orbit_paid','Layers.fixed_joint','Directions.full']:
    need(root,'Simultaneous.joint','Simultaneous.separate','Simultaneous.thermal','Layers.Row.gain',
        'Layers.Row.bill','Layers.supports','Layers.translated')
    avoid(root,'Points.area_install','Points.center_cost')
need('Cylinders.stacked_paid','Layers.stacked_install','Layers.supply','Layers.Row.cost')
need('Cylinders.orbit_paid','Directions.powered','Directions.hot_orbit','Directions.select',
    'Directions.cost','Directions.extend','Directions.supply','Directions.install','Directions.gain',
    'FieldTarget.PrimePairs.FrobeniusConjugacy.primeWeight_conj')
avoid('Cylinders.orbit_paid','Cylinders.stacked_paid','Layers.stacked_install','Windows.add_strong')
avoid('Layers.stacked_install','Points.analytic_core','Points.qualitative','Windows.signed_core','Thin.fixed_expensive')
avoid('Sharp.chebotarev','FieldTarget.OrbitReciprocity.analytic','Directions.install','Layers.stacked_install','Points.power_receiver')
for name in recent:
    avoid(name, 'Windows.signed_core', 'Sharp.chebotarev', 'Cylinders.statement',
          'FieldTarget.WordTrial.no_excess_of_partial', 'Cylinders.control',
          'Sharp.transfer', 'Sharp.prime_intervals', 'Sharp.delayed', 'Sharp.split_interval')
    if name != 'Width.statement': avoid(name,'FieldTarget.Recovery.conclusion')
    if name not in {'Width.statement','Width.field'}: avoid(name,'FieldTarget.Recovery.strip')
need('Width.statement','Width.control','Width.no_sustained_excess',
    'FieldTarget.Recovery.conclusion','FieldTarget.Recovery.line')
need('Width.field','Width.control','FieldTarget.Recovery.strip')
need('Width.supply','Width.patch','Width.purchase','Width.subdivide','Width.extend')
avoid('Width.supply','Thin.uniform_word')
full_ordinary='OrbArithmetic.Windows.signed_core OrbArithmetic.Sharp.chebotarev OrbArithmetic.Cylinders.statement FieldTarget.WordTrial.no_excess_of_partial OrbArithmetic.Cylinders.control OrbArithmetic.Width.control OrbArithmetic.Width.statement OrbArithmetic.Width.no_sustained_excess OrbArithmetic.Points.TestAt.bound OrbArithmetic.Varying.uniform OrbArithmetic.Sharp.transfer OrbArithmetic.Sharp.prime_intervals OrbArithmetic.Sharp.delayed OrbArithmetic.Sharp.split_interval FieldTarget.Recovery.conclusion OrbArithmetic.Varying.bands_wide OrbArithmetic.Sharp.FromWindows.chebotarev OrbArithmetic.Sharp.global_intervals OrbArithmetic.Radix.offer OrbArithmetic.Spectrum.range OrbArithmetic.Sectors.double_width OrbArithmetic.Sectors.double_range OrbArithmetic.Radix.all_lanes OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.pulseSaturation OrbArithmetic.Varying.fixed_expensive OrbArithmetic.Width.Intervals.uniform OrbArithmetic.Width.Intervals.excess_sum OrbArithmetic.Width.Intervals.all_windows OrbArithmetic.Width.Intervals.ordinary_bound OrbArithmetic.Width.Intervals.tested_bands OrbArithmetic.Channel.lower OrbArithmetic.Half.supply OrbArithmetic.Cylinders.first_eq OrbArithmetic.Cylinders.totals OrbArithmetic.Cylinders.formula OrbArithmetic.Cylinders.part OrbArithmetic.Cylinders.parts_identify OrbArithmetic.Cylinders.first OrbArithmetic.Channel.first_price OrbArithmetic.Channel.count_first OrbArithmetic.Spectrum.same_report OrbDelay.Cyclic.arithmetic OrbDelay.Cyclic.auto139 OrbDelay.Cyclic.signed_counts OrbDelay.Cyclic.family139 OrbCounts.normalized OrbCounts.count139 DelayedWords.simultaneous CompleteLevels.visit139 FrobeniusTower.period139 OrbArithmetic.Single.turned_eq OrbArithmetic.Single.both OrbArithmetic.Single.decode OrbArithmetic.Single.identify OrbArithmetic.Sharp.FromWindows.tests OrbArithmetic.Points.TestAt.ordinary OrbArithmetic.Signed.two_injective OrbArithmetic.Signed.ambiguity OrbArithmetic.Single.subtotal_eq OrbArithmetic.Points.ordinary_install OrbArithmetic.Points.measured OrbArithmetic.Cylinders.only277 OrbArithmetic.Cylinders.p139'.split()
for name in ['Sharp.FromChannel.chebotarev','Sharp.FromChannel.split_interval',
        'Sharp.FromChannel.bands','Horizon.all_windows','Horizon.uniform']:
    avoid(name,*full_ordinary)
need('Sharp.FromChannel.chebotarev',*'OrbArithmetic.Single.normalized OrbArithmetic.Single.plain_eq OrbArithmetic.Single.pulse CompleteLevels.visit277 OrbCounts.hit DelayedWords.full_delay OrbCounts.count277 OrbDelay.Cyclic.family277 OrbArithmetic.Single.first_price OrbArithmetic.Horizon.choose OrbArithmetic.Horizon.test OrbArithmetic.Horizon.lower OrbArithmetic.Horizon.labels OrbArithmetic.Horizon.supply OrbArithmetic.Channel.Universal.read OrbArithmetic.Channel.initial FieldTarget.OrbitReciprocity.analytic OrbArithmetic.Horizon.volume_bound OrbArithmetic.Horizon.fixed OrbArithmetic.Points.analytic_area OrbArithmetic.Sharp.FromWindows.classes_from OrbArithmetic.Signed.report OrbArithmetic.Sharp.FromWindows.primes_from'.split())
need('Horizon.all_windows',*'OrbArithmetic.Single.normalized OrbArithmetic.Single.plain_eq OrbArithmetic.Single.pulse CompleteLevels.visit277 OrbCounts.hit DelayedWords.full_delay OrbCounts.count277 OrbDelay.Cyclic.family277 OrbArithmetic.Single.first_price OrbArithmetic.Horizon.choose OrbArithmetic.Horizon.test OrbArithmetic.Horizon.lower OrbArithmetic.Horizon.labels OrbArithmetic.Horizon.supply OrbArithmetic.Channel.Universal.read OrbArithmetic.Channel.initial FieldTarget.OrbitReciprocity.analytic OrbArithmetic.Width.Intervals.reject OrbArithmetic.Horizon.uniform OrbArithmetic.Signed.report'.split())
for name in ['Single.identify','Single.turned_eq','Single.exact_size','Single.uniform',
             'Single.decode','Single.keep_iff','Single.count_keep','Single.combine']:
    avoid(name,'Cylinders.formula','OrbDelay.Cyclic.family139','OrbCounts.count139',
          'CompleteLevels.visit139','Cylinders.p139','OrbDelay.Cyclic.auto139')
need('Single.equal','Cylinders.formula','Single.turned_eq','Single.plain_eq')
need('Single.subtotal_iff','Single.depends','Single.tie_plain','Single.recover')
need('Single.count_keep','Single.keep_iff','Single.restore')
need('Single.combine','Single.recover')
for name in ['Span.sharp','Tower.sharp','Envelope.uniform','Envelope.lost','Envelope.pulse',
             'Envelope.Grouping.necessary']:
    avoid(name,*'OrbArithmetic.Windows.signed_core OrbArithmetic.Sharp.chebotarev OrbArithmetic.Cylinders.statement FieldTarget.WordTrial.no_excess_of_partial OrbArithmetic.Cylinders.control OrbArithmetic.Width.control OrbArithmetic.Width.statement OrbArithmetic.Width.no_sustained_excess OrbArithmetic.Points.TestAt.bound OrbArithmetic.Varying.uniform OrbArithmetic.Sharp.transfer OrbArithmetic.Sharp.prime_intervals OrbArithmetic.Sharp.delayed OrbArithmetic.Sharp.split_interval FieldTarget.Recovery.conclusion OrbArithmetic.Varying.bands_wide OrbArithmetic.Sharp.FromWindows.chebotarev OrbArithmetic.Sharp.FromWindows.primes_from OrbArithmetic.Sharp.global_intervals OrbArithmetic.Radix.offer OrbArithmetic.Spectrum.range OrbArithmetic.Sectors.double_width OrbArithmetic.Sectors.double_range OrbArithmetic.Radix.all_lanes OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.pulseSaturation'.split())
need('Tower.sharp',*'OrbArithmetic.Tower.run OrbArithmetic.Tower.collect_move OrbArithmetic.Tower.adjusted_low OrbArithmetic.Tower.Paid.square OrbArithmetic.Span.linear OrbArithmetic.Tower.narrow_frame OrbArithmetic.Tower.paid_iff'.split())
avoid('Tower.sharp','Span.sharp','Span.steps','Channel.simultaneous')
need('Tower.extra_lower','Tower.extra_eq')
need('Envelope.uniform',*'OrbArithmetic.Envelope.split OrbArithmetic.Envelope.last OrbArithmetic.Envelope.cofinal OrbArithmetic.Width.below_joint OrbArithmetic.Envelope.angular_cost'.split())
need('Envelope.lost',*'OrbArithmetic.Envelope.values OrbArithmetic.Envelope.last OrbArithmetic.Width.below_joint'.split())
need('Envelope.pulse',*'OrbArithmetic.Envelope.entry OrbArithmetic.Envelope.second OrbArithmetic.Envelope.realized'.split())
need('Envelope.Grouping.necessary',*'OrbArithmetic.Envelope.Grouping.full_sum OrbArithmetic.Envelope.Grouping.charge_sum OrbArithmetic.Envelope.FreeTag.cheap'.split())
need('Span.sharp',*'OrbArithmetic.Span.steps OrbArithmetic.Span.linear OrbArithmetic.Channel.Reach.flex'.split())
need('Residual.Extension.weighted','Residual.Extension.count','Residual.copies_bounds',
    'Residual.held','Residual.encode','Residual.no_extra','Residual.block_bound')
# Extra audited endpoints
if not args.prepare:
    (E/'closures.tsv').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    (E/'axioms.tsv').write_text(''.join('\t'.join(row)+'\n' for row in axioms),encoding='utf-8')
print('Dependency checks passed for',len(roots),'roots')
print('Verified live objects' if args.live else 'Verified archived receipts. No local object replay in this check.')
print('PREFLIGHT ONLY' if args.prepare else 'PASS')
