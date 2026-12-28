"""Append new client roots to a sealed cumulative replacement stage.

Compile the new arithmetic first. Generate and run the full Lean replay
through the same gate as the parent, then verify and seal with this tool.
A new client can bring no new axioms or untracked providers into the graph.
"""
from stage import *
INDEX={}
pulsem='''OrbSplit OrbReserve OrbConcrete BudgetSeeds BudgetWalk BudgetEnd BudgetLabels BudgetReceiver
OrbSlope OrbSharper EnvelopeSeeds EnvelopePayment EnvelopeReceiver OrbPulseCap OrbPacking PulseSeeds
PulsePayment PulseReceiver PulseScales PulseSample OrbCover OrbCutoff ScaleRange OrbFibre PulseDepth PulseChain'''.split()
pulser=['PrimeOrb.Packing.boxes_upper','PrimeOrb.Packing.differences_upper','PrimeOrb.Cutoff.strict','PrimeOrb.Fibre.necessary','PrimeOrb.Split.last_sign','PrimeOrb.Packing.boxes','PrimeOrb.Packing.differences',
        'PrimeOrb.Pulse.least','PrimeOrb.Pulse.room']+['OrbArithmetic.'+n for n in
        ('Feasible.finite_iff','Feasible.exact_range','Feasible.powers','Channel.prefix_space','Channel.prefix_minimum','Channel.step_bound','Channel.Universal.total','Channel.Universal.prefix_range','ByChain.receiver','ByChain.no_excess','ByChain.statement','Channel.paired_labels','ByBudget.statement','ByEnvelope.simultaneous_sharp','ByEnvelope.statement',
         'Channel.actual_loss','Horizon.same_iff','Horizon.at_digits','ByPulse.frozen','ByPulse.realized','ByPulse.simultaneous','ByPulse.no_excess','ByPulse.statement')]
INDEX['Pulse']=(4,pulsem,pulser)
finalm=pulsem+'''ScaleUniform MovingBand ScaleTogether OrbStripMin OrbStripLaw StripShape
StripDensity StripExtend FallingPrice OrbMesh OrbLogFee StripMoving
StripSweep StripPlan StripArea StripInstall StripCeiling StripBound
StripHorizon Goals OrbGrand GrandUse Family CylinderPlanimeter
AggregateReceiver OrbCommon OrbAggregate OrbPlanimeter OrbCorners OrbRows
OrbGram OrbMany OrbSextic OrbCells OrbLink LiuLayer
LiuOneWeight OrbSingle OrbEmbedded OrbNormal OrbWeighted OrbSwept
OrbPullback OrbIntrinsic OrbOwn OrbMixture OrbLipschitz OrbPeriod
OrbUniform OrbSupport OrbAllBases OrbGap OrbGapSlope OrbGapField'''.split()
finalr=pulser+'''OrbArithmetic.Feasible.adm OrbArithmetic.Feasible.transfer OrbArithmetic.Feasible.standard_band
OrbArithmetic.Feasible.all_parameters OrbArithmetic.Feasible.uniform OrbArithmetic.Feasible.away
OrbArithmetic.Moving.shrink OrbArithmetic.Moving.Strong.excess OrbArithmetic.Moving.large
OrbArithmetic.Moving.no_uniform_cutoff OrbArithmetic.Moving.coexist PrimeOrb.Strips.Optimization.tangent
PrimeOrb.Strips.Optimization.floor PrimeOrb.Strips.release PrimeOrb.Strips.strip_exact
PrimeOrb.Strips.fee_picked PrimeOrb.Strips.fee_le OrbArithmetic.Rungs.lower
OrbArithmetic.Rungs.lift OrbArithmetic.Rungs.lower_to_backs OrbArithmetic.Rungs.Held.extend
OrbArithmetic.Rungs.earn OrbArithmetic.Rungs.core_primes OrbArithmetic.Rungs.available
OrbArithmetic.Rungs.choose OrbArithmetic.Rungs.step OrbArithmetic.Rungs.extend
OrbArithmetic.Level.restrict_gain OrbArithmetic.Level.moving PrimeOrb.Mesh.approach
PrimeOrb.Mesh.finite PrimeOrb.Mesh.bound PrimeOrb.Strips.Sweep.reserve_pos
PrimeOrb.Strips.Sweep.step PrimeOrb.Strips.Sweep.width PrimeOrb.Strips.Sweep.charge
OrbArithmetic.Rungs.window_later OrbArithmetic.Rungs.layers OrbArithmetic.Rungs.one_batch
OrbArithmetic.Rungs.sweepStep OrbArithmetic.Rungs.sweep OrbArithmetic.Rungs.Plan.extend
OrbArithmetic.Rungs.supply OrbArithmetic.Rungs.assemble OrbArithmetic.Rungs.can_shrink
OrbArithmetic.Rungs.cap OrbArithmetic.Rungs.bill OrbArithmetic.Rungs.space
OrbArithmetic.Rungs.region OrbArithmetic.Rungs.Actual.excess OrbArithmetic.Rungs.moving_digits
OrbArithmetic.Rungs.test_region OrbArithmetic.Rungs.measured OrbArithmetic.Rungs.varying
OrbArithmetic.Rungs.swept GrandRH.onLine_prod_iff GrandRH.zeta_iff
GrandRH.DirichletRH.riemann GrandRH.dirichlet_iff_primitive GrandRH.continuation_iff
GrandRH.HolomorphicRH.delta GrandRH.delta_iff_classical GrandRH.deltaTower_iff
GrandRH.Standard.right_iff GrandRH.cuspidal_iff GrandRH.CuspidalRH.specialize
PrimeOrb.Grand.of_statement PrimeOrb.Grand.supported MovingFamily.pairing
MovingFamily.fixed_count MovingFamily.relations MovingFamily.products
MovingFamily.family MovingFamily.no_fixed MovingFamily.order_detected
MovingFamily.ordered_invariant MovingFamily.triangle MovingFamily.frame
MovingFamily.scores PrimeHorn.Planimeter.radial_edge PrimeHorn.Planimeter.normalized_jump
PrimeHorn.Planimeter.split_entry PrimeHorn.Planimeter.split_exit PrimeHorn.Planimeter.edge_linear
PrimeHorn.Planimeter.closedArea_linear PrimeHorn.Planimeter.phase_AB_area PrimeHorn.Planimeter.phase_BC_area
PrimeHorn.Planimeter.phase_CA_area PrimeHorn.Planimeter.cube_probe_area PrimeHorn.Planimeter.square_probe_area
PrimeHorn.Planimeter.reflected_area PrimeHorn.Planimeter.signed_cell_integral PrimeHorn.Planimeter.superposed_edge
PrimeHorn.Planimeter.superposed_closed_area AggregateReceiver.aggregate_excess AggregateReceiver.zero_free_of_aggregate
OrbArithmetic.Common.common_point OrbArithmetic.Common.length_grows OrbArithmetic.Common.logarithmic
OrbArithmetic.Common.at_base OrbArithmetic.Common.read_blend OrbArithmetic.Common.Dip.mix
OrbArithmetic.Common.Dip.average OrbArithmetic.Common.via_dip OrbArithmetic.Common.fixed
OrbArithmetic.Common.supported OrbArithmetic.Common.apply_receiver PrimeOrb.Orientation.orthogonal
PrimeOrb.Orientation.oriented PrimeOrb.Orientation.frobenius PrimeOrb.Orientation.defect
PrimeOrb.Orientation.unit_defect PrimeOrb.Orientation.reverse PrimeOrb.Orientation.witness
PrimeOrb.Orientation.closed PrimeOrb.Orientation.cube_closed PrimeOrb.Corners.missing
PrimeOrb.Corners.eight PrimeOrb.Corners.equality PrimeOrb.ClassRows.frame_action
PrimeOrb.ClassRows.trace PrimeOrb.ClassRows.frame_turn PrimeOrb.ClassRows.table
PrimeOrb.ClassRows.powers PrimeOrb.ClassRows.stochastic PrimeOrb.ClassRows.standard
PrimeOrb.ClassRows.determinant PrimeOrb.ClassRows.off_diagonal PrimeOrb.ClassRows.tame
PrimeOrb.ClassRows.changing_weights PrimeOrb.Window.sv_sign PrimeOrb.Window.first_sv
PrimeOrb.Window.three_terms OrbArithmetic.Common.selected_volume OrbArithmetic.Common.selected
OrbArithmetic.Common.selected_average OrbArithmetic.Common.swept_family OrbArithmetic.Common.swept_aggregate
PrimeOrb.Sextic.comm23 PrimeOrb.Sextic.count PrimeOrb.Sextic.mean23
PrimeOrb.Sextic.signed PrimeOrb.Sextic.average PrimeOrb.Sextic.combine
PrimeOrb.Sextic.displayed PrimeOrb.Sextic.matrix PrimeOrb.Cylinder.telescope
PrimeOrb.Cylinder.coefficient PrimeOrb.Cylinder.compression PrimeOrb.Cylinder.factor_ne
PrimeOrb.Cylinder.recover_mellin PrimeOrb.Sextic.pair PrimeOrb.Sextic.one_class
PrimeOrb.Sextic.one_cap PrimeOrb.Sextic.from_cylinder FieldTarget.LiuLayer.smooth_of_band
FieldTarget.LiuLayer.vanish FieldTarget.LiuLayer.rational FieldTarget.LiuLayer.lift
FieldTarget.LiuLayer.conclusion FieldTarget.LiuOneWeight.split_formula FieldTarget.LiuOneWeight.analytic
FieldTarget.LiuOneWeight.detect FieldTarget.LiuOneWeight.field FieldTarget.LiuOneWeight.conclusion
PrimeOrb.Single.dense PrimeOrb.Single.to_band PrimeOrb.Single.zero
PrimeOrb.Single.rounded PrimeOrb.Embedded.coefficient_pos PrimeOrb.Embedded.mass_one
PrimeOrb.Embedded.analytic PrimeOrb.Embedded.sign PrimeOrb.Embedded.detect
PrimeOrb.Embedded.field PrimeOrb.Embedded.one PrimeOrb.Embedded.two
PrimeOrb.Embedded.single_field PrimeOrb.Embedded.pair_field PrimeOrb.Embedded.conclusion
PrimeOrb.Embedded.quiet PrimeOrb.Embedded.served PrimeOrb.Embedded.every_subfield
PrimeOrb.Embedded.paid PrimeOrb.Embedded.rational_pair PrimeOrb.Embedded.statement
PrimeOrb.Embedded.grand OrbArithmetic.Common.swept_point OrbArithmetic.Common.swept_tests
OrbArithmetic.Common.swept_statement PrimeOrb.Pullback.lower PrimeOrb.Pullback.escape
PrimeOrb.Pullback.rescale PrimeOrb.Pullback.normalized PrimeOrb.Pullback.same_old
PrimeOrb.Pullback.old_at PrimeOrb.Pullback.old_all PrimeOrb.Pullback.through_original
PrimeOrb.Intrinsic.degree_one PrimeOrb.Intrinsic.cofinite PrimeOrb.Intrinsic.identity
PrimeOrb.Intrinsic.analytic PrimeOrb.Intrinsic.receive PrimeOrb.Intrinsic.same
PrimeOrb.Intrinsic.at_digit PrimeOrb.Intrinsic.all_weights PrimeOrb.Intrinsic.smooth
PrimeOrb.Intrinsic.all_fields PrimeOrb.Intrinsic.statement PrimeOrb.Mixture.regular
PrimeOrb.Mixture.convex PrimeOrb.Mixture.boundary PrimeOrb.Mixture.visible
PrimeOrb.Mixture.blind PrimeOrb.Mixture.irrational_detect PrimeOrb.Mixture.row_values
PrimeOrb.Mixture.compare PrimeOrb.LipschitzTest.abel PrimeOrb.LipschitzTest.error
PrimeOrb.LipschitzTest.make PrimeOrb.LipschitzTest.Test.shift PrimeOrb.LipschitzTest.Test.mass
PrimeOrb.LipschitzTest.room PrimeOrb.LipschitzTest.uniform PrimeOrb.LipschitzTest.inside
PrimeOrb.LipschitzTest.past PrimeOrb.LipschitzTest.finite PrimeOrb.LipschitzTest.single
PrimeOrb.LipschitzTest.convex PrimeOrb.LipschitzTest.allowance PrimeOrb.LipschitzTest.transported
PrimeOrb.LipschitzTest.direct PrimeOrb.LipschitzTest.all_bases PrimeOrb.LipschitzTest.two
PrimeOrb.LipschitzTest.field PrimeOrb.Separation.height PrimeOrb.Separation.high
PrimeOrb.Separation.low PrimeOrb.Separation.simultaneous PrimeOrb.Separation.linear
PrimeOrb.Separation.each PrimeOrb.Separation.every_power PrimeOrb.Separation.original
PrimeOrb.Separation.intrinsic PrimeOrb.Separation.average23 PrimeOrb.Separation.same_sextic'''.split()
INDEX['Final']=(7,finalm,finalr)
def dest(key):return BASE/('clients-'+key)
def compile_spec(key):
    j,units,adds=INDEX[key]
    folder=dest(key)
    header=replay(j).replace(path(j).name+'/',folder.name+'/')
    header=edited(header,'  let mut repeats := #[]','''  let clients : Array Name := #[%s]
  let mut extended := false
  let mut repeats := #[]'''%(', '.join(chr(96)+m for m in units)))
    header=edited(header,'let isNew := ','let isNew := clients.contains m || ')
    header=edited(header,'    desc := desc.push','''    if idx == names.size && !extended then
      for unit in clients do
        if names.contains unit then throw <| IO.userError s!"unexpected prior client {unit}"
        names := names.push unit
      extended := true
    desc := desc.push''')
    header=edited(header,'      fresh := fresh.insert n ci','''      if clients.contains m then
        if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"ineligible client {n}"
        if let some prev := fresh[n]? then
          unless prev == ci && prev.isTheorem do
            throw <| IO.userError s!"client collision {m} {n}"
          IO.println s!"IDENTICAL_HELPER {m} {n}"
          continue
      fresh := fresh.insert n ci''')
    header=edited(header,'  env.freeRegions)',target_lines(adds)+'''  for n in allTargets do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing new target {n}"
    unless c.isTheorem && clients.contains owner[n]! do
      throw <| IO.userError s!"bad client owner {n}"
    IO.println s!"CLIENT {n}"
  env.freeRegions)''')
    header=edited(header,'  IO.println s!"KERNEL_REPLAY','''      if (env.toKernelEnv.find? n).isNone && !(ci == out) then
        let d := out.getUsedConstantsAsSet
        let d0 := ci.getUsedConstantsAsSet
        for k in d do
          unless d0.contains k do throw <| IO.userError s!"unexpected dependency after replay {n}"
        for k in d0 do
          unless d.contains k do throw <| IO.userError s!"dependency lost after replay {n}"
  IO.println s!"KERNEL_REPLAY''')
    return header

def target_lines(adds):
    return '  let allTargets : Array Name := #[%s]\n'%(', '.join(chr(96)+t for t in adds))

def walk_spec(key):
    j,units,adds=INDEX[key]
    head=compile_spec(key).split('  let (_, state) ← importModulesCore imports')[0]
    head=head.replace('clients-'+key+'/', 'walk-'+key+'/')
    head=head.replace('#eval (show IO Unit',"""def spelling : Name → List Json
  | .anonymous => []
  | .str p s => (toJson s) :: spelling p
  | .num p n => (toJson n) :: spelling p

#eval (show IO Unit""")
    return head+target_lines(adds)+'''  let named := (← IO.FS.lines "clients-@/resident.txt").foldl (init := ({} : Std.HashSet String)) (fun a s => a.insert s)
  let mut seen : Std.HashSet Name := {}
  let mut seeds : Std.HashSet Name := {}
  let mut frontier := allTargets
  while let some n := frontier.back? do
    frontier := frontier.pop
    if seen.contains n || seeds.contains n then continue
    if named.contains n.toString then
      seeds := seeds.insert n
      continue
    let some ci := fresh[n]? | do
      seeds := seeds.insert n
      continue
    seen := seen.insert n
    if ci.isUnsafe || ci.isPartial || n == ˋsorryAx then
      throw <| IO.userError s!"unsafe project dependency {n}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {n}"
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep || seeds.contains dep do frontier := frontier.push dep
  for n in allTargets do
    unless seen.contains n do throw <| IO.userError s!"unvisited target {n}"
    IO.println s!"AUDIT {n}"
  let raw := toJson imports
  unless (fromJson? (α:=Array Import) raw).toOption == some imports do
    throw <| IO.userError "import serialization mismatch"
  IO.FS.writeFile "walk-@/upstream.json" raw.compress
  IO.FS.writeFile "walk-@/external.txt" (String.intercalate "\\n" (external.toArray.map (fun n => n.toString) |>.qsort (· < ·)).toList ++ "\\n")
  IO.FS.writeFile "walk-@/resident.txt" (← IO.FS.readFile "clients-@/resident.txt")
  IO.FS.writeFile "walk-@/project.txt" (String.intercalate "\\n" (seen.toArray.map (fun n => n.toString) |>.qsort (· < ·)).toList ++ "\\n")
  IO.FS.withFile "walk-@/seeds.jsonl" .write fun f => do
    for n in seeds do
      f.putStrLn (Json.arr #[toJson n.toString, Json.arr (spelling n).toArray]).compress
  IO.println s!"LOCAL_UNION {seen.size} SEEDS {seeds.size}")
'''.replace('ˋ',chr(96)).replace('@',key)
def library_spec(key):
    return '''import LeanChecker
open Lean

def decodeSeed (line : String) : Except String Name := do
  let row ← (← Json.parse line).getArr?
  let want ← row[0]!.getStr?
  let xs ← row[1]!.getArr?
  let mut n := Name.anonymous
  for x in xs.reverse do
    match x with
    | .str s => n := n.str s
    | _ => n := n.num (← x.getNat?)
  unless n.toString == want do throw "invalid name"
  return n

#eval (show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let blob ← IO.FS.readFile "walk-@/upstream.json"
  let imports : Array Import ← IO.ofExcept <| (Json.parse blob).bind fromJson?
  let (_,state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let K := env.toKernelEnv
  IO.println s!"UPSTREAM_SHARED {env.header.moduleNames.size} modules"
  let permissible := #[ˋpropext,ˋClassical.choice,ˋQuot.sound]
  let mut work := #[]
  for line in ← IO.FS.lines "walk-@/seeds.jsonl" do
    work := work.push (← IO.ofExcept <| decodeSeed line)
  let checkpoints ← IO.FS.Handle.mk "walk-@/external-progress.txt" .write
  checkpoints.putStrLn s!"SEEDS {work.size}"
  checkpoints.flush
  let mut completed : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while let some n := work.back? do
    work := work.pop
    if completed.contains n then continue
    completed := completed.insert n
    if completed.size % 5000 == 0 then
      checkpoints.putStrLn s!"CHECKED {completed.size} PENDING {work.size}"
      checkpoints.flush
    let some ci := K.find? n | throw <| IO.userError s!"missing external dependency {n}"
    if ci.isUnsafe || ci.isPartial || n == ˋsorryAx then
      throw <| IO.userError s!"unsafe or admitted dependency {n}"
    if let .axiomInfo _ := ci then
      unless permissible.contains n do throw <| IO.userError s!"extra axiom {n}"
      axioms := axioms.insert n
    for dep in ci.getUsedConstantsAsSet do
      unless completed.contains dep do work := work.push dep
  for ax in axioms do IO.println s!"ALLOWED_AXIOM {ax}"
  IO.FS.withFile "walk-@/outside.txt" .write fun f => do
    for n in completed do f.putStrLn n.toString
  IO.println s!"EXTERNAL_UNION {completed.size} MISSING 0 REJECTED 0"
  env.freeRegions)
'''.replace('ˋ',chr(96)).replace('@',key)
def inspect(key):
    j,units,adds=INDEX[key]
    extra=set(units);seen=[]
    for u in units:
        producer(u)
        for name,ax in re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", receipt(u)):
            seen.append((u,name,','.join(a.strip() for a in ax.split(',') if a.strip())))
            check(set(ax.replace(' ','').replace('\n','').split(','))<=
                  {'propext','Classical.choice','Quot.sound',''},name,ax)
    check(set(adds)<={n for m,n,a in seen},'missing printed axiom reports',set(adds)-{n for m,n,a in seen})
    return seen
def write_paths(G,targets,folder):
    trace=[('root','module','distance','endpoint','path')]
    partial=[('root','project_nodes','tensor_modules','oai_modules','direct_ports','original_orb','new_modules')]
    classic={r[0] for r in rows(SRC/'classical/sources.tsv')}
    counts={};files={p.stem for p in (BASE/'private').glob('*.olean')}
    for root in targets:
        route={root:[root]}
        todo=[root]
        for n in todo:
            for k in sorted(k for k in G[n][3] if k not in route):
                route[k]=route[n]+[k];todo.append(k)
        mods={G[n][0] for n in todo}
        t=sum(m.startswith('OAI.NumberTheory.Transcendence.Tensor') for m in mods)
        o=sum(m.startswith('OAI.') for m in mods)
        own=set(modules())
        partial.append((root,len(route),t,o,len(mods&classic),len(mods&own),len(mods&{p.stem for p in (BASE/'private').glob('*.olean')})))
        counts[root]=len(route)
        picked=set()
        for n in todo:
            m=G[n][0]
            if m not in picked and (m in files or m.startswith('Bridge') or m in ('OrbFoundation','ChannelSupply','ChannelEnd','OrbThinCarry','EnvelopeScale')):
                picked.add(m)
                trace.append((root,m,len(route[n])-1,n,' -> '.join(route[n])))
    table(folder/'roots.tsv',partial)
    table(folder/'module-paths.tsv',trace)
    return counts

def compare(key):
    j,units,adds=INDEX[key]
    folder=dest(key)
    prev=path(j)
    before=graph(prev);after=graph(folder)
    a={m for m,c,n in rows(prev/'modules.tsv')}
    b={m for m,c,n in rows(folder/'modules.tsv')}
    check(b==a|set(units),'module drift',b-a-set(units),a-b)
    baseEdges=rows(prev/'imports.tsv')
    now=rows(folder/'imports.tsv')
    check([r for r in now if r[0] in a]==baseEdges,'unexpected import change')
    check(not {m for m in b if m in {x[1] for x in stages[:j+1]}},'return of excluded supplier')
    check(all(n in after and after[n]==d for n,d in before.items()),'changed original nodes')
    check(all(d[0] in units and d[2]=='false' for n,d in after.items() if n not in before),'bad extra')
    check(set(adds)<=set(after),'missing targets')
    check(not (set(text(folder/'resident.txt').splitlines()) & (set(after)-set(before))),'resident client')
    rr=rows(folder/'repeats.tsv');baseRep=rows(prev/'repeats.tsv')
    check(rr[:len(baseRep)]==baseRep and all(b in units and eq==e==t=='true'
        for a,b,n,eq,e,t in rr[len(baseRep):]),'duplicate')
    check(sum(int(n) for m,c,n in rows(folder/'modules.tsv'))==len(after)+len(rr),'declaration count')
    for root in adds:
        used=walk(after,root)
        check(not any(after[k][2]=='true' for k in used),'unsafe dependency',root)
        check(not (used&set(roots)),'earlier endpoint called',root,used&set(roots))
    x=walk(after,'OrbArithmetic.ByPulse.statement')
    usemod={after[n][0] for n in x}
    check({'OrbPacking','OrbPulseCap','PulseSeeds','PulsePayment','PulseReceiver','BudgetWalk','BudgetEnd',
        'OrbReserve','OrbNumeric','OrbFuel','OrbCentered','OrbViewSum','OrbLayoutSum','OrbSampling'}<=usemod,
        'missing expected module in Pulse proof')
    for short in ['ByPulse.receiver','ByPulse.simultaneous','PriceBridge.clash','Channel.actual_loss',
        'Channel.carry_count','Channel.permanent','Channel.budget_steps']:
        check('OrbArithmetic.'+short in x,'failed required path',short)
    check({'PrimeOrb.Packing.boxes','PrimeOrb.Pulse.room','PrimeOrb.Pulse.schedule'}<=x,'pulse path')
    check(not any(n.startswith(('OrbArithmetic.ByDigits.','OrbArithmetic.ByFirst.','OrbArithmetic.ByOrbit.'))
        or n in {'OrbArithmetic.ByBudget.statement','OrbArithmetic.ByEnvelope.statement','OrbArithmetic.ByBudget.no_excess','OrbArithmetic.ByEnvelope.no_excess'}
        for n in x),'earlier receiver path')
    for n in ['PrimeOrb.Split.last_sign','PrimeOrb.Pulse.least','PrimeOrb.Pulse.room']:
        check(not {after[k][0] for k in walk(after,n)}-set(units),'isolated arithmetic drift',n)
    cx=walk(after,'OrbArithmetic.ByChain.statement')
    check({'OrbArithmetic.'+k for k in ['ByChain.receiver','Channel.Universal.total',
        'Channel.step_bound','Channel.actual_loss','PriceBridge.clash']} <= cx,'missing depth argument')
    check(not {'OrbArithmetic.'+k for k in ['ByPulse.statement','ByPulse.no_excess',
        'ByBudget.statement','ByEnvelope.statement']} & cx,'reused other conclusion')
    for n in ['OrbArithmetic.Feasible.exact_range','OrbArithmetic.Feasible.finite_iff']:
        check(not any(after[k][0].startswith('OAI.NumberTheory.Transcendence.Tensor')
            for k in walk(after,n)),'unexpected tensor scale dependency')
    return len(after),len(before),len(a),len(b),sum(t[2]=='false' for t in after.values()),len(rr)-len(baseRep)
def paired_graph(key,folder):
    wd=BASE/('walk-'+key)
    check(text(BASE/('Walk'+key+'.lean'))==walk_spec(key),'walk driver changed')
    diag={}
    for filename in ['imports.tsv','modules.tsv','repeats.tsv','resident.txt','external.txt','graph.tsv']:
        def body(d):
            p=d/filename
            if p.exists():return p.read_bytes()
            check(p.name=='graph.tsv','missing',p)
            return gzip.decompress((d/'graph.tsv.gz').read_bytes())
        x=body(wd)
        check(x==body(folder),'walk and replay saw different inputs',filename)
        diag[filename]=hashlib.sha256(x).hexdigest()
    save(folder/'walk-comparison.json',diag)
    check(graph(wd)==graph(folder),'graph semantic drift')
    p=wd/'graph.tsv';z=wd/'graph.tsv.gz'
    if p.exists():
        check(p.stat().st_nlink==1 and not p.is_symlink(),'linked graph')
        raw=p.read_bytes()
        if not z.exists():
            with z.open('xb') as f:f.write(gzip.compress(raw,compresslevel=5,mtime=0))
        check(gzip.decompress(z.read_bytes())==raw,'bad walk compression')
        p.unlink()
    return list(wd.iterdir())
def verify_clients(key):
    j,units,adds=INDEX[key]
    folder=dest(key)
    driver='Replay'+key
    root_hash=hashcheck(j)
    reports=inspect(key)
    log=receipt(driver)
    check(text(BASE/(driver+'.lean'))==compile_spec(key),'driver changed')
    all_n,stable,ma,mb,safe,rep=compare(key)
    names=graph(folder)
    plen=len(text(folder/'resident.txt').splitlines())
    check(f'KERNEL_REPLAY {mb} modules, {safe} safe declarations, {plen} already in upstream' in log,'replay failure')
    check(set(re.findall(r'^REFITTED (\S+)$',log,re.M))==set(roots),'original targets')
    check(set(re.findall(r'^CLIENT (\S+)$',log,re.M))==set(adds),'new targets')
    walkfiles=paired_graph(key,folder)
    audit=receipt('Walk'+key)
    check(set(re.findall(r'^AUDIT (\S+)$',audit,re.M))==set(adds),'audit targets')
    library='Library'+key
    check(text(BASE/(library+'.lean'))==library_spec(key),'library audit driver changed')
    outlog=receipt(library)
    check(re.findall('UPSTREAM_SHARED (\\d+) modules',outlog)==re.findall('UPSTREAM_SHARED (\\d+) modules',log),'library inputs')
    wd=BASE/('walk-'+key)
    ax=sorted(re.findall(r'^ALLOWED_AXIOM (\S+)$',outlog,re.M))
    check(ax==['Classical.choice','Quot.sound','propext'],'axiom policy',ax)
    local,external=map(int,re.search(r'^LOCAL_UNION (\d+) SEEDS (\d+)$',audit,re.M).groups())
    seen=set(text(wd/'project.txt').splitlines())
    seeds={json.loads(s)[0] for s in text(wd/'seeds.jsonl').splitlines()}
    check(local==len(seen) and external==len(seeds),'coverage sizes')
    shared=set(text(folder/'resident.txt').splitlines())
    reachable=set()
    todo=adds.copy()
    for n in todo:
        if n in reachable or n in shared:continue
        reachable.add(n)
        todo.extend([k for k in names[n][3] if k not in reachable])
    check(reachable==seen,'project walk changed',len(seen),len(reachable))
    outnames=set(text(wd/'outside.txt').splitlines())
    nup=int(re.search(r'^EXTERNAL_UNION (\d+) MISSING 0 REJECTED 0$',outlog,re.M).group(1))
    check(nup==len(outnames) and seeds<=outnames,'external coverage')
    check(not seen&outnames,'duplicate reachable name')
    check(set(todo) & shared <= seeds,'missing resident')
    check(seeds <= shared | set(text(folder/'external.txt').splitlines()),'unexpected external names')
    total=nup+local
    check(total>100000,'implausible coverage')
    check(set(n for _,n,_ in reports)<=set(names),'unfound client axiom report')
    table(folder/'axioms.tsv',reports)
    rootsizes=write_paths(names,adds,folder)
    check(all(not data[2]=='true' for n,data in names.items() if n in set(adds)),'unsafe roots')
    p=folder/'graph.tsv';z=folder/'graph.tsv.gz'
    if p.exists():
        check(p.stat().st_nlink==1 and not p.is_symlink(),'linked graph')
        raw=p.read_bytes()
        if not z.exists():
            with z.open('xb') as g:g.write(gzip.compress(raw,compresslevel=5,mtime=0))
        check(gzip.decompress(z.read_bytes())==raw,'roundtrip')
        p.unlink()
        check(graph(folder)==names,'bad compression')
    totals=dict(modules=mb,kernel_safe=safe,already_in_upstream=plen,all_names=all_n,
        retained_inputs=stable,extra_names=all_n-stable,client_modules=mb-ma,
        identical_helpers=rep,full_dependency_union=total,project_union=local,external_union=nup,boundary=external,missing=0,axioms=ax,removed=j+1,
        client_targets=len(adds),client_reports=len(reports))
    files=[p for p in folder.iterdir() if p.is_file() and p.name!='sealed.json']
    files+=walkfiles
    files+=[BASE/(u+'.'+ext) for u in units+[driver,'Walk'+key,library] for ext in ['lean','log','receipt.json']]
    data=dict(totals=totals,roots=rootsizes,files={p.relative_to(BASE).as_posix():sha(p) for p in files},parent=root_hash)
    if (folder/'sealed.json').exists():check(read(folder/'sealed.json')==data,'seal drift')
    else:save(folder/'sealed.json',data)
    print(totals)
def main():
    _,key,action=sys.argv
    j,units,adds=INDEX[key]
    out=dest(key)
    if action=='prepare':
        check(not (out/'sealed.json').exists(),'sealed root')
        hashcheck(j);inspect(key)
        emit(BASE/('Replay'+key+'.lean'),compile_spec(key))
        out.mkdir(exist_ok=True)
        (BASE/('walk-'+key)).mkdir(exist_ok=True)
        emit(BASE/('Walk'+key+'.lean'),walk_spec(key))
        emit(BASE/('Library'+key+'.lean'),library_spec(key))
    elif action=='preflight':print(compare(key))
    elif action=='verify':verify_clients(key)
    else:raise ValueError(action)
if __name__=='__main__':main()
