"""Read-only Pulse audit over pinned export files. No Lean, main DB or build tools.
No replay is started. Requires completed WalkPulse and LibraryPulse. Run with Python 3.11+ and -B.
"""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sqlite3

ROOT = Path(__file__).resolve().parent
L37 = ROOT.parents[1]/'L37'
ENGINE = ROOT.parent/'lean-research-engine'
DATA = ENGINE/'.data'
BULK = DATA/'bulk'
LIB = BULK/'mathlib'
LOOK = BULK/'lookup'
SHARP = ROOT.parent/'orb-arithmetic27/sharp'
SUP = ROOT/'supported'
W = ROOT/'walk-Pulse'
C = ROOT/'clients-Pulse'
LIVE = '6c6c7ba1b2ac4c67177182e89e60d77738c57b0b845447ba709240e37f4c7d35'
MATH = 'a5a727240511b2e04f0a4a15031b96e8604f1494542779af10b40310b7c19246'
ARCH = 'f5dced59e9ddd857682dc083b57ae64195254ff56c0d389fa396fd89eda286de'
AX = {'propext', 'Quot.sound', 'Classical.choice'}


def check(ok, *detail):
    if not ok:
        raise ValueError(' '.join(map(str, detail)))


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def bound(p, expected):
    check(sha(p) == expected.lower(), 'digest mismatch', p)
    return p


def read(p):
    return json.loads(p.read_bytes())


def lines(p):
    return p.read_text(encoding='utf-8-sig').splitlines()


def graph(label, revision, digest):
    [marker] = [p for p in (DATA/'research.db.graph').glob('*.json')
                if read(p)['label'] == label and read(p)['revision'] == revision]
    p = bound(marker.with_suffix('.sqlite'), digest)
    meta = read(marker)
    check(meta['sha256'] == digest and meta['bytes'] == p.stat().st_size, 'bad projection marker')
    db = sqlite3.connect(p.as_uri()+'?mode=ro&immutable=1', uri=True)
    check(db.execute('SELECT key FROM binding').fetchall() == [(p.stem,)], 'wrong binding')
    return db, meta['scope']


def row(db, name):
    data = db.execute('SELECT kind,deps FROM node WHERE name=?', (name,)).fetchone()
    check(data and data[0] and data[0] != 'ambiguous' and data[1], 'unknown/ambiguous', name)
    return data[0], json.loads(data[1])


def inputs():
    math, scope = graph('mathlib437', MATH, '594d761b507ebedf92238d609c57907f928a1a6e06482acddd0bf4e66dadc45b')
    sharp, oldscope = graph('sharp437', ARCH, 'f54d15169670e1bd725f2a9e04387e2c7981409828824e1628524a6fdb3c0ca3')
    info = read(bound(LOOK/'summary.json', 'c51057132086367dfeb49a8a8b48a43400b1658008fe893a5f8b0deda5a4587d'))['mathlib437']
    check(info['revision'] == MATH and info['unresolved'] == 0, 'lookup metadata')
    for file, key in [('plan.json','plan'), ('manifest.jsonl','manifest'), ('loaded.txt','loaded'),
                      ('upstream.jsonl','upstream'), ('output-sha256.json','content_index')]:
        bound(LIB/file, info[key+'_sha256'])
    check(scope == 'lean:'+MATH+':'+info['upstream_sha256'], 'upstream scope')
    for file in ['choices', 'receipt']:
        bound(LOOK/'mathlib437'/(file+'.json'), info[file+'_sha256'])
    ticket = read(LOOK/'mathlib437/receipt.json')
    for k, h in ticket['hashes'].items():
        bound(LOOK/'mathlib437'/k, h)
    bound(ENGINE/'lean/Lookup.lean', info['source_sha256'])
    with bound(LOOK/info['file'], info['sha256']).open('rb') as f:
        choices = {n:(k,ds) for n,k,ds in map(json.loads, f)}
    variants = {}
    with (LOOK/'mathlib437/variants.jsonl').open('rb') as f:
        for n,k,ds,_ in map(json.loads, f):
            variants.setdefault(n,set()).add((k,tuple(sorted(ds))))
    with (LOOK/'mathlib437/winners.jsonl').open('rb') as f:
        winners = {n:(k,ds) for n,k,ds,_ in map(json.loads, f)}
    check(winners.keys() == variants.keys() and len(winners)==698, 'repeated names')
    check(choices == {n:winners[n] for n,v in variants.items() if len(v)>1}
          and len(choices)==18, 'wrong variant selection')
    for n,(k,ds) in winners.items():
        check((k,tuple(sorted(ds))) in variants[n], 'unknown winner', n)
        if n not in choices:
            a,b = row(math,n)
            check(k==a and set(b)==set(ds), 'duplicate disagrees with projection', n)

    manifest = read(bound(DATA/f'live27/manifests/{LIVE}.json',
                          'ea31a323cac30d7fd03f841120f7d7c8320332ffd74bf777364d25e6790f88d7'))
    folder = BULK/'live27'/manifest['export']
    summary = read(bound(folder/'summary.json', '1da1d5d94f57067c96e203cd4889ad20c051223962465cebb3edde50559b13b7'))
    plan = read(bound(folder/'plan.json', summary['plan_sha256']))
    check(summary['revision'] == manifest['export'] and read(folder/'ingestion.json')['revision'] == LIVE, 'live pins')
    archive = read(bound(BULK/'sharp27/plan.json', plan['sharp_plan_sha256']))
    for job in [plan, archive, read(LIB/'plan.json')]:
        check(job['toolchain'] == info['toolchain'] == '4.37.0' and job['compiler'] == info['compiler'], 'compiler')
        bound(ENGINE/'lean/Bulk.lean', job['worker_sha256'])
        bound(L37/'stable/lake-manifest.json', job['manifest_sha256'])
    bound(ENGINE/'lean/Live.lean', plan['live_worker_sha256'])
    bound(L37/'day19/unified20/verified5214.json', plan['store_sha256'])
    check(oldscope == 'project:sharp437:'+sha(BULK/'sharp27/upstream.jsonl')+':'+sha(SHARP/'graph.tsv'), 'Sharp scope')
    seal = read(bound(SUP/'sealed.json','655a4da306be48a3c3b8f33bb1cae4307897800f2d4a1f6ed767c4ce5f7f2d94'))
    for name, h in seal['baseline'].items():
        bound(ROOT/name, h)
    for m, d in read(SUP/'files.json').items():
        files = {'source/'+m+'.lean':d['source'], 'logs/'+m+'.log':d['log'], 'receipts/'+m+'.json':d['receipt']}
        files.update({'lib/'+k:v for k,v in d['outputs'].items()})
        check(files.items() <= manifest['files'].items(), 'old local pin', m)
    mods = lambda p: {x.split('\t')[0] for x in lines(p/'modules.tsv')}
    roster = set(lines(bound(folder/'loaded.txt', summary['loaded_sha256']))) - mods(SUP)
    base = set(lines(bound(BULK/'sharp27/loaded.txt', plan['sharp_loaded_sha256']))) - mods(SHARP)
    check(roster == base and set(lines(LIB/'loaded.txt')) <= roster, 'archive module sets')
    return math, sharp, bound(folder/'selected.jsonl', summary['selected']['sha256']), choices, set(winners), roster


def receipt(unit):
    r = read(ROOT/(unit+'.receipt.json'))
    bound(ROOT/(unit+'.lean'), r['source'])
    log = bound(ROOT/(unit+'.log'), r['log']).read_text(encoding='utf-8-sig')
    check(r['exit'] == 0 and r['lean'] == '4.37.0' and r['scope'] == ('clean' if unit=='LibraryPulse' else 'supported')
          and not re.search(r'error:|warning:|sorryAx|uncaught exception', log), unit)
    return log


def graphfile(p):
    return gzip.open(p/'graph.tsv.gz', 'rb')


def project(sharp, selected, roster):
    seal = read(bound(C/'sealed.json', '7bc16e386fe0b487562de643daa262a96429a1e4de7e773a444d34e1907d1265'))
    parent = read(bound(ROOT/'step-Numeric/sealed.json', seal['parent']))
    for record in (seal, parent):
        for name, h in record['files'].items():
            bound(ROOT/name, h)
    walk, replay = receipt('WalkPulse'), receipt('ReplayPulse')
    for item in ['imports.tsv', 'modules.tsv', 'repeats.tsv', 'resident.txt', 'external.txt']:
        bound(W/item, sha(C/item))
    with graphfile(W) as f, graphfile(C) as g:
        check(hashlib.file_digest(f,'sha256').digest() == hashlib.file_digest(g,'sha256').digest(), 'graph disagreement')
    mods = {s.split('\t')[0] for s in lines(W/'modules.tsv')}
    order = dict.fromkeys(n for _,n in (s.split('\t') for s in lines(W/'imports.tsv')) if n not in mods)
    imports = read(W/'upstream.json')
    check([i['module'] for i in imports] == list(order) and order.keys() <= roster, 'upstream imports')
    check(f'UPSTREAM_SHARED {len(roster)} modules' in replay, 'replay import count')
    roots = [l.split(' ',1)[1] for l in walk.splitlines() if l.startswith('AUDIT ')]
    check(len(set(roots)) == len(roots) == 32 and set(roots) == set(re.findall(r'^CLIENT (\S+)$', replay, re.M)), 'target roster')
    resident = set(lines(W/'resident.txt'))
    external = set(lines(W/'external.txt'))
    variants = {s.split('\t')[2] for s in lines(W/'repeats.tsv') if 'false' in s.split('\t')[3:]}
    with graphfile(W) as f:
        rows = [tuple(l.decode().rstrip('\r\n').split('\t')[:5]) for l in f]
    ids = {r[1]:i for i,r in enumerate(rows)}
    check(len(ids)==len(rows) and resident <= ids.keys() and not ids.keys() & external, 'bad local roster')
    def children(s):
        return {rows[int(i)][1] for i in s.split(',') if i}
    def walk_local(todo):
        local, stops = set(), set()
        while todo:
            n = todo.pop()
            if n in local:
                continue
            if n in resident:
                stops.add(n)
                continue
            local.add(n)
            _,_,_,skip,edges = rows[ids[n]]
            check(skip=='false' and n!='sorryAx', 'bad local name', n)
            todo.extend(children(edges)-local)
        return local, stops
    local, stops = walk_local(roots.copy())
    main, mainstops = walk_local(['OrbArithmetic.ByPulse.statement'])
    check(local==set(lines(W/'project.txt')) and not local & variants, 'local union or conflicting helper')
    pairs = [json.loads(s) for s in lines(W/'seeds.jsonl')]
    seeds = {n for n,_ in pairs}
    # This simple spelling check holds for these inputs only. Lean decodes the typed names.
    check(all(n == '.'.join(map(str,reversed(xs))) for n,xs in pairs), 'unusual name needs Lean decoding')
    check(len(seeds)==len(pairs) and stops==seeds & resident and seeds <= resident | external, 'seed identity')
    check(f'LOCAL_UNION {len(local)} SEEDS {len(seeds)}' in walk, 'seed receipt')
    with (SUP/'graph.tsv').open(encoding='utf8') as f:
        old = {n:m for m,n,_ in (l.split('\t',2) for l in f) if n in local}
    inherited = {n for n in local if old.get(n) == rows[ids[n]][0]}
    with selected.open('rb') as f:
        overlay = {n:(k,ds) for n,k,ds in map(json.loads,f) if n in inherited}
    primary = mainstops.copy()
    known = stops.copy()
    for n in inherited:
        _,_,thm,_,edges = rows[ids[n]]
        k,ds = overlay[n] if n in overlay else row(sharp,n)
        check((k=='theorem') == (thm=='true') and set(ds) & ids.keys()==children(edges), 'inherited node', n)
        extern = {x for x in ds if x not in ids}
        known.update(extern)
        if n in main:
            primary.update(extern)
    check(primary <= known <= seeds, 'absent inherited seeds', sorted(known-seeds)[:5])
    print('roots',len(roots),'local',len(local),'resident stops',sorted(stops),'changed duplicate hits',len(local & variants))
    print('inherited',len(inherited),'live',len(overlay),'Sharp',len(inherited)-len(overlay),'remaining',len(local-inherited))
    print('seeds',len(seeds),'inherited or resident',len(known),'additional',sorted(seeds-known))
    print('ByPulse.statement local', len(main), 'inherited',len(main & inherited), 'associated seeds', len(primary))
    print('additional seeds outside Numeric roster',sorted(seeds-known-set(lines(ROOT/'step-Numeric/external.txt'))))
    return local, resident, primary, known, seeds


def outside(math, choices, repeated, roster, local, resident, primary, known, seeds):
    log = receipt('LibraryPulse')
    seen, axs, edges = set(), set(), 0
    h = hashlib.sha256()
    for phase, start in [('primary inherited', primary), ('inherited', known-primary), ('full', seeds-known)]:
        todo = sorted(start)
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            seen.add(n)
            check(n != 'sorryAx' and n not in choices, 'admission or root-sensitive duplicate', n)
            kind, ds = row(math,n)
            check(len(ds) == len(set(ds)), 'duplicate edge', n)
            if kind == 'axiom':
                axs.add(n)
            ds.sort()
            edges += len(ds)
            h.update(json.dumps([n,kind,ds], ensure_ascii=False,separators=(',',':')).encode()+b'\n')
            todo.extend(d for d in ds if d not in seen)
        if phase == 'inherited':
            before = seen.copy()
        print(phase,'nodes',len(seen),'edges',edges,'edge digest',h.hexdigest())
    # Contributions beyond the inherited boundary, measured without changing the seeds.
    added = set()
    for n in sorted(seeds-known):
        delta, todo = set(), [n]
        while todo:
            x = todo.pop()
            if x not in before and x not in delta:
                delta.add(x)
                todo.extend(row(math,x)[1])
        if delta:
            print('extra',n,len(delta))
        check(not delta & added, 'overlapping contributions')
        added.update(delta)
    check(added == seen-before, 'unexplained difference')
    actual = lines(W/'outside.txt')
    check(len(actual)==len(seen) and seen==set(actual) and not local & seen, 'external roster mismatch')
    check(f'EXTERNAL_UNION {len(seen)} MISSING 0 REJECTED 0' in log and
          f'UPSTREAM_SHARED {len(roster)} modules' in log, 'library log')
    check(axs==AX==set(re.findall(r'^ALLOWED_AXIOM (\S+)$',log,re.M)), 'axioms',axs)
    # This stream covers non-Mathlib constants imported with Lean and the Sharp project.
    matched = set()
    with (BULK/'sharp27/upstream.jsonl').open('rb') as f:
        for n,k,ds in map(json.loads,f):
            if n in seen:
                a,b = row(math,n)
                check(k==a and set(ds)==set(b), 'Sharp variant differs', n)
                matched.add(n)
    check(edges==3968624 and h.hexdigest()=='c5e74cb14d4c195891340fc04e12350b0a5a8c1ffeb17db3b9c190fc55b0d04b',
          'projected edge fingerprint changed')
    print('identical edge variants, seeds',len(repeated & seeds),'closure',len(repeated & seen))
    print('Sharp overlap',len(matched),'resident names in outside',sorted(resident & seen))
    print('same external name set, union',len(local)+len(seen),'axioms',sorted(axs))


if __name__ == '__main__':
    math, sharp, selected, choices, repeated, roster = inputs()
    try:
        outside(math, choices, repeated, roster, *project(sharp, selected, roster))
    finally:
        math.close()
        sharp.close()
