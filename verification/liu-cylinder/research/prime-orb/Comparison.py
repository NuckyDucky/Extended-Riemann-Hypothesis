"""Fresh kernel replay of the expanded client set under the eight replacements."""
from collections import defaultdict
import csv
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Replay as r
from PricePaths import compare

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def verify_groups(registry):
    """Recreate the locally checked, grouped sources in memory. This only checks identity."""
    groups = defaultdict(dict)
    for row in csv.DictReader(r.read(HERE/'Comparisons.tsv').splitlines(),delimiter='\t'):
        groups[row['check_group']][row['module']] = row['check_source_sha256']
    order = r.json_data(HERE/'CheckGroups.json')
    r.check(set(order)==set(groups),'Unlisted local check group')
    for name, members in groups.items():
        seq = order[name]
        r.check(seq and len(seq)==len(set(seq)) and set(members) <= set(seq) <= set(registry),
                f'Invalid input list {name}')
        sources = [r.read(HERE/'comparison'/(m+'.lean')) for m in seq]
        check_sums = set(members.values())
        r.check(len(check_sums)==1, name)
        if len(sources) == 1:
            material = sources[0]
        else:
            headers = []
            bodies = []
            for source in sources:
                lines = source.splitlines()
                for line in lines:
                    if line.startswith('import ') and line.split()[-1] not in seq and line not in headers:
                        headers.append(line)
                bodies.append('\n'.join(line for line in lines if not line.startswith('import ')))
            material = '\n'.join(headers)+'\n\n'+'\n\n'.join(bodies)+'\n'
        r.check(sha256(material.encode()).hexdigest() in check_sums, f'Group identity differs {name}')
    for prefix in ('Direct','Current'):
        m = r.json_data(HERE/(prefix+'.json'))
        r.check(set(groups[m['module']].values()) == {m['source_sha256']},'Direct group hash')
        table = list(csv.DictReader(r.read(HERE/(prefix+'.tsv')).splitlines(),delimiter='\t'))
        r.check(len(table) == len({s['declaration'] for s in table}) and
                all(s['owner'].startswith('OAI.NumberTheory.Transcendence.Tensor.') for s in table),
                'Bad direct owner matrix')
        for name, obj in m['results'].items():
            r.check(all(s[name] in ('0','1') for s in table), f'Invalid membership {name}')
            r.check(obj['graph_axiom_policy']=='pass' and 'sorryAx' not in obj['forbidden_paths'],
                    f'Failed stored audit {name}')
            subset = [s for s in table if s[name]=='1']
            r.check(len(subset)==obj['tensor'] and len({s['owner'] for s in subset}) == obj['owners'],
                    f'Wrong direct graph counts {name}')
            r.check(obj['graph_complete'] and not obj['missing_count'] and not obj['truncated']
                    and set(obj['graph_axioms'])==ALLOWED, f'Incomplete stored walk {name}')
        r.check(all(name in set(t for mod in registry.values() for t in mod) for name in m['results']),
                'Unregistered direct probe')


def ledger(openai):
    rows = list(csv.DictReader(r.read(HERE/'Comparisons.tsv').splitlines(),delimiter='\t'))
    modules = defaultdict(dict)
    for row in rows:
        module, target = row['module'], row['theorem']
        src = HERE/'comparison'/(module+'.lean')
        r.check(r.digest(src.read_bytes()) == row['source_sha256'], f'Stale source for {module}')
        r.check(re.fullmatch(r'[A-Za-z0-9_.]+',target) and target not in modules[module], target)
        ax = set(row['axioms'].split(','))
        r.check(ax <= ALLOWED, target)
        modules[module][target] = ax
    r.check(set(modules) == {p.stem for p in (HERE/'comparison').glob('*.lean')},'Missing client records')
    r.check(len({row['theorem'] for row in rows}) == len(rows), 'Target repeated')
    official = openai/'OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean'
    supplied = HERE/'comparison/OrbJoin.lean'
    contract = lambda p, n: r.read(p).split('def '+n+' : Prop :=',1)[1].split('\n\n',1)[0]
    r.check(contract(official,'ArithmeticBound') == contract(supplied,'ArithmeticTarget'),
            'The arithmetic interface differs from the pinned statement')
    print(f'Compared the arithmetic interface and {len(rows)} registered targets in {len(modules)} modules')
    verify_groups(modules)
    return dict(modules)


def registered(data, report, module):
    found = re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]+)\]", report)
    actual = {name:{p.strip() for p in deps.split(',')} for name,deps in found}
    empty = re.findall(r"^'([^'\n]+)' does not depend on any axioms$", report, re.M)
    actual.update({name: set() for name in empty})
    r.check(actual == data[module] and len(actual) == len(found) + len(empty),
            f'Axiom check for {module}')


def lines(log, name):
    return [v.removeprefix(name+' ') for v in log.splitlines() if v.startswith(name+' ')]


def expanded(name, order, targets):
    raw = r.read(r.B/(name+'Final.lean'))
    if name != 'Library':
        for array, extra in [('clients',order), ('allTargets',targets)]:
            prefix = '  let '+array+' : Array Name := #['
            matches = [s for s in raw.splitlines() if s.startswith(prefix)]
            r.check(len(matches) == 1 and matches[0].endswith(']'),f'Unexpected array {array}')
            old = matches[0]
            r.check(set(old[len(prefix):-1].replace('`','').split(', ')).isdisjoint(extra),array)
            raw = raw.replace(old,old[:-1]+''.join(', `'+n for n in extra)+']')
    return raw.replace('clients-Final','clients-Comparison').replace('walk-Final','walk-Comparison')


def replay(args, order, data, run, libs, packages):
    out = args.out.resolve()
    root = out/'work'/r.B.name
    m = {n:mod for mod in order for n in data[mod]}
    original = lines(r.read(r.B/'ReplayFinal.log'),'CLIENT')
    targets = {**dict.fromkeys(original), **m}
    r.check(len(targets) == len(m)+278, 'Unexpected target overlap')
    for tag in ('clients-Comparison','walk-Comparison'):
        (root/tag).mkdir()
    def driver(name,paths):
        label = name+'Comparison'
        src = label+'.lean'
        text = expanded(name,order,sorted(m))
        (root/src).write_bytes(text.encode())
        output = run(label,root,[src],paths)
        print(label,'source',sha256(text.encode()).hexdigest(),flush=True)
        for s in output.splitlines():
            if s.startswith(('KERNEL_REPLAY ','LOCAL_UNION ','ALLOWED_AXIOM ','EXTERNAL_UNION ')):
                print(s,flush=True)
        return output
    kernel = driver('Replay',libs)
    r.check(len(lines(kernel,'KERNEL_REPLAY')) == 1, 'Missing kernel replay')
    r.check(sorted(lines(kernel,'CLIENT')) == sorted(targets),'Replay target mismatch')
    r.check(sorted(lines(kernel,'RETIRED')) == sorted(lines(r.read(r.B/'ReplayFinal.log'),'RETIRED')),
            'Replacement list mismatch')
    walk = driver('Walk',libs)
    r.check(sorted(lines(walk,'AUDIT')) == sorted(targets),'Audit target mismatch')
    for file in ['graph.tsv','modules.tsv','resident.txt','imports.tsv','repeats.tsv']:
        r.check((root/'walk-Comparison'/file).read_bytes() == (root/'clients-Comparison'/file).read_bytes(),
                f'Inconsistent kernel and audit inputs for {file}')
    external = driver('Library',packages)
    r.check(set(lines(external,'ALLOWED_AXIOM')) == ALLOWED,'Axiom policy')
    outside = len(r.read(root/'walk-Comparison/outside.txt').splitlines())
    r.check(lines(external,'EXTERNAL_UNION') == [f'{outside} MISSING 0 REJECTED 0'],'Incomplete walk')
    compare(root/'walk-Comparison',targets,out)
    print('Identical export and walk. All',len(targets),'targets checked, including',len(m),'new clients.')
