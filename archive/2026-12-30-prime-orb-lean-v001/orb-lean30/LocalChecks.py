"""Index successful shared checks of this paper, with source and object digests.

Run under Python 3.11+ from the ERH-Local workspace. No compiler or daemon calls.
The engine creates a receipt only on a successful compilation. A log alone,
with no matching object and source, is never admitted. Axiom reports are
matched in order against the entire source. This is local evidence only.
"""
from pathlib import Path
import argparse, json, re, hashlib, csv, os, collections

root = Path(__file__).resolve().parent
lib = root.parent / 'lean-research-engine' / '.data' / 'projects' / 'checked'
outputs = root / 'Evidence'
version = '4.37.0'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
read = lambda p: p.read_text(encoding='utf-8-sig')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: p.relative_to(root).as_posix()
cleanup = re.compile(r'(?m)^(?:[ \t]*)#print\s+axioms\s+([^ \t\r\n]+)')
event = re.compile(r"(?m)^'(.+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
problem = re.compile(r"(?im)(?:\berror(?:\([^)\r\n]*\))?:|sorryAx|uses .sorry.|Lean check failed|uncaught exception|^\s*PANIC\b)")
def table(path, rows, keys):
    with path.open('w', encoding='utf-8', newline='') as f:
        w = csv.DictWriter(f, delimiter='\t', fieldnames=keys, lineterminator='\n', extrasaction='ignore')
        w.writeheader()
        w.writerows(rows)

def receipt(p):
    source = sha(p)
    key = hashlib.sha256(str(p).lower().encode('utf-8')).hexdigest()
    file = lib / key / source / 'receipt.json'
    if not file.is_file():
        return None
    j = json.loads(read(file))
    assert Path(j['source']) == p and j['sha256'] == source and p.stem == j['module'], p
    assert (p.stem + '.olean') in j['parts'], p
    for name, expected in j['parts'].items():
        obj = file.parent / name
        assert obj.is_file() and sha(obj) == expected, obj
    return dict(source=rel(p), source_sha256=source, module=p.stem,
                receipt_sha256=sha(file), receipt=str(file), parts=j['parts'], libraries=j['libraries'])

def reports(log):
    content=read(log)
    if problem.search(content):
        return []
    ret = []
    for name, axioms in event.findall(content):
        a = [v.strip() for v in axioms.split(',') if v.strip()]
        if not set(a) <= allowed:
            return []
        ret.append((name, a))
    return ret


def collect():
    candidates={}
    issues=[]
    for sub in sorted(root.iterdir()):
        if not sub.is_dir() or sub.name in ('Evidence','Bundle','Archive','Release'):
            continue
        logs = {}
        for p in sub.glob('*.log'):
            roll=reports(p)
            if roll:logs[p]=roll
        for p in sorted(sub.glob('*.lean')):
            q=receipt(p)
            if q is None:
                continue
            source=read(p)
            names=cleanup.findall(source)
            matches=[(k,v) for k,v in logs.items() if len(names)==len(v)
                     and all(decl==want or decl.endswith('.'+want) for want,(decl,_) in zip(names,v))]
            if not names or not matches:
                issues.append((rel(p),'no compatible axiom log'))
                continue
            if re.search(r'(?m)^\s*(?:axiom|unsafe|opaque)\b|\b(?:admit|sorry|native_decide)\b',source):
                issues.append((rel(p),'manual code review needed'))
                continue
            log,entries=max(matches,key=lambda z:z[0].stat().st_mtime_ns)
            conflicts=sorted(rel(z[0]) for z in matches if z[0]!=log)
            q.update(log=rel(log),log_sha256=sha(log), alternative_logs=conflicts,
                     reports=len(entries),warnings=len(re.findall(r'warning:',read(log))),
                     declarations=entries)
            assert q['source_sha256']==sha(p),p
            candidates[q['source']]=q
    return candidates,issues

def evidence(info):
    allnames=collections.Counter()
    pergroup=collections.defaultdict(list)
    events=[]
    for row in info:
        key=row['source'].split('/')[0]
        pergroup[key].append(row)
        for decl,axes in row['declarations']:
            allnames[decl]+=1
            events.append(dict(source=row['source'],name=decl,axioms=', '.join(axes),log=row['log']))
    brief=[]
    for group,rows in sorted(pergroup.items()):
        names={decl for row in rows for decl,_ in row['declarations']}
        brief.append(dict(directory=group,files=len(rows),reports=sum(q['reports'] for q in rows),names=len(names)))
    return events,brief,allnames

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--record', action='store_true', help='write local reviewed manifest after checking receipts')
    p.add_argument('--discover', action='store_true', help='list sources with matching receipts and ordered reports')
    opt=p.parse_args()
    pool,issues=collect()
    if opt.discover:
        print('Available:', ', '.join(pool),'\nReview:',issues)
        return
    selection=[s.strip() for s in read(root/'CheckedFiles.txt').splitlines()
               if s.strip() and not s.strip().startswith('#')]
    assert len(selection)==len(set(selection))
    if set(selection)-pool.keys():
        raise ValueError(f'Missing or unmatched input: {set(selection)-pool.keys()}\n{issues}')
    mainlist=[pool[n] for n in selection]
    events,brief,names=evidence(mainlist)
    print(f'{len(mainlist)} local Lean sources. {len(events)} reports. {len(names)} distinct reported names.')
    print('These figures include application checks, imported results and supporting lemmas.')
    ledger=outputs/'LocalChecks.json'
    data=dict(toolchain=version,checked=mainlist)
    if opt.record:
        outputs.mkdir(exist_ok=True)
        ledger.write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
        table(outputs/'Sources.tsv',mainlist,'source source_sha256 log log_sha256 reports warnings receipt_sha256'.split())
        table(outputs/'Axioms.tsv',events,'source name axioms log'.split())
        table(outputs/'Counts.tsv',brief,'directory files reports names'.split())
    elif json.loads(json.dumps(data))!=json.loads(read(ledger)):
        raise ValueError('Manifest changed, compare the compiler receipts and logs')
    else:
        print('Source, module object, ordered axiom reports, receipt and log digests confirmed.')

if __name__=='__main__': main()
