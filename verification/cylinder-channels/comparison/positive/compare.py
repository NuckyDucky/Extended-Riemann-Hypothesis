"""Compare pairs of Lean declaration and module names in three proof traces.

Use fresh_closure.ndjson files from the square and positive-scale replays.
For the original, use the closure-0.ndjson emitted by Trace.lean on the
pinned upstream Main.lean compiled in its original scale environment as
StandaloneOriginal. This does not compare types or theorem bodies.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path


def scan(path, name, trace=False):
    modules = set()
    selected = set()
    count = 0
    with path.open(encoding='utf8') as stream:
        if trace:
            axes = json.loads(next(stream))
            if set(axes) != {'Classical.choice','propext','Quot.sound'}:
                raise ValueError('unexpected axioms in reference')
        for count,line in enumerate(stream,1):
            n,m,*rest = json.loads(line)
            if count == 1 and n != name:
                raise ValueError((name,n))
            if m.startswith('OAI.'):
                selected.add((n,m))
            modules.add(m)
    if not count:
        raise ValueError('empty trace')
    groups = Counter('.'.join(m.split('.')[:3]) for n,m in selected)
    return dict(target=name,rows=count,modules=len(modules),external=len(selected),
                externalModules=len({m for _,m in selected}),namespaces=groups,
                sha256=hashlib.sha256(path.read_bytes()).hexdigest()),selected


def compare(positive, squares, reference):
    p,ps = scan(positive,'FieldTarget.PrimePairs.CylinderAny.supplied_erh')
    s,ss = scan(squares,'FieldTarget.PrimePairs.CylinderSquares.supplied_erh')
    o,os = scan(reference,'OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine',True)
    def diff(old):
        return dict(shared=len(ps & old),dropped=sorted(old-ps),added=sorted(ps-old))
    return dict(positive=p,squares=s,standalone=o,fromSquares=diff(ss),fromStandalone=diff(os))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ['positive','squares','reference']:
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    print(json.dumps(compare(args.positive,args.squares,args.reference),
                     sort_keys=True,ensure_ascii=False,indent=2))
