"""Compare pairs of Lean declaration and module names in Lean proof traces.

Use fresh_closure.ndjson files from the square and positive-scale replays.
For the original, use the closure-0.ndjson emitted by Trace.lean on the
pinned upstream Main.lean compiled in its original scale environment as
StandaloneOriginal. Alternatively supply the positive-scale closure followed
by --uniform with the OrbitResidues closure or --guarded with the
GuardedCylinder closure or --focused with the FocusedCylinder closure.
This compares names in one environment. Types and bodies can differ.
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


def compare_variant(positive, other, kind):
    p,ps = scan(positive,'FieldTarget.PrimePairs.CylinderAny.supplied_erh')
    targets = {'focused':'FieldTarget.PrimePairs.FocusedCylinder.supplied_erh',
               'uniform':'FieldTarget.OrbitResidues.supplied_erh',
               'guarded':'FieldTarget.PrimePairs.GuardedCylinder.supplied_erh'}
    u,us = scan(other,targets[kind])
    change = dict(shared=len(us & ps),dropped=sorted(ps-us),added=sorted(us-ps))
    return {'positive':p,kind:u,'fromPositive':change}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('positive',type=Path)
    parser.add_argument('squares',type=Path,nargs='?')
    parser.add_argument('reference',type=Path,nargs='?')
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--uniform',type=Path)
    group.add_argument('--guarded',type=Path)
    group.add_argument('--focused',type=Path)
    args=parser.parse_args()
    other = args.uniform or args.guarded or args.focused
    if other and not (args.squares or args.reference):
        result = compare_variant(args.positive,other,'uniform' if args.uniform else 'guarded' if args.guarded else 'focused')
    elif args.squares and args.reference and not other:
        result = compare(args.positive,args.squares,args.reference)
    else:
        parser.error('give either squares and reference or --uniform/--guarded/--focused with the second closure')
    print(json.dumps(result,sort_keys=True,ensure_ascii=False,indent=2))
