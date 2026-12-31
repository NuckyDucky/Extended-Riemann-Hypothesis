"""Check the source imports of the frozen proofs, with the actual ProjectLib order.

This performs an offline object and path check. It makes no assertion about
the contents of the transitive declaration graph or historical independence.
"""
from pathlib import Path
import argparse, hashlib, json, re, functools
from LocalChecks import root, outputs, table, read, sha

workspace = root.parents[1]
mathlib = workspace / 'L37/stable/.lake/packages/mathlib/.lake/build/lib/lean'
stable = workspace / 'L37/stable'
import_line = re.compile(r'(?m)^[ \t]*(?:(?:public|private|meta) +)*import\s+([^\n\r]+)')
name = re.compile(r'^[\w.]+$')

@functools.cache
def object_id(p):
    assert p.is_file(), p
    return sha(p)

def imports(source):
    for match in import_line.finditer(source):
        rest = match[1].split('--')[0].strip()
        if rest == 'all':
            raise ValueError(match[0])
        for n in rest.split():
            if not name.fullmatch(n):
                raise ValueError(match[0])
            if n != 'all': yield n

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--record',action='store_true')
    opt=args.parse_args()
    inputs=json.loads(read(outputs/'LocalChecks.json'))['checked']
    by_digest={(m['module'], m['parts'][m['module']+'.olean']):m for m in inputs}
    by_source={(m['module'],m['source_sha256']):m for m in inputs}
    assert len(by_source)==len(inputs)
    records=[]
    ready=set()
    for m in inputs:
        src = root/m['source']
        assert sha(src)==m['source_sha256']
        assert sha(Path(m['receipt']))==m['receipt_sha256']
        assert json.loads(read(Path(m['receipt'])))['libraries']==m['libraries']
        libs=list(map(Path,m['libraries']))
        for p in libs:
            if not p.is_dir():
                raise FileNotFoundError(p)
            if (p/'receipt.json').exists():
                r=json.loads(read(p/'receipt.json'))
                expected = by_source[(r['module'],r['sha256'])]
                assert r['sha256']==expected['source_sha256'],(m['source'],p)
                assert (p/'receipt.json').samefile(Path(expected['receipt'])),p
                for item,digest in r['parts'].items():
                    assert digest==object_id(p/item),(m['source'],p,item)
        for unit in imports(read(src)):
            leaf=Path(*unit.split('.')).with_suffix('.olean')
            locs=[(i+1,p/leaf) for i,p in enumerate(libs) if (p/leaf).exists()]
            if unit.split('.')[0]=='Mathlib':
                assert not locs, (m['source'],unit,locs)
                locs=[(0, mathlib/leaf)]
            if not locs:
                raise FileNotFoundError((m['source'],unit))
            pos,chosen=locs[0]
            digest=object_id(chosen)
            for _,p in locs[1:]:
                assert object_id(p)==digest, (m['source'],unit,locs)
            direct=by_digest.get((unit,digest))
            if direct:
                prior=Path(direct['receipt']).parent/(unit+'.olean')
                assert object_id(prior)==digest, (m['source'],unit,chosen,prior)
                same=chosen.samefile(prior)
                kind='local-same-file' if same else 'local-same-content'
                ready.add(unit)
            else:
                kind='mathlib' if pos==0 else 'external'
            family={str(chosen.name):digest}
            for extra in ['.private','.server']:
                other=chosen.with_name(chosen.name+extra)
                if other.exists(): family[other.name]=object_id(other)
            records.append(dict(source=m['source'], imported=unit, kind=kind, slot=pos,
                path=str(chosen), sha256=digest, choices=len(locs), family=family))
    result=dict(toolchain='4.37.0',stable_manifest_sha256=sha(stable/'lake-manifest.json'),
                inputs_sha256=sha(outputs/'LocalChecks.json'),direct=records)
    path=outputs/'DirectImports.json'
    if opt.record:
        path.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
        table(outputs/'DirectImports.tsv',records,'source imported kind slot path sha256 choices'.split())
    else:
        assert result==json.loads(read(path)), 'Direct imports changed since recording'
    print(f'{len(records)} direct imports. {len(set((r["imported"],r["sha256"])for r in records))} distinct module objects.')
    from collections import Counter
    print(dict(Counter(r['kind'] for r in records)))
    print('Current paths and hashes only. Transitive audit requires the engine graph.')
if __name__=='__main__': main()
