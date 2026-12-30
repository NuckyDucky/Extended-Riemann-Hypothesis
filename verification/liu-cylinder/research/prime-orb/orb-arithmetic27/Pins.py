"""Compare the imported project modules with the local verified5214 source/object map.
Use the pinned Windows workspace. Writes only to the local evidence folder."""
from __future__ import annotations
from pathlib import Path
import hashlib, json, sys, collections

HERE = Path(__file__).resolve().parent
E = HERE/'evidence'
ROOT = Path.home()/'ERH-Local'/'L37'
STORE = ROOT/'day19'/'unified20'
PIN = STORE/'verified5214.json'

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def main():
    manifest=json.loads(PIN.read_text(encoding='utf-8-sig'))
    mods=[m for m,local,n in (line.split('\t') for line in (E/'modules.tsv').read_text(encoding='utf-8').splitlines()) if local=='false']
    audit=[]
    failed=[]
    hashes={}
    for m in mods:
        if m not in manifest:
            failed.append((m,'not pinned'))
            continue
        record=manifest[m]
        source=Path(record['source'])
        # One historical source carries one CRLF in lib. Its matching
        # upstream LF copy is present beside it. Verify both, never rewrite.
        if m=='Discriminant23FactorialSplitMask' and digest(source)!=record['sha']:
            lf=ROOT/'extra-audit'/'lf'/source.name
            raw=source.read_bytes()
            if raw.count(b'\r\n')!=1 or raw.replace(b'\r\n',b'\n')!=lf.read_bytes():
                failed.append((m,'unexpected edit to pinned source'))
            print('Exact LF source',lf,'verified against lib with one CRLF',digest(source))
            source=lf
        paths=[('source',source,record['sha'])]
        directory=STORE/'lib'/Path(*m.split('.')[:-1])
        for obj,sha in record['family'].items():
            paths.append(('object',directory/Path(obj).name,sha))
        stems={p.name for k,p,h in paths if k=='object'}
        for ext in ('.olean','.olean.server','.olean.private'):
            p=directory/(m.split('.')[-1]+ext)
            if (ext=='.olean' or p.exists()) and p.name not in stems: failed.append((m,'missing object in map',str(p)))
        for role,path,expected in paths:
            try:
                got=digest(path)
            except OSError as exc:
                failed.append((m,role,str(exc)))
                continue
            if expected.lower()!=got:
                failed.append((m,role,str(path),expected,got))
            short=str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
            audit.append((m,record['branch'],role,short,got))
        hashes[m]=record['branch']
    print('Manifest SHA256',digest(PIN))
    print('Imported project modules',len(mods),dict(collections.Counter(hashes.values())))
    print('Files checked',len(audit),dict(collections.Counter(x[2] for x in audit)))
    print('Failures',len(failed))
    for row in failed[:14]: print(*row,sep=' | ')
    if failed: sys.exit(1)
    (E/'upstream.tsv').write_text(''.join('\t'.join(row)+'\n' for row in audit),encoding='utf-8')
    (E/'pin.sha256').write_text(digest(PIN)+'  verified5214.json\n',encoding='utf-8')

if __name__=='__main__': main()
