"""Verify the exact source adaptation of Theorem 2.1. Offline. No compilation."""
from pathlib import Path
import json, hashlib, re

root = Path(__file__).resolve().parent
def read(path):
    return (root/path).read_text(encoding="utf-8")
def load(path):
    return json.loads(read(path))

def check():
    data = load('Upstream.json')
    manifest = load('Sources.json')
    origin = load('Origin.json')
    assert manifest['commit'] == origin['commit'] == 'e1f0405f50f71fe1b4ae419440ca6bba956c4dd1'
    assert len(manifest['order']) == len(data) == 24
    assert [r['file'] for r in manifest['order']] == [r['file'] for r in origin['order']]
    imported, seen, components = {}, set(), []
    for entry in manifest['order']:
        path = entry['file']
        assert path == entry['module'].replace('.', '/')+'.lean'
        src = data[path]['source']
        buf = src.encode()
        obj = hashlib.sha1(('blob %d\0'%len(buf)).encode()+buf).hexdigest()
        assert obj == data[path]['git_blob'] == entry['blob'], path
        assert hashlib.sha256(buf).hexdigest() == entry['sha256'], path
        assert len(src.splitlines()) == entry['lines']
        internal = []
        def use(match):
            name = match.group(1)
            if name.startswith("Mathlib."):
                imported[name] = None
            else:
                assert name in seen, (path,name)
                internal.append(name)
            return ""
        assert src.startswith('module\n')
        clean = re.sub(r'^(?:public )?import (\S+)\s*$',use,src[7:],flags=re.M)
        assert sorted(internal) == sorted(entry['imports']), path
        assert clean.count('@[expose] public section') == 1
        clean = clean.replace('@[expose] public section','section')
        components.append('-- Adapted from '+path+'\n'+clean.strip()+'\n\nend\n')
        seen.add(entry['module'])
    body = '\n'.join('import '+m for m in imported)+'\n\n'+'\n'.join(components)
    body += '\n#print axioms Matveev.Baker.baker\n'
    candidate = read('PrimeBaker30.lean')
    assert candidate.startswith('/-\n') and '-/\n' in candidate
    assert candidate.split('-/\n',1)[1] == body
    assert manifest['commit'] in candidate.split('-/\n',1)[0]
    record = load('PrimeBaker30A.log.json')
    assert record['exit_code'] == 0 and record['checked'] is True
    for path, key in [('PrimeBaker30.lean','sha256'),('PrimeBaker30A.log','log_sha256')]:
        digest = hashlib.sha256((root/path).read_bytes()).hexdigest()
        assert digest == record[key] and digest == {'sha256':'43724d801aa6dca96bbe8a08ae2956365c4f57dbe39f4e8bec518c29e4981b4c',
               'log_sha256':'191da878868006d14794ac93f94283a49ffe1d515e322823a9019cefb873d8ed'}[key]
    print(f'{len(seen)} upstream source blobs verified. {len(imported)} Mathlib imports. All proof bodies match.')
    print('Source, log, successful check and declaration pinned. Use LocalChecks.py for module object checks.')
if __name__ == "__main__":
    check()
