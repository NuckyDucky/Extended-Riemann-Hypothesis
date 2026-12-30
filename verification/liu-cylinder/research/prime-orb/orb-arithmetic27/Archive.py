"""Build a portable, source-only certificate. Keep private objects out of it."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import hashlib, os, sys, tempfile, subprocess, re, argparse
from urllib.parse import unquote

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def validate(root):
    subprocess.run([sys.executable,'-B','-X','utf8','Audit.py'],cwd=root,check=True,
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    files = {}
    for ln in (root/'SHA256.txt').read_text(encoding='utf-8').splitlines():
        value, rel = ln.split('  ',1)
        path=root/rel
        assert rel not in files and path.is_file() and digest(path)==value, rel
        files[rel]=value
    assert set(files)=={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and p.name!='SHA256.txt'}
    return len(files)

def main():
    args=argparse.ArgumentParser()
    args.add_argument('--verify',type=Path)
    opt=args.parse_args()
    d=Path(__file__).resolve().parent
    if opt.verify:
        archive=opt.verify.resolve(strict=True)
    else:
        assert (d/'Audit.log').read_text(encoding='utf-8').strip().endswith('PASS')
        roots=[r.split('\t')[0] for r in (d/'evidence/modules.tsv').read_text(encoding='utf-8').splitlines() if r.split('\t')[1]=='true']
        files=set('README.md Report.md Points.md Sharp.md Sources.md LICENSE Build.ps1 Check.ps1 Audit.py Pins.py Archive.py Prime-Orb-Arithmetic.pdf Prime-Orb-Arithmetic.tex Audit.log Portable.log returns.tsv'.split())
        for m in [*roots,'Replay']:
            files.update([m+'.lean',m+'.log','evidence/receipts/'+m+'.json'])
        files.update('evidence/'+x for x in 'modules.tsv graph.tsv upstream.tsv closures.tsv axioms.tsv repeats.tsv pin.sha256 origins.tsv'.split())
        marked=external=0
        for name in sorted(files):
            assert (d/name).is_file(),name
            if name.endswith('.md'):
                for link in re.findall(r'\]\(([^)\n]+)\)',(d/name).read_text(encoding='utf-8')):
                    if link.startswith(('https:','#')): continue
                    ref=unquote(link.partition('#')[0]).removeprefix('./').rstrip('/')
                    if ref.startswith('../'):external+=1
                    else:
                        assert ref in files,(name,ref)
                        marked+=1
                    assert (d/ref).exists(),(name,ref)
        print('Markdown links verified in the workspace',marked,'internal and',external,'workspace references')
        sums=''.join(digest(d/rel)+'  '+rel+'\n' for rel in sorted(files))
        (d/'SHA256.txt').write_text(sums,encoding='utf-8',newline='\n')
        out=d.parent.parent/'output'/'prime-orb'
        out.mkdir(parents=True,exist_ok=True)
        archive=out/'Prime-Orb-Arithmetic.zip'
        with ZipFile(archive,'w',compression=ZIP_DEFLATED,compresslevel=7) as z:
            for rel in sorted(files|{'SHA256.txt'}):
                z.write(d/rel,'Prime-Orb-Arithmetic/'+rel)
    with tempfile.TemporaryDirectory(prefix='orb-proof-') as where:
        with ZipFile(archive) as z:
            for f in z.namelist():
                assert f.startswith('Prime-Orb-Arithmetic/') and '..' not in f.split('/') and '\\' not in f and ':' not in f
            assert z.testzip() is None
            z.extractall(where)
        count=validate(Path(where)/'Prime-Orb-Arithmetic')
    print('Archive checked from a fresh extraction',count,'digests plus manifest')
    print(archive,archive.stat().st_size,'bytes')
    print('SHA256',digest(archive))

if __name__=='__main__':main()
