"""Assemble the proof sources, papers and receipts. No private compiler outputs.
Use --verify only on this trusted research package. It runs the included audits."""
from pathlib import Path, PurePosixPath
from zipfile import ZipFile, ZIP_DEFLATED
import hashlib, sys, tempfile, subprocess, re, argparse
from urllib.parse import unquote

PREFIX='Prime-Orb-Sharp/'
MANIFEST='SHARP-SHA256.txt'
D=Path(__file__).resolve().parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def check(ok,*items):
    if not ok: raise ValueError(' '.join(map(str,items)))
def listed(root,name):
    result={}
    for line in (root/name).read_text(encoding='utf-8-sig').splitlines():
        value,rel=line.split('  ',1)
        parts=PurePosixPath(rel).parts
        check(not rel.startswith('/') and '..' not in parts and '\\' not in rel and ':' not in rel,'unsafe',rel)
        check(rel not in result and (root/rel).is_file() and digest(root/rel)==value,'digest',rel)
        result[rel]=value
    return set(result)
def validate(root):
    full=listed(root,MANIFEST)
    def inventory():
        return {p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and p.name!=MANIFEST}
    check(full==inventory(),'unexpected inventory',sorted(full^inventory())[:8])
    base=listed(root,'SHA256.txt')
    check(len(base)==324 and base<=full,'baseline digest count')
    for name in ['Audit','SharpAudit','RateAudit','CrossAudit']:
        run=subprocess.run([sys.executable,'-B','-X','utf8',name+'.py'],cwd=root,
                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        check(run.returncode==0 and run.stdout.rstrip().endswith('PASS'),name,run.stdout[-850:])
        print(name,'PASS')
    check(listed(root,MANIFEST)==full and full==inventory(),'post audit changes')
    return len(full)
def assemble():
    files=listed(D,'SHA256.txt') | {'SHA256.txt'}
    files.update('READ-SHARP.md Prime-Orb-Sharp.tex Prime-Orb-Sharp.pdf SharpArchive.py CrossAudit.py CrossAudit.log ClassicPrep.py ClassicBuild.py classical/LICENSE classical/sources.tsv engine/SharpAudit.engine.txt engine/SharpAll.engine.txt'.split())
    for level,n in [('Sharp',147),('Rate',242)]:
        e=level.lower()
        for ext in ['Check.ps1','Audit.py','Audit.log','Portable.log','Pins.py','Pins.log']:
            files.add(level+ext)
        for suffix in ['Audit.log','Portable.log']:
            check((D/(level+suffix)).read_text(encoding='utf-8-sig').strip().endswith('PASS'),level,suffix)
        check((D/(level+'Pins.log')).read_text(encoding='utf-8-sig').strip().endswith('Failures 0'),level)
        local=[s.split('\t')[0] for s in (D/e/'modules.tsv').read_text(encoding='utf-8-sig').splitlines() if s.split('\t')[1]=='true']
        check(len(local)==n,level,'inventory')
        for m in [*local,'Replay'+level]:
            files.update([m+'.lean',m+'.log',e+'/receipts/'+m+'.json'])
        files.update(e+'/'+v for v in 'modules.tsv graph.tsv upstream.tsv closures.tsv axioms.tsv repeats.tsv pin.sha256 origins.tsv external.txt'.split())
    links=external=0
    for name in sorted(files):
        check((D/name).is_file(),'missing',name)
        if not name.endswith('.md'): continue
        for link in re.findall(r'\]\(([^)\n]+)\)',(D/name).read_text(encoding='utf-8-sig')):
            if link.startswith(('https:','#')):continue
            ref=unquote(link.partition('#')[0]).removeprefix('./').rstrip('/')
            if ref==MANIFEST:
                links+=1
                continue  # The manifest is produced below and checked after extraction.
            if ref.startswith('../'): external+=1
            else:
                check(ref in files,'unpackaged link',name,ref)
                links+=1
            check((D/ref).exists(),'local link target',name,ref)
    print('Markdown links checked',links,'internal and',external,'workspace references')
    (D/MANIFEST).write_text(''.join(digest(D/x)+'  '+x+'\n' for x in sorted(files)),encoding='utf-8',newline='\n')
    out=D.parent.parent/'output'/'prime-orb'
    out.mkdir(parents=True,exist_ok=True)
    arc=out/'Prime-Orb-Sharp.zip'
    with ZipFile(arc,'w',compression=ZIP_DEFLATED,compresslevel=7) as z:
        for rel in sorted(files|{MANIFEST}):
            z.write(D/rel,PREFIX+rel)
    return arc
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verify',type=Path)
    opt=cli.parse_args()
    archive=opt.verify.resolve(strict=True) if opt.verify else assemble()
    with tempfile.TemporaryDirectory(prefix='orb-sharp-') as where:
        with ZipFile(archive) as z:
            names=z.namelist()
            check(len(names)==len(set(s.casefold() for s in names)),'repeated paths')
            for f in names:
                check(f.startswith(PREFIX) and '..' not in f.split('/') and '\\' not in f and ':' not in f,'unsafe',f)
            check(z.testzip() is None,'corrupt archive')
            z.extractall(where)
        count=validate(Path(where)/PREFIX)
    print('Fresh extraction verified',count,'digests plus manifest')
    print(archive,archive.stat().st_size,'bytes')
    print('SHA256',digest(archive))

if __name__=='__main__':main()
