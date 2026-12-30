"""Check the single paper from a repository checkout. Python 3.11 or later."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2] if len(HERE.parents) >= 3 else None
PAPER = 'ThePrimeOrb'
BUNDLE = PAPER+'-Complete.zip'

def require(ok, why):
    if not ok:
        raise ValueError(why)

def verify(root):
    files = set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        path = (root/name).resolve()
        require(path.is_relative_to(root.resolve()) and name not in files, name)
        require(sha256(path.read_bytes()).hexdigest()==digest, 'Changed file: '+name)
        files.add(name)
    print('Verified',len(files),'file digests in',root.name,flush=True)
    return files

def unpack(dest):
    local = verify(HERE)
    with ZipFile(HERE/BUNDLE) as z:
        names=z.namelist()
        require(len(set(k.lower() for k in names))==len(names) and z.testzip() is None,'Package integrity')
        for k in names:
            require((dest/k).resolve().is_relative_to(dest.resolve()) and ':' not in k and '\\' not in k,k)
        z.extractall(dest)
    inside = verify(dest)
    require(inside | {'SHA256SUMS'} == set(names),'Unlisted archive member')
    for k in sorted(local):
        if k == BUNDLE or k in ('README.md','Check.py','.gitattributes'):
            continue
        source = 'pdf/'+k if k == PAPER+'.pdf' else k
        require(source in inside and (HERE/k).read_bytes()==(dest/source).read_bytes(),'Checkout differs: '+k)
    with ZipFile(HERE/(PAPER+'-Source.zip')) as z:
        expected = {p.relative_to(HERE/'source').as_posix() for p in (HERE/'source').rglob('*')
                    if p.is_file() and p.suffix in ('.tex','.pdf') and 'checks' not in p.relative_to(HERE).parts}
        require(len(expected)==len(z.namelist())==63 and set(z.namelist())==expected, 'TeX inventory')
        require(all(z.read(k)==(HERE/'source'/k).read_bytes() for k in expected),'TeX upload differs')
    comparisons = dest/'verification'/'comparisons'
    if REPO and (REPO/'docs/preprints/2026-12-28/CheckReplay.py').is_file():
        for p in comparisons.glob('*.zip'):
            require(p.read_bytes()==(HERE/'verification/comparisons'/p.name).read_bytes(),p.name)
    print('The distributed paper, source ZIP and public files match the complete archive.',flush=True)

def run(root, filename, *options):
    subprocess.run([sys.executable,'-B','-X','utf8',str(root/filename),*options],cwd=root,check=True)

def main():
    if sys.version_info < (3,11) or not __debug__:
        raise SystemExit('Use Python 3.11 or later with assertions enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--only-hashes',action='store_true',help='Check both file inventories and the source ZIP only.')
    ap.add_argument('--receipts',action='store_true',help='Check the hosted Lean archive without additional computations.')
    ap.add_argument('--full',action='store_true',help='Run all 22 main calculations, including the two large prime lists.')
    ap.add_argument('--earlier',action='store_true',help='Run the ten earlier checks, including symbolic computations.')
    ap.add_argument('--history',action='store_true',help='Check the three historical comparison graphs and Phase II.')
    ap.add_argument('--pages',action='store_true',help='Run the reference pixel and link comparisons for all editions.')
    ap.add_argument('--all',action='store_true',help='Run every check above except the machine-specific PDF comparison.')
    opt=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='Orb-') as tmp:
        root=Path(tmp).resolve()
        unpack(root)
        if opt.only_hashes:
            return
        run(root,'verification/CheckReplay.py')
        if opt.all or opt.full:
            run(root,'Reproduce.py','--full')
        elif not (opt.earlier or opt.history or opt.pages or opt.receipts):
            run(root,'Reproduce.py')
        if opt.all or opt.earlier:
            run(root,'CheckEarlier.py')
        if opt.all or opt.history:
            if not REPO:raise RuntimeError('The history check needs a repository checkout.')
            run(root,'verification/CheckHistory.py','--repo',str(REPO))
        if opt.pages:
            run(root,'CheckPages.py')
            run(root,'CheckEditions.py')

if __name__=='__main__':
    main()
