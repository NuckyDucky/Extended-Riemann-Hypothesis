"""Check the continuous edition of The Prime Orb from a repository checkout. Python 3.11 or later."""
import argparse
import os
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
                    if p.is_file() and p.suffix in ('.tex','.pdf','.png') and 'checks' not in p.relative_to(HERE).parts}
        require(len(expected)==len(z.namelist())==66 and set(z.namelist())==expected, 'TeX inventory')
        require(all(z.read(k)==(HERE/'source'/k).read_bytes() for k in expected),'TeX upload differs')
    comparisons = dest/'verification'/'comparisons'
    if REPO and (REPO/'docs/preprints/2026-12-28/CheckReplay.py').is_file():
        for p in comparisons.glob('*.zip'):
            require(p.read_bytes()==(HERE/'verification/comparisons'/p.name).read_bytes(),p.name)
    def ranges(path):
        return [s.replace('(pdf/ThePrimeOrb.pdf#page=','(ThePrimeOrb.pdf#page=')
                for s in path.read_text(encoding='utf8').splitlines() if 'ThePrimeOrb.pdf#page=' in s]
    a,b=ranges(HERE/'README.md'),ranges(dest/'Coverage.md')
    require(a==b and len(a)==93,'Published concordance differs from the archived guide')
    run(dest,'CheckPaper.py')
    run(dest,'CheckRefs.py')
    print('The distributed paper, source ZIP and public files match the complete archive.',flush=True)

def run(root, filename, *options):
    subprocess.run([sys.executable,'-B','-X','utf8',str(root/filename),*options],cwd=root,check=True)

def main():
    if sys.version_info < (3,11) or not __debug__:
        raise SystemExit('Use Python 3.11 or later with assertions enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--only-hashes',action='store_true',help='Check both inventories, the source ZIP, concordance and research records.')
    ap.add_argument('--receipts',action='store_true',help='Check the hosted Lean archive without additional computations.')
    ap.add_argument('--repo',type=Path,default=REPO,help='Repository for the historical proof checks.')
    ap.add_argument('--part-iv-python',type=Path,help='Separate Python with requirements-PartIV.txt, required for --all.')
    ap.add_argument('--cylinder',action='store_true',help='Regenerate all earlier Part IV calculations.')
    ap.add_argument('--portable',action='store_true',help='Build the article with a local TeX installation and check its structure.')
    ap.add_argument('--pdf',action='store_true',help='Check all printed pages and links without compiling TeX.')
    ap.add_argument('--full',action='store_true',help='Run all 22 main calculations, including the two large prime lists.')
    ap.add_argument('--earlier',action='store_true',help='Run the ten earlier checks, including symbolic computations.')
    ap.add_argument('--history',action='store_true',help='Check the three historical comparison graphs and Phase II.')
    ap.add_argument('--pages',action='store_true',help='Run the reference pixel and link comparisons for all editions.')
    ap.add_argument('--all',action='store_true',help='Run the calculations, historical comparisons and PDF inspection without compiling TeX.')
    opt=ap.parse_args()
    if opt.all and not opt.part_iv_python:
        ap.error('Pass --part-iv-python with the path to the separate interpreter for Part IV.')
    if opt.part_iv_python:
        iv=opt.part_iv_python.absolute()
        if not iv.is_file():ap.error('Separate interpreter not found: '+str(iv))
    else:iv=sys.executable
    # Preserve long file names from the proof archive even when a Windows
    # sandbox has assigned a deep TEMP directory.
    folder=str(Path(tempfile.gettempdir()).resolve())
    if os.name=='nt' and len(folder)>90 and not folder.startswith('\\\\?\\'):
        folder=('\\\\?\\UNC\\'+folder[2:]) if folder.startswith('\\\\') else ('\\\\?\\'+folder)
    with tempfile.TemporaryDirectory(prefix='Orb-',dir=folder) as tmp:
        root=Path(tmp).resolve()
        unpack(root)
        if opt.only_hashes:
            return
        run(root,'verification/CheckReplay.py')
        run(root,'verification/CheckTurnRerun.py')
        extra=['--repo',str(opt.repo.resolve())] if (opt.all or opt.history) and opt.repo else []
        run(root,'verification/CheckCylinderReplay.py',*extra)
        run(root,'Integrated.py')
        if opt.all or opt.full:
            run(root,'Reproduce.py','--full')
        elif not (opt.earlier or opt.history or opt.pages or opt.receipts or opt.portable or opt.cylinder or opt.pdf):
            run(root,'Reproduce.py')
        if opt.all or opt.earlier:
            run(root,'CheckEarlier.py')
        if opt.all or opt.cylinder:
            subprocess.run([str(iv),'-B','-X','utf8',str(root/'CheckCylinder.py')],cwd=root,check=True)
        if opt.all or opt.history:
            if not opt.repo:raise RuntimeError('The history check needs a repository checkout.')
            run(root,'verification/CheckHistory.py','--repo',str(opt.repo.resolve()))
        if opt.pages:
            run(root,'CheckPages.py','--rebuild')
            run(root,'CheckEditions.py')
        elif opt.portable:
            run(root,'CheckPages.py','--portable')
        elif opt.pdf or opt.all:
            run(root,'CheckPages.py')

if __name__=='__main__':
    main()
