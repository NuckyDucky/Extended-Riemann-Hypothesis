"""Run from repo root with lake env python verification/dottie-returns/verify.py --fresh."""
import argparse,os,subprocess,sys,tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
MODULES=['ReturnClocks','Capture','Spire','Detached','Bounds','Geometry','Phase','Classes','QuaternionPaint','Sample','Audit']

def main():
    cmd=argparse.ArgumentParser()
    cmd.add_argument('--fresh',action='store_true')
    args=cmd.parse_args()
    subprocess.run([sys.executable,str(HERE/'audit.py')],check=True)
    prefix=Path(subprocess.check_output(['lean','--print-prefix'],text=True,cwd=ROOT).strip())
    version=subprocess.check_output(['lean','--version'],text=True,cwd=ROOT).strip()
    if '4.35.0' not in version:raise RuntimeError(version)
    print(version,flush=True)
    with tempfile.TemporaryDirectory(prefix='spire-check-') as dest:
        tmp=Path(dest)
        (tmp/'SuperZeta').mkdir()
        paths=[str(tmp)]+[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(paths))
        def run(source,base,output):
            print('Compiling',source.name,flush=True)
            result=subprocess.run([str(prefix/'bin'/'lean'),'-j4','-DwarningAsError=true','-R',str(base),
                                   '-o',str(output),str(source)],env=env,cwd=ROOT,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=result.stdout.decode('utf8')
            if log: print(log.strip(),flush=True)
            result.check_returncode()
            return log
        run(ROOT/'lean/SuperZeta/Reciprocal.lean',ROOT/'lean',tmp/'SuperZeta/Reciprocal.olean')
        for mod in MODULES:
            log=run(HERE/(mod+'.lean'),HERE,tmp/(mod+'.olean'))
        if log.splitlines()!=(HERE/'axioms.txt').read_text('utf8').splitlines():
            raise RuntimeError('Unexpected axiom report')
        if args.fresh:
            subprocess.run([str(prefix/'bin'/'leanchecker'),'--fresh','--verbose','Audit'],
                           env=env,cwd=tmp,check=True)
            print('PASS fresh kernel replay of Audit including imports')
        print('PASS clean Lean build and axiom comparison')

if __name__=='__main__':main()
