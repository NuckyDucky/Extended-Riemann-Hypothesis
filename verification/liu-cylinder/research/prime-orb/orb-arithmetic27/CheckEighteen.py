"""Rebuild and check the finite Prime Orb evidence. Python 3.10+, C++20.

Full check: python -B CheckEighteen.py
Python-only: python -B CheckEighteen.py --python-only
Only the full check executes both exhaustive 2^27 searches.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def verify():
    file = HERE / "SHA256SUMS"
    require(file.is_file(), "unpack the complete Eighteen package first")
    seen=set()
    for line in file.read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ",1)
        require(name not in seen and name==Path(name).name and name not in (".",".."),"manifest path")
        seen.add(name)
        p=HERE/name
        require(p.is_file() and not p.is_symlink(), "invalid file "+name)
        require(hashlib.sha256(p.read_bytes()).hexdigest()==digest,"hash mismatch "+name)
    required={"CheckEighteen.py","WidthResponses.txt","WidthTie.json","WidthSplice.json"}
    for name in ("Adaptive","Batches","Protocol","Tie","Collision","Dictionary","Splice","Stop"):
        required.add("Width"+name+(".cpp" if name in ("Adaptive","Batches") else ".py"))
        required.add("Width"+name+".log")
    require(required<=seen,"incomplete manifest")
    print("Verified",len(seen),"files against the enclosed SHA256SUMS",flush=True)


def compiler():
    env=os.environ.copy()
    for name in ("cl.exe","g++","clang++"):
        exe=shutil.which(name)
        if exe:
            return exe,name=="cl.exe",env
    if os.name=="nt":
        locate=Path(env["PROGRAMFILES(X86)"])/"Microsoft Visual Studio/Installer/vswhere.exe"
        if locate.is_file():
            result=subprocess.check_output([locate,"-latest","-products","*","-requires",
                "Microsoft.VisualStudio.Component.VC.Tools.x86.x64","-property","installationPath",
                "-utf8"],encoding="utf-8-sig").strip()
            bat=Path(result)/"VC/Auxiliary/Build/vcvars64.bat"
            if result and bat.is_file() and bat.is_absolute() and '"' not in str(bat):
                env["ORBCOMPILER"]=str(bat)
                init='call "%ORBCOMPILER%" >nul && set'
                out=subprocess.check_output(f'"{env["COMSPEC"]}" /d /u /c {init}',env=env,encoding="utf-16-le")
                for line in out.splitlines():
                    k,sep,v=line.partition("=")
                    if sep and k:
                        env[k.upper()]=v
                exe=shutil.which("cl.exe",path=env["PATH"])
                if exe:
                    return exe,True,env
    raise RuntimeError("Use a C++20 developer shell with cl, g++ or clang++ on PATH")


def build(tmp,stem,cfg):
    exe,ms,env=cfg
    src=HERE/(stem+".cpp")
    target=tmp/(stem+(".exe" if os.name=="nt" else ""))
    if ms:
        cmd=[exe,"/nologo","/W4","/std:c++20","/EHsc","/O2","/Fe"+str(target),str(src)]
    else:
        cmd=[exe,"-O3","-std=c++20","-Wall","-Wextra",str(src),"-o",str(target)]
    subprocess.run(cmd,env=env,check=True,cwd=tmp)
    return target


def lines(s):
    return [x.rstrip() for x in s.splitlines()]


def replay(name,cmd,data=None,python_only=False):
    print("Checking",name,flush=True)
    p=subprocess.run(cmd,input=data,capture_output=True,cwd=HERE)
    if p.returncode!=0:
        sys.stderr.write(p.stderr.decode("utf8",errors="replace"))
        raise RuntimeError("program failed "+name)
    actual=lines(p.stdout.decode("utf8"))
    expected=lines((HERE/(name+".log")).read_text(encoding="utf-8-sig"))
    if name=="WidthProtocol" and python_only:
        expected=[s for s in expected if "C++ and Python" not in s]
    require(expected and expected[-1].startswith("PASS"),"empty receipt")
    if actual!=expected:
        for i,(x,y) in enumerate(zip(actual,expected),1):
            require(x==y,f"{name} line {i} differs, got {x!r} expected {y!r}")
        raise RuntimeError("line count mismatch "+name)
    print(" ",len(actual),"lines match",actual[-1],flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--python-only",action="store_true")
    opt=p.parse_args()
    require(__debug__,"enable Python assertions")
    verify()
    with TemporaryDirectory(prefix="prime-orb-") as tmp:
        folder=Path(tmp)
        extra=[]
        if not opt.python_only:
            cfg=compiler()
            print("Compiler",cfg[0],flush=True)
            a=build(folder,"WidthAdaptive",cfg)
            b=build(folder,"WidthBatches",cfg)
            extra=["--compare",str(a)]
        for stem in ("Dictionary","Splice","Protocol","Tie","Collision","Stop"):
            name="Width"+stem
            cmd=[sys.executable,"-B","-X","utf8",str(HERE/(name+".py"))]
            replay(name,cmd+(extra if stem=="Protocol" else []),python_only=opt.python_only)
        if opt.python_only:
            print("PASS Python checks only. Exhaustive C++ proofs skipped.")
            return
        replay("WidthAdaptive",[a])
        replay("WidthBatches",[b],(HERE/"WidthResponses.txt").read_bytes())
        print("PASS all finite checks and both exhaustive searches. No Lean replay requested.")


if __name__=="__main__":
    main()
