"""Make and recheck the portable finite evidence from this working directory."""
from pathlib import Path
import hashlib,sys,subprocess,tempfile,zipfile
D=Path(__file__).resolve().parent
base=D.parents[1]/"output"
files=[D/k for k in ("CheckEighteen.py","WidthResponses.txt","WidthSplice.json","WidthTie.json","Prime-Orb-Eighteen.tex","READ-EIGHTEEN.md")]
files.append(base/"pdf/Prime-Orb-Eighteen.pdf")
for s in ("Dictionary","Splice","Tie","Protocol","Stop","Adaptive","Batches","Collision"):
    for ext in (".log",".cpp" if s in ("Adaptive","Batches") else ".py"):
        files.append(D/("Width"+s+ext))
items={p.name:p.read_bytes() for p in files}
assert len(items)==23
items["SHA256SUMS"]="".join(hashlib.sha256(items[key]).hexdigest()+"  "+key+"\n" for key in sorted(items)).encode("ascii")
out=base/"prime-orb/Prime-Orb-Eighteen.zip"
with tempfile.TemporaryDirectory(dir=D/".obj",prefix="portable-eighteen-") as tmp:
    path=Path(tmp)/out.name
    with zipfile.ZipFile(path,"w",zipfile.ZIP_DEFLATED,compresslevel=9) as f:
        for key,value in sorted(items.items()):
            f.writestr(zipfile.ZipInfo(key,(2026,12,28,0,0,0)),value,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    dst=Path(tmp)/"portable"
    with zipfile.ZipFile(path,"r") as f:
        assert set(f.namelist())==set(items.keys()) and f.testzip() is None
        f.extractall(dst)
    subprocess.run([sys.executable,"-B","CheckEighteen.py"],cwd=dst,check=True)
    out.write_bytes(path.read_bytes())
    assert out.read_bytes()==path.read_bytes()
print(out.name,len(items),"files",out.stat().st_size,"bytes",hashlib.sha256(out.read_bytes()).hexdigest())
