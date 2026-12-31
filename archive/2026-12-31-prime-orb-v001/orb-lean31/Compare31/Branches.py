"""Extract the exact definitions and original product proof for the isolated replay."""
from pathlib import Path
import hashlib,sys,re
C=Path(__file__).resolve().parent
B=C.parent
E=B.parents[1]/'L37/revision-work/stable-ports/lean/SuperZeta'
def pinned(p,h):
    raw=p.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==h,p
    return raw.decode('utf-8-sig').replace('\r\n','\n')
def between(s,a,b):return s[s.index(a):s.index(b,s.index(a))].strip()
def generate():
    h=pinned(E/'Hasse.lean','8a47e27f2fcd6f18a0d9bc6b38365260dfe65eb6ba716e33e6f956d8c28277f7')
    d=pinned(E/'FieldWeights.lean','940704e8427547604dc95d160fc09de1686fe9ad536bc74ec06661ab879311ce')
    f=pinned(B/'SixthResidue31/SixthResidue31.lean','5c6e96392546ef6aec968821dae2c08b36b03e54de95aa84bc05367d2eb904d6')
    a=between(h,'def quartic ','def coverK ')
    b=between(d,'def branch ','theorem branch_discriminant')
    c=between(d,'theorem conjugate_legendre_product ','section Conductor')
    base=("namespace SuperZeta.Hasse\n"+a+"\nend SuperZeta.Hasse\nnamespace SuperZeta.FieldWeights\n"+b+"\n\n"+c+"\nend SuperZeta.FieldWeights\n")
    g=pinned(B/'InertChar31/InertChar31.lean','f6f35a05a294bfd301df292090cac379c5fdb443953b3e6ed262d0d41b320d35')
    lift_hash='567f5e54e71e1a7f608365349faf625ad2413873940c0f8be6ce6f77eccfbb20'
    src="import Mathlib.NumberTheory.LegendreSymbol.Basic\n"+g+'\n'+f.strip()+'\nend\n\n'+base+'\n'+(C/'Branch.lean.in').read_text('utf-8').strip()+'\n'
    if '--join' in sys.argv:
        l=pinned(B/'QuarticLift31/QuarticLift31.lean',lift_hash)
        assert a in l
        src+="\nsection\nattribute [local instance 3000] ZMod.decidableEq\n"+l.replace(a,'')+"\nend\n"
    head={}
    for name in re.findall(r'^import .+$',src,re.M):head[name.strip()]=None
    src=('\n'.join(head)+'\n\n'+re.sub(r'^import .+$','',src,flags=re.M).strip()+'\n').encode('utf-8')
    dest=C/('LocalQuartic31.lean' if '--join' in sys.argv else 'Branch31.lean')
    if '--write' in sys.argv:
        if dest.exists() and dest.stat().st_nlink!=1:raise RuntimeError(dest)
        dest.write_bytes(src)
    assert dest.read_bytes()==src
    print(dest.name,hashlib.sha256(src).hexdigest())
if __name__=='__main__':generate()
