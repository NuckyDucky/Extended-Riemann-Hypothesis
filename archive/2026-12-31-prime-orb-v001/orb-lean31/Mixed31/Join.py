"""Build single-source checks from immutable pins without importing anonymous outputs."""
from pathlib import Path
from hashlib import sha256
import sys,re,json
B=Path(__file__).resolve().parent
R=B.parent
sources={'Mixed31':{
'../hex-quat31/SpinGrid31.lean':'52dc9103fde3bc81ca48370518ebe913fb062b72fe763a44acd5361ecf086849',
'ClockRadius31/ClockRadius31.lean':'3b147426b3bf3a26552fdd14b91b425e8f508f55f8cb9d2f3b0a4c8aee17e4cd',
'PowerGap31/PowerGap31.lean':'678323e81847b08feA93c5623e28a9e8cfb7adf52c836e8ab9d8a98663adedaf',
'Mixed31/Mixed.lean.in':None}}
sources["FejerBound31"]={
'FejerKernel31/FejerKernel31.lean':'de3f174f70695bc0dcefe4f77d917024ae628592a4cd5f758e4b492c3a55aa0d',
'FejerRow31/FejerRow31.lean':'564c434ac4c5b23aef50d0189f9ac2944c85fe08eef435a8ed66015773b8f1ba',
'FejerPair31/FejerPair31.lean':'cbc58eafd87d867ab6e371d90935f069822a8084cfcdded6025c511be667fc5a',
'Mixed31/Frame.lean.in':None}
sources["Signed31"]={
'Mixed31/FejerBound31.lean':'c3c59fc016b6980ed4d5c32750e3145fcb1ca890f3a94c4a5e3d87267308019c',
'Mixed31/Signed.lean.in':None}
sources["Cheb31"]={
'ChebSize31/ChebSize31.lean':'ad37570b33619ed64978f67d64121b353635ce8e687952e77afed558d81e15c0',
'ChebModes31/ChebModes31.lean':'fa15649097d2d52becd656bd52b2840dcf1a7aa4005c37c7609ff9eee4a49f2f',
'Mixed31/Cheb.lean.in':None}
sources["PrimeTest31"]={
'Mixed31/Signed31.lean':'b7bc6eed131c83b9ec826c6a2050a3a7dc6cea54a53f0e250f2f6e6c4c82db46',
'PrimeGap31/PrimeGap31.lean':'18802642e8aea88c6cd273a387b1a2e3fbca56f48d8c3cbbaa41fa043fd7c386',
'Mixed31/PrimeTest.lean.in':None}
sources["Cone31"]={
'ConeArc31/ConeArc31.lean':'61f7a9b8771908068868df2094970eb04de29e0ee0dbee3657f439e0165529d5',
'Mixed31/Cone.lean.in':None}
sources["Quartets31"]={
'Mixed31/Mixed31.lean':'1f4bd9453c8f31ff278eb4e0e2c6914f1af450f3470094c3d14cd5e2db3fac4e',
'Mixed31/Signed31.lean':'b7bc6eed131c83b9ec826c6a2050a3a7dc6cea54a53f0e250f2f6e6c4c82db46',
'FejerSpacing31/FejerSpacing31.lean':'6f3d149a9d7fd221c37379deffe06d4424208a19877c8a1644da07a0e9a94345',
'Mixed31/Cone31.lean':'e64ddf7089aa4b2718de938d00a19d4879a3e2a17f6960c12e3a2a8d76cb9a9a',
'Mixed31/Quartets.lean.in':None}
sources["Half31"]={
'HalfPair31/HalfPair31.lean':'3917abd2e25d4537f4fbc32edfafadae3d4318aa1385d7ba49f5c96f1bd106b5',
'HalfKernel31/HalfKernel31.lean':'034a70b84c5e50e3b613570097f073c3d8b716dab22d345a9e961d8feceba260',
'Mixed31/Half.lean.in':None}
def make(name):
    headers={}
    body=[]
    for f,sha in sources[name].items():
        data=(R/f).read_bytes()
        if sha and sha.lower()!=sha256(data).hexdigest():raise ValueError((f,sha256(data).hexdigest()))
        s=data.decode('utf-8-sig').replace('\r\n','\n')
        for x in re.findall('^import .+$',s,re.M): headers[x.strip()]=None
        s=re.sub('^import .+$','',s,flags=re.M).strip()
        if f.endswith('/FejerPair31.lean'):
            dupl=s[s.index("def D (L"):s.index("def S (N")].strip()
            assert dupl in body[0]
            s=s.replace(dupl,"")
        if f.endswith('/ChebModes31.lean'):
            dupl=s[s.index("def mean (N"):s.index("lemma expand")].strip()
            assert dupl in body[0]
            s=s.replace(dupl,"")
        if f.endswith('/PrimeGap31.lean'):
            dupl=s[s.index("def Spaced "):s.index("end PrimeOrb.Fejer31")].strip()
            assert dupl in body[0]
            s=s.replace(dupl,"")
        if f.endswith('/SpinGrid31.lean'): s+='\nend'
        body.append('/- '+f+' -/\n'+s)
    dst=B/(name+'.lean')
    out=('\n'.join(headers)+'\n\n'+'\n\n'.join(body)+'\n').encode('utf-8')
    if '--write' in sys.argv:
        if dst.exists() and dst.stat().st_nlink!=1: raise ValueError(dst)
        dst.write_bytes(out)
    assert dst.read_bytes()==out
    print(name,sha256(out).hexdigest())
if __name__=='__main__':make(sys.argv[1])
