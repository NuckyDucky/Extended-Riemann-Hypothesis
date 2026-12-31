"""Join exact checked inputs in one fresh source. No imports from unchecked work."""
from pathlib import Path
from hashlib import sha256
import re,sys
here=Path(__file__).resolve().parent
base=here.parent
inputs={'Ramified31/TurnRam31.lean':'528e64ee231a851ab8f4138fe24919a95b911be0dd3b33766e2ba3989b5e8736',
        'RootSquare31/RootSquare31.lean':'f1cbb7e4a76afa61e43ee6797934af81bd6090aabdb0811e6b16c6d0c54a233b'}
def build(name,files):
    lines={}
    blocks=[]
    for path,expected in files.items():
        raw=(base/path).read_bytes()
        if expected and sha256(raw).hexdigest()!=expected: raise ValueError(path)
        src=raw.decode('utf-8-sig').replace('\r\n','\n').strip()
        for dep in re.findall(r'^import .+$',src,re.M):
            lines[dep]=None
        src=re.sub('^import .+$','',src,flags=re.M).strip()
        if path.startswith('RootSquare31/'):
            src='section\nattribute [local instance 3000] ZMod.decidableEq\n'+src+'\nend\nend'
        blocks.append('/- '+path+' -/\n'+src)
    data=('\n'.join(lines)+'\n\n'+'\n\n'.join(blocks)+'\n').encode()
    target=here/(name+'.lean')
    if '--write' in sys.argv:
        if target.exists() and target.stat().st_nlink!=1: raise ValueError(target)
        target.write_bytes(data)
    assert data==target.read_bytes()
    print(target.name,sha256(data).hexdigest())
if __name__=='__main__':
    build('OrbFourth31',{**inputs,'Turn31/Fourth.lean.in':None})
