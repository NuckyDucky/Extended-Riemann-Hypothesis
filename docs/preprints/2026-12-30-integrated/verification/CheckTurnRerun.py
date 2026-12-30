"""Compare the two independent sets of saved turn-weight replay outputs."""
from pathlib import Path
from hashlib import sha256
import re, zipfile

folder=Path(__file__).resolve().parent
def log(name):
    lines=(folder/name).read_text(encoding='utf8').splitlines()
    return [s.split(' ',1)[1] for s in lines if re.match(r'^\d{4}-\d{2}-\d{2}T\S+Z ',s)]
def check():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    old=folder/'prime-orb-turn-1.zip'
    new=folder/'turn-52768352383.zip'
    assert sha256(old.read_bytes()).hexdigest()=='180782c84c431e712d427778477294aa5147a6923540544413f11aad9de8f4ed'
    assert sha256(new.read_bytes()).hexdigest()=='2ecfaa55331dc22b698b15b4a1e15caf795bad6aad5622a55aabffd2fbc4c014'
    with zipfile.ZipFile(old)as a,zipfile.ZipFile(new)as b:
        assert sorted(a.namelist())==sorted(b.namelist())
        assert len(set(a.namelist()))==len(a.namelist())==1490
        for key in a.namelist():
            assert a.read(key)==b.read(key),key
        graph=sha256(b.read('work/orb-reinforce28/supported/graph.tsv')).hexdigest()
        assert graph=='5cfdbe6a6e7c88d19b83a8b1311ad19510d7b6961e7fec4d2d086f22e65a5710'
    previous=log('Actions-e9302fe59cc4.log')
    current=log('Actions-1c13bc0a3da8.log')
    assert previous[0]=='e9302fe59cc429c719a5aa699a7a772f7a049647'
    assert current[0]=='1c13bc0a3da89acfb49dd32ce41b1036abf89042'
    assert len(current)==63 and previous[1:]==current[1:]
    print('Both turn-weight archives match on 1,490 extracted files and all 62 selected output lines.')
    print('Project graph SHA-256',graph)
if __name__=='__main__':check()
