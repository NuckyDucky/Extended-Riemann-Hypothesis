"""Reconstruct a private, qualified copy of the one-way reciprocity proof.
Regeneration is optional. The archive also contains the adapted Lean files."""
from pathlib import Path
import re, hashlib, json
D=Path(__file__).resolve().parent
R=D.parents[1]
V=R/'standalone-20261213/repo/vendor/openai-math/lean'
A=R/'work/grand-rh-publish/verification/liu-cylinder/research/aggregate-receiver'
B=R/'L37/day19/unified20/lib'
P=R/'L37/revision-work/verification/cylinder-channels/comparison/source/OrbitReciprocity.lean'
E=D/'classical'
E.mkdir(exist_ok=True)
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p):return p.read_text(encoding='utf-8-sig')
def apply(s,patch):
    chunks=re.split(r'^@@ [^\n]+@@[^\n]*\n',patch,flags=re.M)[1:]
    if not chunks: raise ValueError('No patch hunks')
    for h in chunks:
        old=''.join(x[1:] for x in h.splitlines(True) if x[0] in ' -')
        new=''.join(x[1:] for x in h.splitlines(True) if x[0] in ' +')
        if s.count(old)!=1:raise ValueError('Source mismatch at '+old[:90])
        s=s.replace(old,new,1)
    return s
def suffix(n):return n.replace('.','/')
def name(n):
    if n=='OrbitReciprocity':return 'ClassicReciprocity'
    return 'Classic'+n.removeprefix('OAI.NumberTheory.').removeprefix('Transcendence.').removeprefix('ExtendedRiemannHypothesis.').replace('.','')
pat=r'^(?:public )?import (?:all )?(\S+)'
src={}
deps={}
agenda=['OrbitReciprocity']
while agenda:
    n=agenda.pop()
    if n in src:continue
    p=P if n=='OrbitReciprocity' else V/(suffix(n)+'.lean')
    src[n]=p
    deps[n]=[i for i in re.findall(pat,read(p),flags=re.M) if i.startswith('OAI.') and not (B/(suffix(i)+'.olean')).exists()]
    agenda.extend(deps[n])
assert len(src)==45 and len(set(map(name,src)))==len(src)
inventory=[]
for n,p in sorted(src.items()):
    raw=read(p)
    diff=A/'build437/patch-diffs'/(n+'.diff')
    obj=apply(raw,read(diff)) if diff.is_file() else raw
    if n!='OrbitReciprocity':
        receipt=next((l for l in read(A/'BUILD437.md').splitlines() if l.startswith('| '+chr(96)+n+chr(96)+' |')),None)
        if receipt and sha(obj.encode('utf8'))[:16] not in receipt: raise ValueError('Prior digest differs for '+n)
    new=re.sub(pat,lambda m:m.group(0)[:-len(m[1])]+name(m[1]) if m[1] in src else m.group(0),obj,flags=re.M)
    hdr='/- Private Lean 4.37 adaptation of '+n+'.\n'
    if n!='OrbitReciprocity':hdr+='OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1. Apache 2.0. See classical/LICENSE.\n'
    hdr+='Private import names'+(' and the archived 4.37 proof repair' if diff.is_file() else '')+'. See classical/sources.tsv. -/\n'
    data=(hdr+new).encode('utf8')
    target=D/(name(n)+'.lean')
    if target.is_file():
        if target.read_bytes()!=data:raise ValueError('Private source already differs: '+name(n))
    else:target.write_bytes(data)
    inventory.append('\t'.join([name(n),str(p.relative_to(R)),sha(p.read_bytes()),str(diff.relative_to(R)) if diff.is_file() else '-',sha(diff.read_bytes()) if diff.is_file() else '-',sha(obj.encode('utf8')),sha(data)]))
(E/'sources.tsv').write_text('\n'.join(inventory)+'\n',encoding='utf8',newline='\n')
(E/'LICENSE').write_bytes((V/'LICENSE').read_bytes())
print('Sources',len(src),'including',sum('.diff' in l for l in inventory),'prior repairs.')

