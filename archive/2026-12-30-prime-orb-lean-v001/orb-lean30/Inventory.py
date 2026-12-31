"""Trace every numbered environment by section and verify TeX and PDF targets."""
from pathlib import Path
import json, csv, re, collections, hashlib
ROOT = Path(__file__).resolve().parent
BOOK = ROOT.parent/'orb-integrated30'
T = BOOK/'source'
V = BOOK/'verification'
def rd(p):
    return p.read_text(encoding='utf-8-sig')
def sha(data):
    return hashlib.sha256(data).hexdigest()
def write(name, rows):
    with (ROOT/name).open('w', encoding='utf-8', newline='') as f:
        w=csv.DictWriter(f, fieldnames=list(rows[0]), delimiter='\t', lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
types = 'theorem lemma proposition corollary inputthm hypothesis conjecture definition example remark'.split()
pattern=re.compile(r'\\begin\{('+'|'.join(types)+r')\}')
roman='front I II III IV V VI VII VIII'.split()
sections=idx=part=0
app=False
items=[]
seen=set()
sources=[]
dests=json.loads(rd(V/'Links.json'))['destinations']
anchors={a['destination']:a for a in csv.DictReader(rd(V/'Anchors.tsv').splitlines(), delimiter='\t') if a['destination'].startswith('orb.')}
def walk(source):
    global sections, idx, part, app
    assert source not in seen, source
    seen.add(source)
    lines=rd(T/source).splitlines()
    sources.append(dict(name=source,sha256=sha((T/source).read_bytes())))
    for n,line in enumerate(lines,1):
        line=re.split(r'(?<!\\)%',line)[0].strip()
        if not line: continue
        if m:=re.match(r'\\input\{(.*?)\}',line): walk(m[1]+'.tex')
        if line.startswith(r'\part{'): part+=1
        if line==r'\appendix':
            app=True
            sections=0
        if re.match(r'\\section(?:\{|\[)',line):
            sections+=1
            idx=0
        if m:=pattern.search(line):
            idx+=1
            s=chr(64+sections) if app else str(sections)
            num=f'{s}.{idx}'
            t=m[1]
            end=next(k for k in range(n,len(lines)+1) if r'\end{'+t+'}' in lines[k-1])
            body='\n'.join(lines[n-1:end])
            label=anchors.get('orb.'+num)
            if label:
                assert label['number']==num and label['source']==source and n<=int(label['line'])<=end,(label,source,n,num)
                assert r'\label{'+label['label']+'}' in body
            dest=('orb.' if label else 'theorem.')+num
            assert 'theorem.'+num in dests,(source,n,num)
            assert dest in dests,(source,n,num)
            page=dests[dest]
            if label: assert int(label['page'])==page,(num,label,page)
            items.append(dict(part=s if app else roman[part],number=num,kind=t,paper_result=int(t in types[:4]),source=source,first=n,last=end,page=page,label=label['label'] if label else '',destination=dest,statement_sha256=sha(body.encode('utf8'))))
walk('ThePrimeOrb.tex')
assert {a['number'] for a in items}=={k[8:] for k in dests if k.startswith('theorem.')}
assert {a['destination'] for a in items if a['label']}==set(anchors)
write('Statements.tsv',items)
write('SourcePins.tsv',sources)
print(len(seen),'TeX inputs,',len(items),'environments reconciled,',len(anchors),'labelled')
print(collections.Counter(a['kind'] for a in items))
claims=[a for a in items if a['paper_result']]
print(len(claims),'theorems, lemmas, propositions and corollaries',collections.Counter(a['part'] for a in claims))
print('Unlabelled', [a['number'] for a in items if not a['label']])
