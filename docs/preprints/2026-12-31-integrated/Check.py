"""Check the paper package with Python 3.11 or later. Uses the standard library."""
from pathlib import Path
from hashlib import sha256
import csv, io, json, re, zipfile
root=Path(__file__).resolve().parent
read=lambda p:p.read_text(encoding='utf-8-sig')
digest=lambda p:sha256(p.read_bytes()).hexdigest()
def require(ok,msg):
    if not ok:raise ValueError(msg)
def tsv(rows):
    s=io.StringIO(newline='')
    csv.writer(s,delimiter='\t',lineterminator='\n').writerows(rows)
    return s.getvalue()

label_re=re.compile(r'\\label\{([^{}]+)\}')
def anchors(aux):
    rows=re.findall(r'^\\newlabel\{([^}]+)\}\{\{(.*?)\}\{(\d+)\}\{.*?\}\{([^{}]*)\}\{',aux,flags=re.M)
    require(len(rows)==len(set(r[0]for r in rows)), 'Repeated TeX label')
    return {a:(b if not d.startswith('section*.') else '',int(c),d)for a,b,c,d in rows}

def sources(home):
    src=home/'source'
    seen=[]
    spots={}
    def expand(n):
        require(re.fullmatch(r'\w+',n) and n not in seen,('input',n))
        seen.append(n)
        f=src/(n+'.tex')
        body=read(f)
        for i,line in enumerate(body.splitlines(),1):
            for a in label_re.findall(line):
                require(a not in spots,('duplicate label',a))
                spots[a]=(f.name,i)
        return re.sub(r'\\input\{([^}]+)\}',lambda m:expand(m.group(1)),body)
    s=expand('ThePrimeOrb')
    require(set(seen)=={f.stem for f in src.glob('*.tex')} and len(seen)==67,'TeX file inventory')
    require(not re.search(r'\\(?:OldPage|OldEntry|EarlierNote|OrbImportPage|includepdf|includegraphics\[[^]]*page=)',s),'Appended facsimile')
    require(all(s.count(k)==1 for k in (r'\documentclass',r'\begin{document}',r'\end{document}',r'\title{',r'\author{',
                    r'\begin{abstract}',r'\tableofcontents',r'\appendix',r'\begin{thebibliography}')),'Front or end matter')
    require(s.count(r'\part{')==9 and s.count(r'\section{')==135 and len(spots)==837,'Paper structure')
    refs=re.findall(r'\\(?:ref|sref|eqref|pageref|Th|Prop|Lem|Inp)\{([^}#]+)\}',s)
    require(not set(refs)-spots.keys(),('cross-reference',set(refs)-spots.keys()))
    cites=set(v.strip()for ts in re.findall(r'\\cite(?:\[[^]]*\])?\{([^{}#]+)\}',s)for v in ts.split(','))
    bib=re.findall(r'\\bibitem\{([^{}]+)\}',s)
    require(len(set(bib))==len(bib)==89 and cites.issubset(bib),('bibliography',cites-set(bib)))
    figures=[Path(a).name for a in re.findall(r'\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}',s)]
    require(len(figures)==len(set(figures))==10 and set(figures)=={p.name for p in (src/'figures').iterdir()},'Illustration inventory')
    require(seen==json.loads(read(home/'verification/Sequence.json')),'Input order')
    return spots,s


def anchor_table(home, lab):
    spots,_=sources(home)
    require(spots.keys()==lab.keys(),'TeX labels')
    return tsv([['label','source','line','number','page','destination']]+
        [[k,*spots[k],*lab[k]] for k in sorted(lab)])

def manifest(home):
    entries={}
    for line in read(home/'SHA256SUMS').splitlines():
        h,name=line.split('  ',1)
        f=(home/name).resolve()
        require(f.is_relative_to(home.resolve()) and name not in entries and digest(f)==h,name)
        entries[name]=h
    return entries

def check(home=root):
    entries=manifest(home)
    v=home/'verification'
    def rows(name):
        return list(csv.DictReader(io.StringIO(read(v/(name+'.tsv'))),delimiter='\t'))
    lab={r['label']:(r['number'],int(r['page']),r['destination']) for r in rows('Anchors')}
    require(read(v/'Anchors.tsv')==anchor_table(home,lab),'Anchor table')
    g=json.loads(read(v/'Links.json'))
    require(g['pages']==292 and g['sha256']==digest(home/'ThePrimeOrb.pdf'),'PDF')
    for k,(_,p,d) in lab.items():
        require(g['destinations'].get(d)==p,('Destination',k))
    spots,_=sources(home)
    for tab,key,n in [('Coverage','anchor',93),('Labels','new_label',744),('Earlier','label',786)]:
        rr=rows(tab)
        require(len(rr)==n,tab)
        if tab=='Earlier':
            require(len({r[key] for r in rr})==n,'Distinct prior labels')
        for row in rr:
            k=row[key]
            require((row['source'],int(row['line']))==spots[k],(tab,k,'source'))
            require((row['number'],int(row['page']),row['destination'])==lab[k],(tab,k,'label'))
            if tab=='Earlier':
                require(row['previous_number']==lab[k][0],('Changed original number',k))
    with zipfile.ZipFile(home/'ThePrimeOrb-Source.zip') as z:
        want={n[7:]:h for n,h in entries.items() if n.startswith('source/')}
        require(len(want)==77 and sorted(z.namelist())==sorted(want),'Source inventory')
        for k,h in want.items():
            require(sha256(z.read(k)).hexdigest()==h,k)
    bundle='ThePrimeOrb-Complete.zip'
    if bundle in entries:
        with zipfile.ZipFile(home/bundle) as z:
            packed={x.split('  ',1)[1]:x.split('  ',1)[0] for x in z.read('SHA256SUMS').decode().splitlines()}
            require(sorted(z.namelist())==sorted([*packed,'SHA256SUMS']),'Complete package inventory')
            require(len({k.casefold() for k in packed})==len(packed),'Conflicting archive names')
            for k,h in packed.items():
                require(':' not in k and '\\' not in k and not k.startswith('/') and '..' not in k.split('/'),k)
                require(sha256(z.read(k)).hexdigest()==h,k)
            for k,h in entries.items():
                if k!=bundle:require(packed.get(k)==h,('Inconsistent copy',k))
            print(len(packed),'files checked inside the complete archive.')
    print(len(entries),'file digests checked. All 837 labels located. All 786 earlier numbers retained.')
    print('The 93 source passages and the concordance of 744 manuscript labels agree with the new edition.')
    print('These are document and package checks. They do not run Lean or establish mathematical equivalence.')
if __name__=='__main__':
    check()
