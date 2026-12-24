"""Index every theorem/lemma/def in Nick's Lean sources (read-only scan) into REPO-INDEX.tsv:
root, relative path, line, kind, name, docstring/first statement line."""
import os, re, sys, hashlib
roots=[r'~/ERH-Local/L37/revision-work', r'~/ERH-Local/work', r'~/ERH-Local/integration-20261210',
       r'~/ERH-Local/spire-release-20261215', r'~/ERH-Local/secondary-research', r'~/ERH-Local/RESULTS',
       r'~/Documents/Codex/sz-zero-fiber', r'~/Downloads/Extended-Riemann-Hypothesis-main',
       r'~/Downloads/The-Super-Zeta-Function-main(1)', r'~/ERH-Link']
skip=re.compile(r'[\\/](\.lake|\.git|node_modules|build|lake-packages|mathlib)[\\/]',re.I)
decl=re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |)*(theorem|lemma|def|abbrev|structure|class|instance)\s+([^\s:(\[{]+)')
seen=set(); out=[]
for root in roots:
    if not os.path.isdir(root): continue
    for dp,dn,fn in os.walk(root):
        if skip.search(dp+os.sep): dn[:]=[]; continue
        dn[:]=[d for d in dn if d not in ('.lake','.git','node_modules')]
        for f in fn:
            if not f.endswith('.lean'): continue
            p=os.path.join(dp,f)
            try: txt=open(p,encoding='utf-8',errors='ignore').read()
            except: continue
            h=hashlib.sha1(txt.encode('utf-8','ignore')).hexdigest()
            if h in seen: continue          # skip byte-identical copies
            seen.add(h)
            lines=txt.split('\n'); doc=''
            for i,l in enumerate(lines):
                m=decl.match(l)
                if '/--' in l: doc=l.strip()[:160]
                if m:
                    stmt=' '.join(x.strip() for x in lines[i:i+3])[:220]
                    out.append('\t'.join([os.path.relpath(p,'~').replace('\\','/'),str(i+1),m.group(1),m.group(2),doc.replace('\t',' '),stmt.replace('\t',' ')]))
                    doc=''
open(r'~/ERH-Link/class-chebotarev-20261223/REPO-INDEX.tsv','w',encoding='utf-8').write('path\tline\tkind\tname\tdoc\tstatement\n'+'\n'.join(out))
print(len(seen),'distinct files,',len(out),'declarations')
