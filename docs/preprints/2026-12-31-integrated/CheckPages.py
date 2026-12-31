"""Validate the integrated PDF. Pass --rebuild for an exact fresh comparison.
--portable checks a local typesetting when line breaks may vary with the TeX distribution.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import argparse, csv, json, re, subprocess, tempfile, zipfile
import pypdfium2 as pdfium
from pypdf import PdfReader
import os
from Check import require, check, read, digest, anchors, anchor_table

base=Path(__file__).resolve().parent
title='ThePrimeOrb'

def links(file):
    reader=PdfReader(str(file))
    n=len(reader.pages)
    dest={key:reader.get_destination_page_number(d)+1 for key,d in reader.named_destinations.items()}
    require(all(1<=v<=n for v in dest.values()),'Invalid destination page.')
    require(str(reader.metadata.author)=='Nick Scott','PDF author')
    def outline(seq):
        for item in seq:
            if isinstance(item,list):
                yield from outline(item)
            else:
                t=str(item.title)
                p=reader.get_destination_page_number(item)+1
                require(1<=p<=n and t.strip(),(p,t))
                yield [t,p]
    marks=list(outline(reader.outline))
    top=[[str(d.title),reader.get_destination_page_number(d)+1]for d in reader.outline if not isinstance(d,list)]
    require(len(top)==15 and top[0][0]=='1 Introduction' and top[-1][0]=='References','Outline structure')
    hits=[]
    uri={}
    for j,p in enumerate(reader.pages,1):
        require(0<=float(p.mediabox.width)-612<0.01 and 0<=float(p.mediabox.height)-792<0.01,(j,'page size'))
        for item in p.get('/Annots',[]):
            a=item.get_object()
            require(a['/Subtype']=='/Link',(j,'non-link'))
            rect=[round(float(k),3) for k in a['/Rect']]
            x,y,X,Y=rect
            require(0<=x<X<=612 and 0<=y<Y<=792,(j,'rectangle',rect))
            action=a['/A']
            if action['/S']=='/URI':
                u=str(action['/URI'])
                require(re.match('^https?://',u) and not re.search(r'\s',u),(j,u))
                uri.setdefault(u,set()).add(j)
                hits.append([j,'URI',u,rect])
            else:
                target=action['/D']
                require(action['/S']=='/GoTo' and target in dest,(j,target))
                hits.append([j,'GoTo',str(target),rect])
    inner=sum(k=='GoTo' for _,k,*_ in hits)
    return dict(document=file.name,pages=n,internal=inner,external=len(hits)-inner,
                urls={k:sorted(v)for k,v in sorted(uri.items())},destinations=dest,
                outline=marks,top=top,
                annotations_sha256=sha256(json.dumps(hits,separators=(',',':')).encode('utf-8')).hexdigest())

def checkvisible(file):
    """Check the numbers and words under the link rectangles in the reference PDF."""
    with (base/'verification/Anchors.tsv').open(encoding='utf8',newline='')as f:
        number={r['destination']:r['number'].strip('{}')for r in csv.DictReader(f,delimiter='\t')}
    keys=re.findall(r'\\bibitem\{([^{}]+)\}',read(base/'source/References.tex'))
    require(len(keys)==89,'Bibliography in reading order')
    number.update({'cite.'+k:str(i) for i,k in enumerate(keys,1)})
    number.update({'part.'+str(i):v for i,v in enumerate('I II III IV V VI VII VIII IX'.split(),1)})
    # One phrase has a separate rectangle on each line.
    phrases=Counter([
        ('section*.29','Acknowledgement'),('section*.31','References'),
        ('subsection.85.2','the two-interval proof'),
        ('section*.11','the mode expansion'),
        ('section*.12','positive and isolating kernels'),
        ('section*.13','both signs'),('section*.13','on every progression'),
        ('subsection.85.5','holomorphy argument and Liu’s Theorem 12.2')])
    seen=Counter()
    count=0
    reader=PdfReader(str(file))
    with pdfium.PdfDocument(str(file)) as doc:
        for i,leaf in enumerate(reader.pages):
            page=doc[i]
            text=page.get_textpage()
            try:
                for a in leaf.get('/Annots',[]):
                    link=a.get_object()
                    action=link['/A']
                    if action['/S']!='/GoTo':continue
                    key=str(action['/D'])
                    label=number.get(key)
                    if not label and key.startswith(('section.','subsection.','appendix.')):
                        label=key.split('.',1)[1]
                    rect=[float(x)for x in link['/Rect']]
                    printed=text.get_text_bounded(*rect).strip()
                    if label and re.search(r'(?<![.0-9A-Za-z])'+re.escape(label)+r'(?![0-9A-Za-z]|\.\d)',printed):
                        count+=1
                    else:
                        token=(key,printed.rstrip('.'))
                        require(token in phrases,('Printed reference',i+1,key,label,printed))
                        seen[token]+=1
            finally:
                text.close()
                page.close()
    require(count==1873 and seen==phrases,('Link labels',count,seen))
    print('Matched 1,873 numbered or symbolic references and eight linked text fragments to their destinations.')

def pixels(doc,n):
    p=doc[n]
    try:
        tile=p.render(scale=1.4)
        try:return sha256(bytes(tile.buffer)).digest()
        finally:tile.close()
    finally:p.close()

def compare(a,b):
    with pdfium.PdfDocument(str(a)) as orig, pdfium.PdfDocument(str(b)) as rebuilt:
        require(len(orig)==len(rebuilt),'Page count changed')
        changed=[i+1 for i in range(len(orig)) if pixels(orig,i)!=pixels(rebuilt,i)]
        require(not changed,('Different rendering on pages',changed))

def checktext(file):
    field=[]
    with pdfium.PdfDocument(str(file)) as doc:
        for i in range(len(doc)):
            page=doc[i]
            tx=page.get_textpage()
            try:
                got=tx.get_text_bounded(240,0,366,57).strip()
                require(got==str(i+1),(i+1,'page number',got))
                s=tx.get_text_bounded()
                require(len(s)>70 and '??' not in s and '\ufffd' not in s,(i+1,'extraction'))
                field.append(len(s))
            finally:
                tx.close()
                page.close()
    return min(field),sum(field)

def build(home,cwd):
    with zipfile.ZipFile(home/(title+'-Source.zip'))as z:
        for k in z.namelist():
            require((cwd/k).resolve().is_relative_to(cwd.resolve()),k)
        z.extractall(cwd)
    flags=['-no-shell-escape','-halt-on-error','-interaction=nonstopmode','-file-line-error']
    if 'miktex' in subprocess.check_output(['pdflatex','--version'],stderr=subprocess.STDOUT).decode('utf8','replace').lower():
        flags.append('--disable-installer')
    prev=None
    for run in range(1,6):
        cmd=['pdflatex',*flags,title+'.tex']
        cp=subprocess.run(cmd,cwd=cwd,env=dict(os.environ,SOURCE_DATE_EPOCH='1798711200',FORCE_SOURCE_DATE='1'),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if cp.returncode:raise RuntimeError(cp.stdout[-2000:].decode('utf8','replace'))
        record=[digest(cwd/(title+ext)) for ext in ('.aux','.toc','.out')]
        if record==prev:break
        prev=record
    else:raise ValueError('Cross-references did not stabilize.')
    log=(cwd/(title+'.log')).read_text(encoding='utf8',errors='replace')
    bad=re.findall(r'^.*(?:Overfull \\[hv]box|Underfull \\[hv]box|[Uu]ndefined (?:references|citations)|multiply defined|Rerun to get|LaTeX Warning:|Package (?:hyperref|amsmath) Warning:|destination with the same identifier|Missing character|pdfTeX warning|Warning.*too small).*$',log,flags=re.M)
    require(not bad,('Final log',bad))
    print('Cross-references stable after',run,'passes. No unresolved references or bad boxes.',flush=True)
    return cwd/(title+'.pdf'),anchors(read(cwd/(title+'.aux')))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group()
    g.add_argument('--rebuild',action='store_true')
    g.add_argument('--portable',action='store_true')
    opt=ap.parse_args()
    check(base)
    file=base/(title+'.pdf')
    v=base/'verification'
    manifest=json.loads(read(v/'Links.json'))
    require(digest(file)==manifest.pop('sha256'),'PDF digest')
    require(links(file)==manifest,'PDF link inventory')
    checktext(file)
    checkvisible(file)
    print(manifest['pages'],'numbered pages,',manifest['internal'],'internal links,',len(manifest['destinations']),
          'destinations,',len(manifest['urls']),'distinct URLs and',len(manifest['outline']),'bookmarks checked.',flush=True)
    if not (opt.rebuild or opt.portable):return
    with tempfile.TemporaryDirectory(prefix='OrbTypeset-')as tmp:
        fresh,lab=build(base,Path(tmp))
        stats=links(fresh)
        checktext(fresh)
        made={'Anchors.tsv':anchor_table(base,lab)}
        wrong=[(k,p,d,stats['destinations'].get(d))for k,(_,p,d)in lab.items()if stats['destinations'].get(d)!=p]
        require(not wrong,('Fresh anchor pages',wrong))
        if opt.rebuild:
            for k,t in made.items():
                require(read(v/k)==t,('Fresh TeX label map',k))
            require(stats==manifest,'Link coordinates or destinations changed.')
            compare(file,fresh)
            print('All',stats['pages'],'rendered pages, links, bookmark titles and destinations agree with the reference.')
        else:
            require(set(stats['urls'])==set(manifest['urls']),'Different external URL targets')
            require([t for t,p in stats['top']]==[t for t,p in manifest['top']],'Different part order')
            require(stats['internal']>=1200 and len(lab)==837,'Incomplete link or label set')
            print('Portable build checked.',stats['pages'],'pages and',len(lab),'resolved labels.')
if __name__=='__main__':
    main()
