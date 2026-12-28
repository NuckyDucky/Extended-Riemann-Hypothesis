"""Validate project origins and collect the small delta beyond the earlier Rate replay."""
from ledger import *
def verify():
    old=rows(RATE/'upstream.tsv')
    base=ROOT/'L37'
    shared={m for m,l,n in rows(SUP/'modules.tsv') if l=='false'}
    before={m for m,br,k,p,h in old if k=='source'}
    check(before<=shared,'missing shared modules')
    add=[]
    for m in sorted(shared-before):
        check(m.startswith('OAI.'),m,'unrecognized new shared target')
        name=m.replace('.','/')
        for kind,pre,suffixes in [('source','port-source/work',['lean']),
                                ('object','day19/unified20/lib',['olean','olean.server','olean.private','ir','ir.sig'])]:
            for s in suffixes:
                p=Path(pre)/(name+'.'+s)
                check((base/p).is_file(),p)
                add.append([m,'added',kind,str(p),sha(base/p)])
    index=old+add
    changed=[];total=0
    for m,where,kind,p,h in index:
        f=base/p
        if not f.is_file() or sha(f)!=h.lower():changed.append((m,p,h))
        else:total+=f.stat().st_size
    print(len(index),'checked shared files;',total,'bytes read;',len(changed),'mismatches.', flush=True)
    if changed:
        print(changed[:4])
        raise ValueError('Shared snapshot changed')
    table(SUP/'additional.tsv',add)
    pins={p.name:sha(p) for p in [RATE/'upstream.tsv',RATE/'origins.tsv',SRC/'classical/sources.tsv']}
    for m,p,h,patch,ph,changed,s in rows(SRC/'classical/sources.tsv'):
        check(sha(ROOT/p)==h.lower() and sha(SRC/(m+'.lean'))==s.lower(),m)
        if patch!='-':check(sha(ROOT/patch)==ph.lower(),patch)
    save(SUP/'pinned.json',dict(tables=pins,shared=len(shared),compared=len(old),additional=len(add),classic=45,bytes=total))
    print('Verified Classic sources and checked their prepared copies.')
if __name__=='__main__':verify()
