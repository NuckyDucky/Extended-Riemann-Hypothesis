"""Compare new project replay to all archived Rate endpoints. Standard library only."""
from pathlib import Path
from CrossAudit import D, graph, rows, check, closure

def compare():
    before=graph('rate')
    after=graph('width')
    def local(kind):
        return {m for m,t,n in rows(D/kind/'modules.tsv') if t=='true'}
    original=local('rate')
    current=local('width')
    check(len(original)==242 and original < current, 'Rate source inclusion')
    for m in sorted(original):
        base=Path('receipts')/(m+'.json')
        check((D/'rate'/base).read_bytes()==(D/'width'/base).read_bytes(),m,'receipt')
    check(before.keys()<=after.keys(),'missing old names')
    diff={k for k in before if before[k][1:]!=after[k][1:]}
    moved={k for k in before if before[k][0]!=after[k][0]}
    print('Rate inventory',len(before),'names,',len(original),'identical local receipts')
    print('First owners changed',len(moved),'different project edge/flag sets',len(diff))
    roots=rows(D/'rate'/'closures.tsv')[1:]
    check(len(roots)==128,'historical endpoints')
    saved={s[0]:s[1:] for s in rows(D/'width'/'closures.tsv')[1:]}
    old_union=set()
    for name,mods,num,own in roots:
        a=closure(before,name)
        b=closure(after,name)
        old_union.update(a)
        check(a==b and len(a)==int(num),name,'historical name difference')
        check(not a.intersection(diff),name,'reached changed declaration')
        for db,loc,cts in [(before,original,[mods,num,own]),(after,current,saved[name])]:
            owners={db[n][0] for n in a}
            calc=[len(owners),len(a),sum(db[n][0] in loc for n in a)]
            check(calc==list(map(int,cts)),name,'closure counts',calc,cts)
        own_before={before[k][0] for k in a}
        own_after={after[k][0] for k in a}
        check(own_before==own_after,name,'changed set of owners')
    print('All',len(roots),'Rate endpoints have identical reachable names, module sets and counts')
    print('Union',len(old_union),'names including roots. No reachable edge or flag changes.')
    print('New roots',len(saved)-len(roots))
    for k in sorted(diff):
        print('Outside historical endpoints',k,before[k][0],after[k][0])
    print('PASS')
if __name__=='__main__':compare()
