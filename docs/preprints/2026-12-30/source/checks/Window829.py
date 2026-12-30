"""Regenerate the exact event check and the two printed panels for (821,853].
Run with Python -I -B. ReportLab is needed for the graphic only.
"""
from math import isqrt, log, sqrt, fsum, prod, isclose
from pathlib import Path
from json import dumps
D = Path(__file__).resolve().parents[1]

def primes(a,b):
    return [p for p in range(a,b+1) if p>1 and all(p%i for i in range(2,isqrt(p)+1))]
def roots(p):
    return [i for i in range(p) if (i*i*i-i-1)%p==0]
def sample():
    assert [roots(p) for p in [59,5,13]]==[[4,13,42],[2],[]]
    P=primes(411,853)
    table={p:roots(p) for p in P}
    assert all(len(v) in (0,1,3) for v in table.values())
    profiles=[]
    for k in range(821,853):
        # On k < x <= k+1 the support is k < 2p and p <= k.
        support=[p for p in P if k<2*p and p<=k]
        turns=[p for p in support if len(table[p])==0]
        splits=[p for p in support if len(table[p])==3]
        a,b=prod(turns),prod(splits)**2
        assert (a>b)==(k<829) and a!=b
        s=fsum((1-len(table[p]))*log(p) for p in support)
        t=fsum(3*(p-1)*log(p)/p**2 for p in turns)
        assert isclose(s,log(a/b),abs_tol=1e-12)
        factor=2*(1/sqrt(k)-1/sqrt(k+1))
        area=s*factor
        rv=factor*fsum(log(p) for p in turns)
        bv=factor*2*fsum(log(p) for p in splits)
        assert isclose(rv-bv,area,abs_tol=1e-14)
        profiles.append(dict(k=k,turn_product=a,split_square=b,score=s,turn=t,area=area,
                    factor=factor,turn_volume=rv,double_split_volume=bv,
                    cancelled=min(rv,bv),positive=max(area,0),negative=max(-area,0)))
    changes=[p['k'] for i,p in enumerate(profiles) if i==0 or p['score']!=profiles[i-1]['score']]
    assert changes==[821,823,829]
    a,b=profiles[0]['turn_product'],profiles[0]['split_square']
    assert 132*b<a<133*b and 823*133<829**2
    for row in profiles:
        assert row['turn_product']==a*(823 if row['k']>=823 else 1)
        assert row['split_square']==b*(829**2 if row['k']>=829 else 1)
    vpos=fsum(max(0,r['area']) for r in profiles)
    vneg=fsum(max(0,-r['area']) for r in profiles)
    gross_turn=fsum(r['turn_volume'] for r in profiles)
    gross_split=fsum(r['double_split_volume'] for r in profiles)
    overlap=fsum(r['cancelled'] for r in profiles)
    assert isclose(overlap+vpos,gross_turn,abs_tol=1e-14)
    assert isclose(overlap+vneg,gross_split,abs_tol=1e-14)
    assert isclose(vpos,fsum(r['area'] for r in profiles if r['k']<829),abs_tol=1e-14)
    assert isclose(vneg,-fsum(r['area'] for r in profiles if r['k']>=829),abs_tol=1e-14)
    def normalized(r):
        return (r['positive']-r['negative'])/r['factor']
    recovered={}
    for before,after in zip(profiles,profiles[1:]):
        k=after['k']
        diff=normalized(after)-normalized(before)
        enter=(1-len(table[k]))*log(k) if k in table else 0
        leave=(1-len(table[k//2]))*log(k//2) if k%2==0 and k//2 in table else 0
        assert isclose(diff,enter-leave,abs_tol=1e-12)
        if k in table:
            predicted=3*(k-1)/k**2*max(0,diff)
            expected=3*(k-1)*log(k)/k**2 if not table[k] else 0
            assert isclose(predicted,expected,abs_tol=1e-12)
            recovered[k]=dict(mark=round(diff/log(k)),increment=diff,weight=predicted)
    return dict(interval='821 < x <= 853',root_table=table,profile=profiles,positive_volume=vpos,
                turn_volume=gross_turn,double_split_volume=gross_split,cancelled=overlap,
                recovered_prime_contributions=recovered,
                negative_volume=vneg,signed_volume=vpos-vneg,
                join=min(vpos,vneg),before=profiles[7]['score']/sqrt(829),
                after=profiles[8]['score']/sqrt(829),jump=-2*log(829)/sqrt(829),
                control='Same dyadic window, sum of lambda_p nu(g_p^2). This is not a regular-scale instance.')

def draw(data):
    from reportlab.pdfgen.canvas import Canvas
    from reportlab.lib.colors import HexColor
    path=D/'tmp'/'pdfs'/'Window829.pdf'
    s=Canvas(str(path),pagesize=(636,370),invariant=1)
    s.setTitle('The prime cylinder across 829')
    ink='#182B39';sub='#465661';rule='#CCD4D9';pos='#10655F';neg='#9C371A';blue='#28538D'
    def word(u,v,t,sz=11,col=ink,font='Helvetica',align='left'):
        s.setFont(font,sz);s.setFillColor(HexColor(col))
        {'left':s.drawString,'right':s.drawRightString,'mid':s.drawCentredString}[align](u,v,t)
    def line(u,v,a,b,c=rule,t=.55,dash=None):
        s.setLineWidth(t);s.setStrokeColor(HexColor(c));s.setDash(dash or [])
        s.line(u,v,a,b);s.setDash([])
    def dot(u,v,c,on=True):
        s.setFillColor(HexColor(c if on else '#FFFFFF'));s.setStrokeColor(HexColor(c))
        s.setLineWidth(1.45);s.circle(u,v,2.8,fill=1,stroke=1)
    x=lambda t:58+549*log(t/821)/log(853/821)
    y=lambda z:201+251*z
    w=lambda z:65+1710*(z-.63)
    s.setFillColor(HexColor('#FFFFFF'));s.rect(0,0,636,370,stroke=0,fill=1)
    word(14,346,'The signed prime cylinder across 829',18,ink,'Times-Bold')
    word(14,326,'Signed cross-section',11,sub)
    word(606,326,'Primes from x/2 inclusive to x exclusive',10,sub,'Helvetica','right')
    for v in (-.1,0,.2,.4):
        line(58,y(v),607,y(v),ink if v==0 else rule)
        word(47,y(v)-3,('%+.1f'%v) if v else '0',10,sub,align='right')
    for v in [.63,.65,.66]:
        line(58,w(v),607,w(v));word(47,w(v)-3,'%.2f'%v,10,sub,align='right')
    for k in (823,829):
        line(x(k),152,x(k),310,sub,.7,[2,3])
        line(x(k),43,x(k),124,sub,.7,[2,3])
    for idx,(a,b) in enumerate(((821,823),(823,829),(829,853))):
        row=data['profile'][a-821]
        g=lambda t:y(row['score']/sqrt(t))
        pts=[(x(a+(b-a)*j/80),g(a+(b-a)*j/80)) for j in range(81)]
        c=pos if a<829 else neg
        pathobj=s.beginPath();pathobj.moveTo(x(a),y(0))
        for u,v in pts:pathobj.lineTo(u,v)
        pathobj.lineTo(x(b),y(0));pathobj.close()
        s.setFillColor(HexColor('#D1EBE6' if a<829 else '#F7DCCF'));s.drawPath(pathobj,stroke=0,fill=1)
        edge=s.beginPath();edge.moveTo(*pts[0])
        for pt in pts[1:]:edge.lineTo(*pt)
        s.setStrokeColor(HexColor(c));s.setLineWidth(1.9);s.drawPath(edge,stroke=1,fill=0)
        dot(x(a),g(a),c,False);dot(x(b),g(b),c)
        if a!=829:
            bb=823 if a==821 else 853
            yy=w(row['turn']);line(x(a),yy,x(bb),yy,blue,1.95)
            dot(x(a),yy,blue,False);dot(x(bb),yy,blue)
    word(x(826),258,'Positive',11,pos,'Helvetica-Bold','mid')
    word(x(829)+10,290,'829 splits completely',12,ink,'Helvetica-Bold')
    word(x(829)+10,271,'The cross-section falls from +%.4f to %.4f.'%(data['before'],data['after']),11,ink)
    word(603,222,'Negative volume  %.7f'%data['negative_volume'],10.5,neg,'Helvetica-Bold','right')
    word(603,241,'Positive volume  %.7f'%data['positive_volume'],10.5,pos,'Helvetica-Bold','right')
    word(x(829)+10,163,'Negative',11,neg,'Helvetica-Bold')
    word(14,138,'Squared-turn weight on the same primes',13,ink,'Times-Bold')
    word(603,138,'Comparison only',10,sub,'Helvetica-Oblique','right')
    word(x(829)+10,85,'Unchanged at 829',11,blue,'Helvetica-Bold')
    for k in (821,823,829,835,841,847,853):
        line(x(k),44,x(k),39,sub,.7)
        word(x(k),26,str(k),10.5,ink,align='mid')
    line(58,44,607,44,sub,.8)
    word(331,6,'x  on a logarithmic axis',10.5,sub,'Helvetica','mid')
    s.showPage();s.save()

if __name__=='__main__':
    out=sample()
    (D/'evidence'/'Window829.json').write_text(dumps(out,indent=2)+'\n',encoding='utf8')
    print({k:v for k,v in out.items() if k not in ('root_table','profile')})
    draw(out)
