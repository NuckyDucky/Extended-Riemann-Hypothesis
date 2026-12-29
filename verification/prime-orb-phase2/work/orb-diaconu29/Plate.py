"""Make a single research plate from the exact sample checks."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from pathlib import Path
import pypdfium2 as pdf
from ResidueChecks import window, sample, Q, check
from math import log
import os
dir=Path(__file__).parent
os.chdir(dir)
for name,ft in [('Body','segoeui'),('Bold','seguisb'),('Title','georgia'),('Mono','consola')]:
    fonts.registerFont(TTFont(name, 'C:/Windows/Fonts/'+ft+'.ttf'))
W,H=668,827
c=Canvas("PrimeBends.pdf",pagesize=(W,H))
c.setTitle("Three samples recover a signed prime mark")
dark,ink,muted='#142B39','#273F4E','#526776'
teal,rust='#087567','#AA4229'
def txt(x,y,s,size=10,f='Body',color=ink,alignment='left'):
    c.setFont(f,size);c.setFillColor(HexColor(color))
    getattr(c,{'left':'drawString','right':'drawRightString','center':'drawCentredString'}[alignment])(x,H-y,s)
    w=fonts.stringWidth(s,f,size)
    assert w<=W and (alignment!='left' or x+w<W-14),(s,w)
def line(x,y,X,Y,color='#CCD6D8',w=0.65,dash=False):
    c.setDash([4,3] if dash else []); c.setLineWidth(w)
    c.setStrokeColor(HexColor(color)); c.line(x,H-y,X,H-Y)
def rect(x,y,w,h,color):
    c.setFillColor(HexColor(color));c.rect(x,H-y-h,w,h,fill=1,stroke=0)
def dot(x,y,col,rad=3):
    c.setFillColor(HexColor(col));c.circle(x,H-y,rad,stroke=0,fill=1)
rect(0,0,W,H,'#FBFAF5')
txt(36,37,'PRIME CYLINDER    /    RESEARCH NOTE     01',10,'Bold',teal)
txt(W-36,37,'READING SCOTT AND DIACONU     /     29 DEC 2026 UTC',9,'Bold',muted,'right')
line(36,49,W-36,49,dark,1)
txt(36,89,'Three samples recover a signed prime mark',29,'Title',dark)
txt(36,116,'A nonzero prime weight leaves three bends in the cylinder reading. The middle bend reverses the sign of its mark.',10.6)
txt(36,134,'The signed gap from graph to chord at t is the i component of the ordered product of the two strokes.',11)
rect(36,153,596,72,'#E8F0EE')
txt(54,179,'F(X) = Σ a(p) max(0, min(X/p − 1/2, 1 − X/(2p)))',13,'Title',dark)
txt(54,205,'D(t) = [F(t − 1/2) + F(t + 1/2)] / 2 − F(t)',13,'Title',dark)
txt(615,179,'Sum over primes',10,'Bold',teal,'right')
txt(615,205,'D = twice signed area',10,'Bold',teal,'right')
txt(36,258,'Removing the chord makes the sign visible',18,'Title',dark)
txt(36,278,'Each plot shows F minus its chord on the same vertical scale. The middle point therefore has height −D.',10)
def yval(z):
    return sum(log(q)*float(v) for q,v in window(z).items())
for j,(p,t,expr,mark) in enumerate([(47,Q(47),'−3 log 47 / 376','+1'),(59,Q(59),'3 log 59 / 236','−2'),(71,Q(71,2),'log 71 / 284','+1')]):
    raw=check(p)
    dy=sum(log(q)*float(v) for q,v in sample(t).items())
    col=teal if dy>0 else rust
    u=t-Q(1,2); v=t+Q(1,2)
    x=130+j*204; y0=389
    txt(x,310,'p = '+str(p)+'     /     mark '+mark,11,'Bold',ink,'center')
    coords=[]
    for k in range(21):
        z=u+Q(k,20)
        h=yval(z)-(yval(u)*float(v-z)+yval(v)*float(z-u))
        coords.append((x-77+7.7*k,y0-1130*h))
    assert abs(coords[10][1]-y0-1130*dy)<1e-8
    path=c.beginPath();path.moveTo(x-77,H-y0)
    for xx,yy in coords:path.lineTo(xx,H-yy)
    path.close();c.setFillColor(HexColor('#D8EBE5' if dy>0 else '#F4DED3'))
    c.drawPath(path,stroke=0,fill=1)
    line(x-85,y0,x+85,y0,muted,.9,True)
    line(x,y0,x,y0+1130*dy,col,1,True)
    for k in [0,10]:line(*coords[k],*coords[k+10],col,2)
    for k in [0,10,20]:dot(*coords[k],col)
    for xp,z in [(x-77,u),(x,t),(x+77,v)]:txt(xp,464,format(float(z),'g'),10,'Mono',muted,'center')
    txt(x,489,'D = '+expr,11,'Bold',col,'center')
    txt(x,507,'{:+.6f}'.format(dy),10,'Mono',col,'center')
line(36,529,W-36,529)
txt(36,561,'The three readings',18,'Title',dark)
txt(36,590,'( D(p/2), D(p), D(2p) )  =  ( 2, −3, 1 )  ×  a(p) / (8p)',16,'Title',teal)
txt(36,618,'Every bend sits on the half-integer grid. Two different primes cannot be related by a factor of 2 or 4.',11)
txt(36,636,'All other tents are affine across the three samples, so their contributions cancel exactly. The weight at p',11)
txt(36,654,'can be recovered from any one of the three readings. This argument uses the specific width log 2.',11)
txt(36,689,'Which weights are shown?',12,'Bold',dark)
txt(36,710,'For p other than 23, multiply log p by one minus the number of roots of x³ − x − 1 modulo p. At 23 use',10.5)
txt(36,727,'zero. All three panels use the full local sum. The coefficient checks use exact fractions before plotting.',10.5)
line(36,752,W-36,752,dark,1)
txt(36,775,'Reading guide',10,'Bold',muted)
for i,(text,url) in enumerate([('N. Scott, Signed Frobenius correlations on the prime cylinder, pp. 43 & 51','2612.05305v1#page=43'),('A. Diaconu, Weil’s pairing and determinant lines at split and inert primes in quadratic fields, pp. 53–54 & 64','2612.10210v1#page=64')]):
    Y=775+i*16
    txt(119,Y,text,9,'Body',teal)
    c.linkURL('https://hexagonmath.org/pdf/'+url,(119,H-Y-2,630,H-Y+9))
c.showPage();c.save()
d=pdf.PdfDocument("PrimeBends.pdf")
d[0].render(scale=1.32).to_pil().save("PrimeBends.png")
