"""Vector plate for Phase II. Counts include the root in the joined graph."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
BASE=ROOT/'verification/prime-orb-phase2/work/orb-librarian-web-audit29'
audit=json.loads((BASE/'WebAudit.json').read_bytes())['closures']
data=json.loads((BASE/'ExitSummary29.json').read_bytes())
assert audit['PrimeOrb.HardWeb.pair']['slots']==0
assert data['roots']['web']['reachable_slots']==audit['PrimeOrb.HardWeb.control']['slots']==3833
W,H=470,135
c=Canvas(str(HERE/'PricePaths.pdf'),pagesize=(W,H),invariant=True)
c.setTitle('Which price arguments enter the historical supplier set?')
c.setAuthor('Nick Scott')
ink='#103E51'
green='#02675C'
rust='#A43C19'
def label(x,y,s,sz=10,col=ink,bold=False):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',sz)
    c.setFillColor(HexColor(col))
    c.drawString(x,y,s)
def rule(x,y,x1,y1,col):
    c.setLineWidth(.65)
    c.setStrokeColor(HexColor(col))
    c.line(x,y,x1,y1)
label(0,122,'PROOF INPUT',8,ink,True)
label(160,122,'LEAN CONCLUSION',8,ink,True)
label(319,122,'OLD NAMES REACHED',8,ink,True)
for y,f,t,n in [(89,'The hard web is supplied','Integer tests','HardWeb.separation'),
                 (56,'The hard web is supplied','Compatible price pair','HardWeb.pair'),
                 (23,'I construct the hard web','Compatible price pair','HardWeb.control')]:
    s=audit['PrimeOrb.'+n]['slots']
    col=green if s==0 else rust
    rule(0,y+23,470,y+23,'#BDD2D2')
    label(0,y+4,f,10,ink)
    rule(133,y+8,147,y+8,col)
    rule(143,y+11,147,y+8,col)
    rule(143,y+5,147,y+8,col)
    label(160,y+4,t,10,ink,True)
    label(319,y+4,f'{s:,} of 3,849',11,col,True)
    label(413,y+4,('given' if s==0 else 'closed'),9,col)
rule(0,13,470,13,'#BDD2D2')
label(0,1,'Each line counts a complete dependency set for one theorem. The three lines overlap.',8.8,'#445D69')
c.showPage()
c.save()
