"""Regenerate the three vector figures with Python 3.12 and reportlab 4.4.9.
The two data plots read the adjacent project’s verified BudgetTest.json.
"""
import json
import math
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
data = json.loads((root.parents[2] / 'verification/grand-rh/checks/BudgetTest.json').read_text())
navy, teal, orange = '#132E42', '#00736C', '#AA450B'
line, muted, background = '#D5DFE1', '#445E6A', '#EEF4F4'


def page(file, height, title):
    global c
    c = Canvas(str(root / file), pagesize=(435, height), invariant=1)
    c.setTitle(title)
    c.setAuthor('Nick Scott')
    c.setLineCap(1)
    c.setLineJoin(1)


def rule(x, y, x1, y1, color=line, width=.6):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(x, y, x1, y1)


def text(x, y, s, color=navy, size=9, align='left', bold=False):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    c.setFillColor(HexColor(color))
    {'left': c.drawString, 'right': c.drawRightString, 'mid': c.drawCentredString}[align](x, y, s)


def mark(x, y, color, shape='circle', r=2.45):
    c.setFillColor(HexColor(color))
    if shape == 'square':
        c.rect(x-r, y-r, r*2, r*2, fill=1, stroke=0)
    elif shape == 'diamond':
        c.saveState()
        c.translate(x, y)
        c.rotate(45)
        c.rect(-r, -r, r*2, r*2, fill=1, stroke=0)
        c.restoreState()
    else:
        c.circle(x, y, r, fill=1, stroke=0)


def series(points, color, shape):
    for (x, y), (u, v) in zip(points, points[1:]):
        rule(x, y, u, v, color, 1.6)
    for x, y in points:
        mark(x, y, color, shape)


def disk():
    page('DiskGeometry.pdf', 170, 'Disk for T = 3 and the protected half-strip')
    # In these coordinates z=0 goes to s=3 and z=1 is excluded.
    x0, y0, r = 92, 86, 75
    c.setFillColor(HexColor('#F6DBC4'))
    c.setStrokeColor(HexColor(navy))
    c.setLineWidth(1.2)
    c.circle(x0, y0, r, stroke=1, fill=1)
    c.setFillColor(HexColor('#D8EFEC'))
    c.setStrokeColor(HexColor(teal))
    c.circle(x0+r/6, y0, 5*r/6, stroke=1, fill=1)
    rule(x0-r-8, y0, x0+r+9, y0, muted)
    rule(x0, y0-r-5, x0, y0+r+5, muted)
    text(x0+10, 163, 'Im z', muted, 8)
    text(182, y0+4, 'Re z', muted, 8, 'mid')
    mark(x0, y0, navy, r=2.2)
    text(x0-6, y0-11, '0', navy, 8)
    text(x0-r-10, y0-11, '-1', navy, 8)
    text(x0+r-9, y0-11, '1', navy, 8)
    # s=3/4 goes to z= -9/11.
    mark(x0-9*r/11, y0, orange, 'diamond', 2.3)
    mark(x0+r/6, y0, teal, 'circle', 1.85)
    text(x0+r/6+4, y0+4, '1/6', teal, 8)
    text(202, 145, 'The disk at center T = 3', navy, 11, bold=True)
    rule(202, 135, 431, 135)
    text(202, 117, 'Protected crescent', orange, 9.6, bold=True)
    text(202, 104, '1/2 < Re s < 1. A strip zero cannot be a', navy)
    text(202, 92, 'root of the cancelling polynomial.', navy)
    text(202, 70, 'Allowed disk', teal, 9.6, bold=True)
    text(202, 57, 'Re s at least 1. Center 1/6, radius 5/6.', navy)
    text(202, 45, 'The common boundary point 1 is excluded.', navy)
    mark(205, 23, orange, 'diamond', 2.3)
    text(214, 20, 'Test location s = 3/4 maps to z = -9/11.', muted, 8.6)
    c.save()


def alphabet():
    page('Alphabet.pdf', 179, 'Number of instructions for one to twelve seam heights')
    rows = data['alphabet']
    assert [a['m'] for a in rows] == list(range(1, 13))
    x = lambda m: 31+(m-1)*25.1
    y = lambda n: 28+4.9*n
    text(4, 166, 'Distinct instructions or pieces', navy, 9.5, bold=True)
    for n in range(0, 26, 5):
        rule(25, y(n), 314, y(n))
        text(18, y(n)-3, str(n), muted, 8, 'right')
    for row in rows:
        text(x(row['m']), 15, str(row['m']), muted, 8.2, 'mid')
    for key, color, shape, label, offset in [
        ('flat', navy, 'diamond', 'Flat instructions', 0),
        ('pieces', orange, 'square', 'Tested library', 2),
        ('ordered', teal, 'circle', 'Ordered digits', -3)
    ]:
        pts = [(x(row['m']), y(row[key])) for row in rows]
        series(pts, color, shape)
        xp, yp = pts[-1]
        rule(xp+5, yp, 320, yp+offset, color, .8)
        text(324, yp+offset-3, f"{rows[-1][key]}   {label}", color, 8.5, bold=True)
    text(171, 1.5, 'Number of positive seam heights, m', navy, 8.6, 'mid')
    c.save()


def reversal():
    page('WordCost.pdf', 187, 'Price of the open sign word divided by its comparator')
    rows = [a for a in data['reversals'] if a['mode'] == 'open']
    assert [a['n'] for a in rows] == [3,9,33,129,513,2049]
    x = lambda i: 42+54*i
    y = lambda ratio: 33+38*(3+math.log10(ratio))
    text(3, 175, 'Energy ratio on a logarithmic scale', navy, 9.5, bold=True)
    for t in [.001, .01, .1, 1]:
        rule(36, y(t), 318, y(t), muted if t == 1 else line, 1 if t == 1 else .6)
        text(31, y(t)-3, f'{t:g}', muted, 8.2, 'right')
    for i, row in enumerate(rows):
        text(x(i), 20, f"{row['n']:,}", muted, 8.3, 'mid')
    for key, color, shape, label in [
        ('early', orange, 'square', 'Original words'),
        ('late', teal, 'circle', 'Self-convolutions')
    ]:
        pts = [(x(i), y(float(a[key]))) for i,a in enumerate(rows)]
        series(pts, color, shape)
        xp, yp = pts[-1]
        rule(xp+5, yp, 324, yp, color)
        text(328, yp-2, label, color, 8.9, bold=True)
        text(328, yp-14, f"{float(rows[-1][key]):.5g} at 2,049", color, 8.1)
    text(321, y(1)-8, 'Equal cost', muted, 8.4)
    text(176, 4, 'Number of signs in each original word', navy, 8.6, 'mid')
    c.save()


if __name__ == '__main__':
    disk()
    alphabet()
    reversal()
