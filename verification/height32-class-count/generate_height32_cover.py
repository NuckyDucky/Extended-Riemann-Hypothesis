"""Generate height-32 certificate tables and a complete right-half cover.

The Python search uses the same outward integer intervals as Gauss23Cover.
The generated Lean sources verify the tables and every selected covering cell.
"""

import argparse
from functools import lru_cache
from math import factorial
from fractions import Fraction
from pathlib import Path
import re


SCALE = 10**24
HI_SCALE = 10**30
MARGIN = 172
ZERO = ((0, 0), (0, 0))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[1], a[1] - b[0]


def mul(a, b, scale=SCALE):
    endpoints = [x * y for x in a for y in b]
    return min(endpoints) // scale, -(-max(endpoints) // scale)


def ratio(n, d, scale=SCALE):
    return n*scale//d, -(-n*scale//d)


def phase_box(m, n, d, scale=SCALE):
    phase_scale = 2**192
    term = phase_scale, 0
    re_part = im_part = 0
    for k in range(1,41):
        re_part += term[0]
        im_part += term[1]
        re, im = term
        term = (-m*n*im)//(d*512*k), (m*n*re)//(d*512*k)
    for _ in range(9):
        re_part, im_part = ((re_part**2-im_part**2)//phase_scale,
                            (2*re_part*im_part)//phase_scale)
    return tuple((lo-1,hi+1) for lo,hi in (ratio(re_part,phase_scale,scale),ratio(im_part,phase_scale,scale)))


def exact_tables(source, m):
    quadrature = (source / "Gauss24PanelTable.lean").read_text(encoding="utf-8")
    quadrature = quadrature.split("def gauss24Table",1)[1].split("]",1)[0]
    offsets = [int(x) for x in re.findall(r"\((-?\d+), \d+\)", quadrature)]
    amplitudes = (source / "Gauss23AmplitudeCache.lean").read_text(encoding="utf-8")
    amplitudes = amplitudes.split("private def gauss23AmplitudeTable",1)[1].split("def gauss23CachedAmplitudeBox",1)[0]
    amplitudes = [tuple(map(int,p)) for p in re.findall(r"⟨(-?\d+), (-?\d+)⟩", amplitudes)]
    if len(offsets) != 24 or len(amplitudes) != 384:
        raise ValueError("historical nodes or amplitude table changed")
    denom = 8 * 10**30
    weights = []
    values = [(0,0) for _ in range(37)]
    for j in range(16):
        row = []
        for i, shift in enumerate(offsets):
            num = (2*j+1)*10**30+shift
            amp = tuple(2*x for x in amplitudes[24*j+i])
            phase = phase_box(m,num,denom)
            weight = mul(amp,phase[0]), mul(amp,phase[1])
            row.append(weight)
            for k in range(37):
                power = ratio(num**k,denom**k*factorial(k))
                values[k] = add(values[k],mul(weight[k%2],power))
        weights.append(row)
    return weights, [(v,(0,0)) if k%2 == 0 else ((0,0),v) for k,v in enumerate(values)]


def high_precision_tables(source, m):
    quadrature = (source / "Gauss24PanelTable.lean").read_text(encoding="utf-8")
    quadrature = quadrature.split("def gauss24Table",1)[1].split("]",1)[0]
    nodes = [tuple(map(int,p)) for p in re.findall(r"\((-?\d+), (\d+)\)", quadrature)]
    intervals = (source / "DedekindDiscriminant23GaussIntervals.lean").read_text(encoding="utf-8")
    ints = intervals.split("private def gauss23ThetaCoefficient",1)[1].split(".getD",1)[0]
    theta = [int(x) for x in re.findall(r"-?\d+",ints.split("[",1)[1])]
    if len(nodes) != 24 or len(theta) != 65:
        raise ValueError("historical quadrature or theta polynomial changed")
    scale = HI_SCALE

    def divide(box, d):
        return box[0]//d, -(-box[1]//d)

    def exp_box(box):
        small = divide(box,128)
        h = (0,0)
        for k in range(31,-1,-1):
            h = add(ratio(1,factorial(k),scale),mul(small,h,scale))
        h = h[0]-1,h[1]+1
        for _ in range(7):
            h = mul(h,h,scale)
        return h

    a = 445815737633141664182226312842035173730
    alpha = ratio(a,2**128,scale)[0], ratio(a+1,2**128,scale)[1]
    denom = 8*10**30
    weights = []
    values = [(0,0) for _ in range(37)]
    for j in range(16):
        row = []
        for shift, wg in nodes:
            num = (2*j+1)*10**30+shift
            half = exp_box(divide(ratio(num,denom,scale),2))
            heat = exp_box(sub((0,0),mul(alpha,mul(half,half,scale),scale)))
            density = (0,0)
            for c in reversed(theta):
                density = add((c*scale,c*scale),mul(heat,density,scale))
            amp = mul(mul(ratio(wg,denom,scale),half,scale),density,scale)
            phase = phase_box(m,num,denom,scale)
            weight = tuple(mul(tuple(2*x for x in amp),b,scale) for b in phase)
            row.append(weight)
            for k in range(37):
                power = ratio(num**k,denom**k*factorial(k),scale)
                values[k] = add(values[k],mul(weight[k%2],power,scale))
        weights.append(row)
    rounded = [divide(v,scale//SCALE) for v in values]
    return weights, [(v,(0,0)) if k%2 == 0 else ((0,0),v) for k,v in enumerate(rounded)]


def cadd(a, b):
    return add(a[0], b[0]), add(a[1], b[1])


def cmul(a, b):
    return sub(mul(a[0], b[0]), mul(a[1], b[1])), add(mul(a[0], b[1]), mul(a[1], b[0]))


def polynomial_box(values, m, slope, rect):
    l, r, b, t = rect
    def point(s):
        v = s * SCALE // 64
        return v, v

    center = point(l + r - 32), point(b + t - 64 * m)
    offset = ((l-r)*SCALE//64, (r-l)*SCALE//64), ((b-t)*SCALE//64, (t-b)*SCALE//64)
    z = cadd(center, offset)
    value = linear = remainder = ZERO
    for k in range(35, -1, -1):
        coefficient = values[k]
        if slope:
            coefficient = tuple(tuple((k+1)*v for v in box) for box in values[k+1])
        value, linear, remainder = (
            cadd(coefficient, cmul(center, value)),
            cadd(value, cmul(center, linear)),
            cadd(linear, cmul(z, remainder)),
        )
    return cadd(cadd(value, cmul(offset, linear)), cmul(cmul(offset, offset), remainder))


def clearance(box, imaginary, positive):
    a, b = box[imaginary]
    return a if positive else -b


def boolean(x):
    return str(x).lower()


def find_cover(values_by_height):
    @lru_cache(maxsize=None)
    def find_rectangle(m, mode, l, r, b, t):
        box = polynomial_box(values_by_height[m], m, mode is not None, (l, r, b, t))
        directions = [(i,p) for i in (False,True) for p in (False,True)] if mode is None else [(True,mode)]
        choices = [(clearance(box,i,p), i,p) for i,p in directions]
        gap, imaginary, positive = max(choices)
        if gap > MARGIN:
            return f".leaf {boolean(imaginary)} {boolean(positive)}", gap
        for real_axis in sorted((True,False), key=lambda x: r-l if x else t-b, reverse=True):
            low, high = (l,r) if real_axis else (b,t)
            if high-low < 2:
                continue
            cut = (low+high)//2
            row1, row2 = ((l,cut,b,t), (cut,r,b,t)) if real_axis else ((l,r,b,cut), (l,r,cut,t))
            first = find_rectangle(m, mode, *row1)
            second = find_rectangle(m, mode, *row2) if first else None
            if first and second:
                name = "splitReal" if real_axis else "splitImaginary"
                return f".{name} {cut} ({first[0]}) ({second[0]})", min(first[1],second[1])
        return None

    def find_cell(m, lo, hi):
        a = find_rectangle(m, None, 16, 28, lo, hi)
        if a:
            return f".nonvanishing ({a[0]})", 0, a[1]
        left = polynomial_box(values_by_height[m], m, False, (16,16,lo,lo))
        right = polynomial_box(values_by_height[m], m, False, (16,16,hi,hi))
        for sign in (False,True):
            ends = min(clearance(left,False,sign),clearance(right,False,not sign))
            if ends <= MARGIN:
                continue
            slope = find_rectangle(m, sign, 16,20,lo,hi)
            exterior = find_rectangle(m, None, 20,28,lo,hi)
            if slope and exterior:
                return f".crossing {boolean(sign)} ({slope[0]}) ({exterior[0]})", 1, min(ends,slope[1],exterior[1])
        return None

    @lru_cache(maxsize=None)
    def segment(m, lo, end):
        if lo == end:
            return ()
        for hi in range(end,lo,-1):
            cell = find_cell(m, lo, hi)
            if cell is None:
                continue
            rest = segment(m, hi, end)
            if rest is not None:
                return ((m,lo,hi,*cell),) + rest
        return None

    lower = segment(31,992,1008)
    upper = segment(32,1008,1024)
    if lower is None or upper is None:
        for m,low,high in [(31,992,1008),(32,1008,1024)]:
            for lo in range(low,high):
                if find_cell(m,lo,lo+1) is None:
                    print('unit failure',m,lo,polynomial_box(values_by_height[m],m,False,(16,16,lo,lo+1)))
        for lo,hi in [(996,999),(997,999),(997,1000),(997,1001),(996,1000)]:
            print('crossing',lo,hi,find_cell(31,lo,hi),find_rectangle(31,False,16,20,lo,hi),
                  find_rectangle(31,None,20,28,lo,hi))
        raise ValueError(f"Could not close segment(s): height 31 {lower is not None}, height 32 {upper is not None}")
    return lower + upper


def emit_table(m, values, weights):
    return f"""import Gauss23Height32Precision

namespace FieldTarget
open DottieOriented.NativeSpectrum.MellinFixed
open Height32Hi (roundComplex roundValue_contains)

private def values : Array ComplexBox := #[
{values}]

def gauss23Height32HiValues{m} (k : ℕ) : ComplexBox := values.getD k ComplexBox.zero

private def weights : Array (Array (Height32Hi.Box × Height32Hi.Box)) := #[
{weights}]

private def tableWeight (j : Fin 16) (i : Fin 24) : Height32Hi.Box × Height32Hi.Box :=
  (weights.getD j.val #[]).getD i.val (Height32Hi.constant 0, Height32Hi.constant 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem weights_eq (j : Fin 16) :
    ∀ i : Fin 24, tableWeight j i = Height32Hi.gauss23PreciseWeightBox {m} j i := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem values_eq (k : Fin 37) :
    gauss23Height32HiValues{m} k.val = roundComplex (Height32Hi.gauss23SharedValueCoefficient tableWeight k.val) := by
  fin_cases k <;> decide +kernel

theorem gauss23_height32_hi_values_at_{m}_contain (k : ℕ) (hk : k ≤ 36) :
    ComplexBox.Contains (gauss23Height32HiValues{m} k) (gauss23CenteredCoeff false {m} k) := by
  rw [values_eq ⟨k, by omega⟩]
  exact roundValue_contains (by decide : {m} ≤ 64) tableWeight weights_eq k

#print axioms FieldTarget.gauss23_height32_hi_values_at_{m}_contain

end FieldTarget
"""


def emit_count(cells):
    centers = ", ".join(str(c[0]) for c in cells)
    cuts = ", ".join(str(x) for x in [c[1] for c in cells]+[cells[-1][2]])
    covers = ",\n  ".join(c[3] for c in cells)
    increment = sum(c[4] for c in cells)
    n = len(cells)
    return f"""import DedekindDiscriminant23ThirtyOneCount
import Gauss23Height32HiValues31
import Gauss23Height32HiValues32
import Gauss23RightHeightError

/-! Directed interval extension of the actual discriminant-23 class count. -/

namespace FieldTarget

open ArtinPrimitiveRootsConjecture DottieOriented.NativeSpectrum.MellinFixed

private def cuts : Array ℤ := #[{cuts}]
private def cut (k : ℕ) : ℤ := cuts.getD k 1024
private noncomputable def height (k : ℕ) : ℝ := (cut k : ℝ) / 32
private def centers : Array ℕ := #[{centers}]
private def center (k : ℕ) : ℕ := centers.getD k 32

private def covers : Array Gauss23RightCellCover := #[
  {covers}
]

private def cover (k : ℕ) : Gauss23RightCellCover := covers.getD k (.nonvanishing (.leaf false false))

private def values (m : ℕ) : ℕ → ComplexBox :=
  if m = 31 then gauss23Height32HiValues31 else gauss23Height32HiValues32

private theorem values_contain (m : ℕ) (hm₀ : 31 ≤ m) (hm₁ : m ≤ 32) (j : ℕ) (hj : j ≤ 36) :
    ComplexBox.Contains (values m j) (gauss23CenteredCoeff false (m : ℝ) j) := by
  interval_cases m
  · simpa [values] using gauss23_height32_hi_values_at_31_contain j hj
  · simpa [values] using gauss23_height32_hi_values_at_32_contain j hj

private def checkCell (k : ℕ) : Bool :=
  (cover k).check 32 172 (values (center k)) (center k) (cut k) (cut (k + 1))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem cells_checked (k : Fin {n}) : checkCell k.val = true := by
  fin_cases k <;> decide +kernel

private theorem center_bounds (k : Fin {n}) : 31 ≤ center k.val ∧ center k.val ≤ 32 := by
  fin_cases k <;> decide +kernel

private theorem cell_increment (k : ℕ) (hk : k < {n}) :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement
      (height k) (height (k + 1)) (cover k).increment := by
  have hm := center_bounds ⟨k, hk⟩
  apply Gauss23RightCellCover.sound 32 172 (values (center k)) (center k)
    (values_contain _ hm.1 hm.2) (cut k) (cut (k + 1)) _ _ (cells_checked ⟨k, hk⟩)
  intro slope w hx ht hnear
  have h := gauss23_right_centeredTaylor_error_of_height_ceiling (T := 32) 25 9
    (by norm_num) (by norm_num) slope (center k : ℝ) hx.1 hx.2 ht hnear
  exact h.trans_le (by norm_num [gauss23RightErrorBudget, scale, Nat.factorial])

theorem discriminant23_strip_increment_to_thirty_two :
    discriminant23CharacterCountingFunction.HasStripZeroIncrement 31 32 {increment} := by
  have h := discriminant23CharacterCountingFunction.hasStripZeroIncrement_of_mesh height
    (fun k ↦ (cover k).increment) {n} cell_increment
  have hStart : height 0 = 31 := by norm_num [height, cut, cuts]
  have hEnd : height {n} = 32 := by norm_num [height, cut, cuts]
  have hCount : (∑ k ∈ Finset.range {n}, (cover k).increment) = {increment} := by decide +kernel
  simpa only [hStart, hEnd, hCount] using h

theorem discriminant23_character_counts_at_thirty_two :
    discriminant23CharacterCountingFunction.stripZeroCount 32 (fun _ ↦ True) = {42+2*increment} ∧
      discriminant23CharacterCountingFunction.stripZeroCount 32 (fun w ↦ w.re = 1 / 2) = {42+2*increment} := by
  have h := discriminant23_strip_increment_to_thirty_two
  constructor
  · rw [h _ (fun _ _ ↦ trivial), discriminant23_character_counts_at_thirty_one.1]
  · rw [h _ (fun _ e ↦ e), discriminant23_character_counts_at_thirty_one.2]

theorem discriminant23_character_line_through_thirty_two {{w : ℂ}}
    (hx₀ : 0 < w.re) (hx₁ : w.re < 1) (hy : |w.im| ≤ 32)
    (hz : discriminant23CharacterFold w = 0) : w.re = 1 / 2 := by
  have hCount := discriminant23_character_counts_at_thirty_two
  exact (discriminant23CharacterCountingFunction.stripCounts_equal_iff 32).mp
    (hCount.1.trans hCount.2.symm) w hx₀ hx₁ hy hz

end FieldTarget

#print axioms FieldTarget.discriminant23_strip_increment_to_thirty_two
#print axioms FieldTarget.discriminant23_character_counts_at_thirty_two
#print axioms FieldTarget.discriminant23_character_line_through_thirty_two
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="historical dedekind-mixed-theta source directory")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    owner = (args.source / "Gauss23PreciseHeight31Values.lean").read_text(encoding="utf-8")
    data = owner.split("private def values : Array ComplexBox := #[",1)[1].split("]",1)[0]
    weights = owner.split("private def weights : Array (Array (Box × Box)) := #[",1)[1].split("set_option",1)[0]
    pattern = r"⟨(-?\d+), (-?\d+)⟩"
    w31, v31 = exact_tables(args.source,31)
    if [x for pair in v31 for x in pair] != [tuple(map(int,p)) for p in re.findall(pattern,data)]:
        raise ValueError("height-31 control: all 37 published coefficient intervals must match")
    if [x for row in w31 for pair in row for x in pair] != [tuple(map(int,p)) for p in re.findall(pattern,weights)]:
        raise ValueError("height-31 control: all 384 published complex weights must match")
    def emit_pair(pair):
        return ", ".join(f"⟨{lo}, {hi}⟩" for lo,hi in pair)

    err = Fraction(1,10**23) + 20880*Fraction(11,4)**25*Fraction(1,6)**48 + \
        6960*Fraction(11,4)**9/10**30 + 8352*2*Fraction(5,2)**36/factorial(36)
    if err >= Fraction(MARGIN, SCALE):
        raise ValueError("analytic error bound exceeds chosen margin")
    values = {}
    for m in (31,32):
        weights, values[m] = high_precision_tables(args.source,m)
        v_text = "".join(f"  ⟨{emit_pair(pair)}⟩,\n" for pair in values[m])
        w_text = "".join("  #[\n" + "".join(f"    ({emit_pair(pair)}),\n" for pair in row) + "  ],\n" for row in weights)
        output = emit_table(m, v_text, w_text)
        (args.out / f"Gauss23Height32HiValues{m}.lean").write_text(output, encoding="utf-8")
    cells = find_cover(values)
    (args.out / "DedekindDiscriminant23ThirtyTwoCount.lean").write_text(emit_count(cells), encoding="utf-8")
    for m,lo,hi,cover,count,margin in cells:
        print(f"{m=} interval=[{lo},{hi}]/32 {count=} clearance={margin} {cover}")
    print(f"positive increment={sum(c[4] for c in cells)}; lowest raw clearance={min(c[5] for c in cells)}; allowance={MARGIN}")


if __name__ == "__main__":
    main()
