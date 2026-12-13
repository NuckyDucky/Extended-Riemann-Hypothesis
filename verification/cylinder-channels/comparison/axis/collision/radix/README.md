# One residue for both cylinder coordinates

This version keeps the [signed proof](../README.md) and changes the two ends of its digit construction. [AxisRadix](source/AxisRadix.lean) proves the improved width bounds. [AxisLedger](source/AxisLedger.lean) uses them to start the digit induction and close its final read. The [replay](evidence/replay.log) is for `FieldTarget.AxisSigned.supplied_erh` in this separate build. Its target is unchanged.

The [two-input proof](interfaces/README.md) isolates the mirror and crossing estimates. The [vertical transport proof](strip/README.md) supplies both and removes the general flat-width construction from the closed theorem. Its [kernel replay](strip/evidence/replay.log) checks the same field statement.

The [integer mask proof](square/README.md) keeps the binary tables and reduces one coefficient per column. Its [kernel replay](square/evidence/replay.log) checks the closed field theorem after removing the intermediate complex approximation and table conversion.

The [finite phase proof](phase/README.md) uses a weighted sum on a residue grid to sharpen both the integer test and the coefficient bound for crossing masks. Its [replay](phase/evidence/replay.log) checks the same field statement.

## Encode first, lift once

Fix a digit prime with underlying rational prime $q$, log cost $c$ and width constant $C>0$. Let $x$ and $y$ be residues modulo $q^m$ and $q^e$, using their least nonnegative representatives. Form

$$
z=x+q^m y,\qquad 0\le z<q^{m+e}.
$$

Lift $z$ once using the representative map at precision $m+e$. Reducing the lift at precision $m$ gives $x$. The full reduction has value exactly $z$, so equality of two lifts implies equality of both coordinates. The lemmas `prefix_read`, `packed_read` and `separate` prove these statements for arbitrary natural depths, including zero.

For example, with $q=5$, $m=2$, $e=1$, $x=17$, $y=3$, the combined residue is $92$ modulo $125$. Its remainder modulo $25$ is $17$ and the quotient is $3$. This is an example of the encoding alone.

The representative already has log width at most $(m+e)c+C$. At the auxiliary depth $e=\lfloor\sqrt{\log m}\rfloor$, `saving` relates that bound to the scheduled allowance,

$$
(m+e)c+2C+\log 2
  =\underbrace{(m+e)c+C}_{\text{one lift}}+(C+\log 2).
$$

The gain in this upper bound is strictly positive. The independent label coordinates still give the product price calculation, and the low read still recovers the first coordinate. The proof uses the tighter bound inside the original schedule.

## Close the read

At full depth $N$ subtract the sum of the three lifted shares from the accumulator. Reduction modulo the digit ideal gives zero, so division by its generator produces an integral carry. After subtracting $Nc$, the two log-width contributions are bounded by $u+2$ and $C+\log 3$, where $u\ge0$ is the schedule slack. The enclosing maximum satisfies

$$
\max(u+2,C+\log 3)\le u+\max(2,C+\log 3).
$$

The new log-width allowance for the carry is

$$
u+\max(2,C+\log 3)+C+\log 2.
$$

[The exact difference](source/AxisRadix.lean) from the previous allowance is $\min(2,C+\log 3)>0$. The lemma `close_bound` proves the usable estimate for general $t$ in place of $\log 3$. The lemma `rebate` measures its improvement when $t\ge0$. The final proof uses `close_bound`. Comparing the two allowances is a separate check. A smaller log-width bound need not change the number of lattice points at a particular scale.

## What changed in the proof

| Build | OpenAI imports | OpenAI modules reached | OpenAI declarations reached | All declarations reached |
|---|---:|---:|---:|---:|
| [FocusedCylinder](../../../positive/README.md) | 1,003 | 914 | 21,049 | 167,132 |
| [Signed](../evidence/report.json) | 870 | 836 | 19,403 | 165,134 |
| [Packed](evidence/report.json) | 868 | 834 | 19,359 | 165,138 |

The packed version removes `DigitSum.Diagonal` and `DigitSum.Carry` from both the imports and the theorem closure. No OpenAI modules are added. The new proof keeps every one of the 43 named routes in the signed proof and checks 10 additional paths. There are 189 named exclusions. The two builds use the same root name in **separate** environments and have separate replay receipts.

The 834 OpenAI modules divide into 494 used only to supply the witnesses, 72 used only to infer the all-field result from the criterion, and 268 shared. The implication still reaches all 148,375 declaration names in the [standalone build](../evidence/receiver.json). In the previous signed build, `DigitSum.Carry` contributed the generated equation `gain.eq_1` to the implication. Lean generates that equation in `OrbitContext` in the packed build. This change of defining module explains why the implication uses 340 OpenAI modules in the packed build and 341 in the preceding signed build. The complete proof also reaches the new carry bound through `OrbitContext.Block.realize`.

Of the 494 specific to witness construction, 239 enter only through `AxisResonance.digit`, 145 only through `AxisPrice.at_embedding`, 20 only through `OrbitContext.from_circuits`, and 6 only through `hasDigitPrimes`. The other 84 enter through multiple direct references from `AxisCollision.wins`. A substitute for any of these calls must be measured on its own proof graph.

## Reproduce

Run in this directory. The default command checks the recorded evidence. The path commands show which Lean theorem bodies connect each improvement to the final statement. Of the 834 module paths, 824 follow theorem bodies throughout and 10 use a more general kernel reference, which can come from a type or definition.

```sh
python -B -X utf8 verify_radix.py
python -B -X utf8 verify_radix.py --path AxisRadix.packed_read
python -B -X utf8 verify_radix.py --path AxisRadix.close_bound
```

For an independent build, use the [same pinned toolchain and suppliers](../../README.md) and a new directory. The `--build` option includes the complete trust-zero replay.

```sh
python -B -X utf8 verify_radix.py --upstream /path/to/math/lean --prepare /path/to/work --build
```

The [source manifest](evidence/manifest.json) tracks the changes to `OrbitContext` and the [build record](evidence/build.json) checks all seven affected modules. This version retains the independent-coordinate price identities, the zero-residue argument, and parts of the ledger from [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../UPSTREAM-LICENSE). The [dependency report](evidence/report.json) counts defining modules. Adapted arguments remain credited even when the original module is absent.
