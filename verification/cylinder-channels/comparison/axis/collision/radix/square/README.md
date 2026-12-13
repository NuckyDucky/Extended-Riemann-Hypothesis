# A common residue for each crossing column

[AxisSquareERH](AxisSquareERH.lean) proves `FieldTarget.AxisSquare.supplied_erh` for every number field. The new step starts with the rational prices of the two ways of pairing adjacent sites of a square. It keeps the integer tables when comparing these prices with the crossing. It uses the same diagonal obstruction and [vertical transport](../strip/README.md) as the preceding closed proof.

## Why a residue works

Suppose every four-site rational price has a tree metric. For every such price, one of the two adjacent pairings then costs at least as much as the crossing. The choice can depend on the price. OpenAI’s comparison theorem and its bounded test on masks give a short list of columns. Every sufficiently small functional that kills this list must kill the crossing as well. [AxisLocalPrice](AxisLocalPrice.lean) makes the contrapositive precise.

At width $w>0$, write the crossing as the integer column $Y(a,b,c,d)=[a=c][b=d]$. There are $N=2^{4w}$ entries. [AxisTables](AxisTables.lean) proves that a product of masks is again a mask. When a product of integer factors takes only values zero and one, replacing each factor by the indicator of its support preserves the product. We can therefore compute each column $W_j$ with four binary tables. The two internal widths satisfy $u+v\le w$, so a column entry has absolute value at most $B=2^{2w}$.

[AxisMesh](AxisMesh.lean) treats a general integer dictionary, including repeated columns. Use the subgroup
$$
  \Gamma=D^{-1}W\mathbb Z^r+Q\mathbb Z^N .
$$
A dual vector $y$ with $|y_i|\le H$ has $Qy$ integral and $y\cdot W_j\in D\mathbb Z$. If $NHB<D$, all those pairings vanish. The test on masks now gives $y\cdot Y=0$. Real lattice transference gives an approximation with error at most $N^2/H$ in each entry.

There is no need to bound the coefficients in that first approximation. Write $a_j=c_j+QD t_j$ with $0\le c_j<QD$. The discarded part is exactly $QWt$, an integral multiple of $Q$ at every entry. **One residue per column works simultaneously at every entry.** The scale factor $c_j$ enters only its first table, leaving the number of columns unchanged.

For precision $A$, take $Q=2^{Aw}$, $H=2^{(A+8)w}$ and $D=2^{(A+15)w}$. Then $NHB=2^{(A+14)w}<D$. The test uses height $QH=2^{(2A+8)w}$ and the output satisfies
$$
  \left|Y_i-D^{-1}\sum_j c_j W_{ji}-Qz_i\right|\le 2^{-Aw},
  \qquad 0\le c_j<2^{(2A+15)w}.
$$
This is a modular approximation. The integers $z_i$ may differ across entries. OpenAI’s diagonal crossing theorem rules out the resulting family of approximations. That gives a non-tree price, then a plane price, then the price laws used by the signed cylinder proof.

## A small calculation

For $w=1$ and $A=1$, we have $N=16$, $B=4$, $Q=2$, $H=512$, and $D=65536$. A column coefficient $a=-1$ becomes $c=131071$. Replacing $-W/65536$ by $131071 W/65536$ changes the vector by $2W$, so every residue modulo 2 stays put. This works even if the entries of $W$ vary.

## Checks and scope

| Closed Lean proof | OpenAI imports | OpenAI defining modules reached | All declarations reached |
|---|---:|---:|---:|
| [Packed cylinder](../evidence/report.json) | 868 | 834 | 165,138 |
| [Vertical transport](../strip/evidence/report.json) | 819 | 781 | 164,587 |
| [Integer columns](evidence/report.json) | 804 | 763 | 163,527 |

The last change removes 18 defining modules and 15 imports, adding no OpenAI modules. Ten of the eleven previously used `Tensor.Robust` modules disappear. `Robust.Spec`, `Tropical.Laws` and `Tropical.Separation` still occur in the proof. `Tropical.Object`, `Tropical.Simulation` and `Tropical.Trajectory` remain imports with no reached declarations. The same 74 diagonal and 39 mirror modules still occur.

[The driver](SquarePaths.lean) checks the exact all-field statement. The [report](evidence/report.json) records 91 paths through theorem bodies and 209 excluded names. The [empty-kernel replay](evidence/replay.log) returns `BODY_EQUAL` with only `propext`, `Classical.choice` and `Quot.sound`. The [receipt](evidence/replay.json) checks 923 project and upstream objects against earlier builds and the [five new module replays](evidence/build.json).

Run these commands here. The last command needs the [pinned Lean toolchain and suppliers](../../../README.md). The checker regenerates `AxisSquareProof.lean` from [the two-input source](../interfaces/AxisInterfaces.lean) by substituting the new price construction and changing its imports.

```sh
python -B -X utf8 verify_square.py
python -B -X utf8 verify_square.py --path AxisMesh.residues
python -B -X utf8 verify_square.py --path AxisLocalPrice.nonTree
python -B -X utf8 verify_square.py --upstream /path/to/math/lean --prepare /path/to/work --build
```

The price comparison, mask tests, real transference, passage to plane prices, and diagonal obstruction use [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../UPSTREAM-LICENSE). The module counts measure this compiled proof. They include no claim that a change of file proves mathematical independence.
