# From a negative grid to a set of visits

A negative grid on **three axes at height 108** tells us how to paint **one axis across six visits** at height 12. Use all 20 negative grids and you have exactly the labels for a full 20-axis design. The match is one-to-one. Here is the calculation for a single column.

| Observation | Start | First axis | Second axis | Third axis |
| --- | ---: | ---: | ---: | ---: |
| Mass $A+2B$ | 108 | 144 | 216 | 120 |
| Rise above the start | | 36 | 108 | 12 |
| 108 divided by rise | | 3 | 1 | 9 |
| Exponent of 3 | | 1 | 0 | 2 |

Put one star before the first bar, none before the second, and two before the third. In `*||**|` the bars fall at visits **2, 3, 6**. On this axis use phase 1 at those visits and phase 0 at the others.

The opening counts are $(36,36)$. The negative sign describes the [residual color](HelixShade.lean) recovered from the grid. It need not appear in the opening difference. To compute the label we use the opening pair and one paired measurement along each original axis. At the new height we keep to a single unknown ellipse throughout the visits.

## A second column

The factors $(1,3,3)$ give `|*|*|*`, hence visits **1, 3, 5**. Suppose the new factor on the first column is 3, on the second it is 2, and all other factors are 1. Visit 3 uses both axes. Visits 2 and 6 use the first column alone out of the pair. Only these last two can see a nonzero difference.

| Visit | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Axis labeled 236 | 0 | 1 | 1 | 0 | 0 | 1 |
| Axis labeled 135 | 1 | 0 | 1 | 0 | 1 | 0 |
| Count on A | 3,072 | 2,732 | 2,048 | 4,096 | 3,072 | 2,732 |
| Count on B | 3,072 | 2,730 | 2,048 | 4,096 | 3,072 | 2,730 |

The counts use all 20 columns, so every visit multiplies by ten of the axis primes. With residual coefficient 2, the two rows differ exactly where the labels predict.

## Every layer

For $d$ independent axes and any $k\ge0$ the negative class at height $4\cdot3^k$ has factors and color

$$
x_i=3^{v_i},\qquad b=3^{k-\sum v_i},\qquad u=-2b.
$$

Write $v_i$ stars and one bar for each axis in order. Put all remaining stars after the last bar. With visits numbered from one, bar $i$ lies at

$$
i + \sum_{j\le i} v_j.
$$

The distances recover the factors. The trailing stars recover the residual sign and magnitude. The [bar positions](HelixBarSet.lean) distinguish all the gap sequences. The [negative class](HelixNegativeBars.lean) fills every subset of size $d$ in $d+k$ positions. The [bijection](HelixPaintBijection.lean) works directly on observed grids.

Choose any two or more distinct negative grids to label the new axes. The [painted design](HelixPaintedPlan.lean) separates the scalar count functions at height 12 after suitable whole turns. In the middle layer, $d=\lfloor(d+k)/2\rfloor$, using all the labels gives the [largest possible dimension](HelixCapacity.md).

## The six visits with no extra turns

For the table, the [integer check](../prime-lists/helix_census.py) uses the bar positions as literal exponents 0 and 1. Across **924** distinct scalar functions, the six readings give **924** distinct answers using only **11** different count values. The check also reconstructs all labels on 24 small layers. The numerical test here uses the exact count formula. The [Lean proof](../../../lean437/scopes/helix-paint-bijection.json) above allows whole turns in general.

[When a single step is enough](HelixBinary.md) proves that the full middle layer needs no extra turns from five visits onward. The six readings above also have an explicit inverse.
