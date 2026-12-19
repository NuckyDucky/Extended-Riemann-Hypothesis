# One color remembers π

[Explore the 140 grids](../../../../site/widgets/helix-census/index.html) · [Read the counting argument](HelixCensus.md) · [Inspect the Lean limit](HelixColorPi.lean)

Start with the two integers $13\cdot174^2$ and $59\cdot174^2$. At either one, both ellipse counts are 36. Strip off the factors 2, 3 and 29. The differences become $-2$ and $+4$. Their signs give the diamond and circle in the drawing. A square means the residual difference is zero, so the counts agree throughout the grid.

On three axes and at height 108, the 140 possible grids split into **80 positive, 40 neutral and 20 negative**. That last count is $\binom63$. The same thing happens on every diagonal level.

## The exact three counts

Choose $d$ independent balanced prime directions. Count each entire grid once at height $4\cdot3^d$. For $d>0$ put $C_d=\binom{2d}d$. The counts by residual color are

| Mark | Residual difference | Number | At $d=3$ |
| --- | --- | ---: | ---: |
| Circle | positive | $(d+1)C_d$ | 80 |
| Square | zero | $(d+1)C_d/2$ | 40 |
| Diamond | negative | $C_d$ | 20 |

The number of circles equals twice the number of squares. If we know only whether the color ever appears, we can recover the number of diamonds by subtracting twice the permanently equal count from the count of grids that show color somewhere. For three axes the calculation is $100-2\cdot40=20$.

The sign in this table is the sign of the stripped integer's difference, which can be [recovered from grid readings](HelixShade.lean). It can differ from the sign observed at the start. The two tied examples have a zero reading at the start.

## Why stars and dividers appear

Take any level $4\cdot3^k$ for now. The parameters in the [classification](HelixColors.md) satisfy

$$
x_1\cdots x_d\,b\,c=2\cdot3^k,\qquad r=2b\chi(c).
$$

For a negative residual sign, $c$ must be 2. In fact $c$ is a divisor of $2\cdot3^k$ coprime to 3, and $\chi(c)=-1$. The remaining $d+1$ entries are powers of three whose exponents sum to $k$. Write their exponents as runs of stars separated by $d$ dividers. This gives $\binom{k+d}d$ choices.

For a positive sign, $c=1$. The factor two can go into any of the $d+1$ slots. For a zero sign choose the unique convention $c=3$, absorbing all further factors of three into $b$. This leaves $k-1$ stars and the same choice of slot for the two. There are no squares when $k=0$. Different representations of a zero color contribute only once.

At $k=d$, the count of words with one fewer star is $\binom{2d-1}d=C_d/2$ for $d>0$. The [divisor sums](HelixPrimeSums.lean), [binomial recurrence](HelixBinomial.lean), [permanent agreement count](HelixSplitCount.lean) and [sign classification](HelixShades.lean) establish the table arithmetically.

## One spoke of the drawing

Arrange the words for $d=3$ in complementary pairs by swapping every star with a divider. The word ending in a star has a spare factor of three in its last slot. Removing that final star gives the shorter word for a neutral pattern.

The alternating word `*|*|*|` has run lengths $(1,1,1,0)$. These give powers $(3,3,3,1)$. Doubling the last entry produces the height row $(3,3,3,2)$. For the diamond the stripped factorization is $b=1,c=2$. For the circle obtained by marking the last slot it is $b=2,c=1$. These are the original two starts in the opening paragraph.

The opposite word `|*|*|*` has powers $(1,3,3,3)$. It supplies another diamond, four circles and four squares. Together these two words give fourteen grids. [Lean checks all ten spokes](HelixWords.lean), including that the generated list is a permutation of the arithmetic list and the 140 infinite grids are distinct. The positions and angles are a display convention.

## Every positive dimension

The [general bijection](HelixSpokes.lean) works for every $d>0$. Start with a short word containing $d$ dividers and $d-1$ stars. Append a star and take the complement of the resulting word. This gives the two balanced words on the spoke. Exactly one ends in a star, so erasing its last character recovers the short word. There are $\binom{2d-1}{d}=C_d/2$ choices.

* Each balanced word gives a diamond and a circle for each of its $d+1$ slots.
* The short word gives one square per slot.

That gives $2+2(d+1)+(d+1)=3d+5$ marks per spoke. At $d=1$ there is one spoke with eight marks. At $d=6$ there are 462 spokes with 23 marks each.

The [word map](HelixSpelling.lean) records runs of stars. [Complementation and parsing](HelixComplement.lean) recover those runs from either word. [Packing](HelixPacking.lean) converts each run length to a power of three. [The marked slot](HelixSlot.lean) records the factor of two. The [three sign classes](HelixDictionary.lean) then cover the actual grids. Surjectivity and the matching finite sizes prove that every infinite grid has exactly one place in the drawing.

## Returning to the earlier Stirling limit

Let $c_d$ be the number of diamonds, or equivalently the above signed combination of populations for $d>0$. The approximation constructed from that count is

$$
P_d=\frac{1}{d(c_d/4^d)^2}.
$$

By [the exact count](HelixColorPi.lean), $c_d/4^d$ is precisely [Barnes.B](../../../../lean-ideal73/SuperZeta/Barnes.lean) from the earlier calculation. Hence $P_d$ agrees term for term with [binomialPi](MemeStirling.lean) and $P_d\longrightarrow\pi$. The [whole-population version](HelixPi.lean) uses $2T_d(2\cdot3^d)/(3d+5)$ in place of $c_d$. The prime directions can change with $d$ and can be taken above arbitrarily prescribed thresholds.

| Directions | Height | Grids | Diamonds | $P_d$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 12 | 8 | 2 | 4.000000000 |
| 2 | 36 | 33 | 6 | 3.555555556 |
| 3 | 108 | 140 | 20 | 3.413333333 |
| 4 | 324 | 595 | 70 | 3.343673469 |
| 5 | 972 | 2,520 | 252 | 3.302393550 |
| 6 | 2,916 | 10,626 | 924 | 3.275101041 |

The normalization imports the known binomial limit. The contribution of the grid calculation is its exact input, one class of observable patterns at each dimension. The fixed quartic value $\widehat\pi$ plays no role here.

## Reproduction

The pinned proof groups are [helix-shades](../../../lean437/scopes/helix-shades.json) and [helix-words](../../../lean437/scopes/helix-words.json). [The finite calculation](../prime-lists/helix_census.py) compares two enumerations through dimension six. Run it from the checkout root.

```sh
python -B verification/liu-cylinder/research/prime-lists/helix_census.py
```
