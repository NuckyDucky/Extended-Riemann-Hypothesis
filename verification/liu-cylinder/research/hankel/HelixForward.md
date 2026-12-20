# The least forward step

[Try the two visits](../../../../site/widgets/helix-two-visits/index.html) · [The two-query theorem](HelixAdaptive.md) · [Lean proof](HelixForward.lean) · [The explicit lattice shells](HelixForwardExample.lean)

The second visit can **continue from the first**. If two possible traces still agree at the selected location, the same smallest forward step distinguishes every different pair in that group.

## The 44,160 example

Start with either $906{,}826{,}752$ or $4{,}115{,}598{,}336$ and follow one of the two ellipses. Keep the two labels hidden. The exponents in the table are on $2,3,29$. Each row specifies a multiplier of the original integer.

| Exponents | First start, both counts | Second start, both counts |
| --- | ---: | ---: |
| $(0,0,0)$ | $(220,220)$ | $(220,220)$ |
| $(12,27,42)$ | $(44{,}160,44{,}160)$ | $(44{,}160,44{,}160)$ |
| $(12,27,43)$ | $(\mathbf{45{,}140},45{,}142)$ | $(45{,}144,\mathbf{45{,}140})$ |

At the first visit the shifted factors are $23,32,45$. Only $45$ is divisible by three, so the next multiplier is $29$. Changing just the exponents on $2$ and $3$, by any amounts, leaves the tie intact.

The two bold entries agree everywhere on this three-axis grid. There are three different functions in this group. The [Lean example](HelixForwardExample.lean) computes the two pairs at all the displayed locations, verifies the alternative return to $(0,0,1)$, and proves the permanent equality. The [integer calculation](../prime-lists/helix_census.py) checks the complete group against the other traces at height $660$.

## Why this forward step is least

At fixed positive height choose $j$ using the [phase selection theorem](HelixSelectPhase.lean). The single count at $j$ determines the mass profile and therefore all axis factors $x_i$. If two different traces $f,g$ have that same first count, their remaining coefficients differ. For any nonnegative increment $k$,

$$
f(j+k)\ne g(j+k)
\quad\Longleftrightarrow\quad
3\nmid x_i+j_i+k_i\quad\text{for every }i.
$$

Define $\delta_i=1$ where $3\mid x_i+j_i$ and $\delta_i=0$ elsewhere. Then $\delta$ works. Every successful increment $k$ satisfies $k_i\ge\delta_i$ on **each** axis. The corresponding prime multiplier divides every successful forward multiplier. An extra step on the wrong axis can erase the distinction again.

The [least-step theorem](HelixForward.lean) applies to any independent axes, any positive starting height and any prescribed first phase. Its minimality concerns distinct traces still tied after the first visit. Where just one trace remains, the first visit already settled the question.

[Lean scope](../../../lean437/scopes/helix-forward.json)

[Why two fixed visits never win](HelixFixedCost.md) gives the exact cost at every three-axis height and the possible residue patterns in every dimension.
