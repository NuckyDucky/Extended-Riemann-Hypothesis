# Signed circles selected by Dottie height

If the marked-height inverse takes an input $w$, it selects the height $T=\mathrm{Im}\thinspace w+1/512$ and puts $w$ in the closed measuring disk of radius $31/2048$ at that height. Its domain is $1/2+1/2048\le\mathrm{Re}\thinspace w\le1/2+63/2048$ and $T_D-10^8\le T\le T_D+10^8$. [Height selection](../../lean-ideal73/DottieMarkedHeight.lean)

If I give each selected height a positive scale $S(T)$ and a model $H_T$, the signs needed on its outer circle are

$$
\mathrm{Im}\thinspace H_T(z)\le-190(\mathrm{Re}\thinspace z-1/2)S(T),
\qquad
\mathrm{Im}(\mathrm{archivedMellin}(z)-H_T(z))
 \le189(\mathrm{Re}\thinspace z-1/2)S(T).
$$

Then Lean uses the closed disk directly. It gives a negative signed margin of at least $S(T)/2048$ at $w$, the positive margin at $1-\overline w$, and a nonzero Gaussian factor at $w$. If the ordinary zeta and beta readings are nonzero at that same $w$, the quartic reading is nonzero there. [Disk exclusion](../../lean-ideal73/ArchivedQuarticZeroTransport.lean) · [Composed Lean theorems](DottieHeightSignedCoverage.lean)

The variable-height estimates are the explicit hypothesis `hFamily`. The source replay imports the checked height selector and Gaussian transport from `lean-ideal73` on Lean 4.33.1. Both transitive axiom reports are recorded. [Replay and axiom output](dottie-height-signed-coverage-audit.txt)
