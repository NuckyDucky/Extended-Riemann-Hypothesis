# Application to the tent levels

[protect_level](TurnLevels.lean) applies [protect_all](../TurnBasket.lean) to every Synthesis23.level at every center and threshold, for $h\le1/10$. The shifts may be chosen separately for each level. This statement does not claim measurable shift selections or an integrated estimate.

[The field criterion](#local-sources) identifies the original selection with the no-root test. For a nonempty level of minimum $m$ and maximum $N$, the existing width bound gives $4N<5m$. Counting all integers from $m$ through $N$ gives $2|S|<m$ when $m\ge3$. If 2 occurs then $S=\{2\}$ and the first positive shift works by direct computation. The general finite-set theorem includes empty levels.

## Local sources

Lean 4.37.0 checked this specialization with the existing local research library. Like the [price supplement](../comparison/README.md), it uses dependencies outside the independent CI scope. The module requires TurnBasket and Mass23. Resolve the older determinant library ratio23/Twin in the Mass23 import chain, separately from the comparison directory's Twin. The relevant sources under work/alpoge-local-437 are quaternion-family/Conclusion.lean (PF.criterion), synthesis23/Levels.lean (level, support, fits) and residual23/Mass23.lean (width). The source and object hashes were verified against the local build receipts.

Published LF source SHA-256 is `ab4463a6e858555f579cd43dcc485ff3bd8779658df41f8f973be3cf52fa243e`.

Plane23.Patch23.protect_level depends on axioms: [propext, Classical.choice, Quot.sound]
