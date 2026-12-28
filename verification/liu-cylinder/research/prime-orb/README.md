# Prime Orb

This directory records a supported proof, a removal experiment and eight replacement stages in Lean 4.37.0. All stages keep the mathematical clients in view. The working comparison still uses the OpenAI tensor machinery. The graph of a proof is a way to locate its assumptions and suppliers. A graph cut alone does not prove the missing assertion.

[Read the short paper and the research system review](../../../../docs/preprints/2026-12-28/).

## Locate a proof

* The [offline explorer](Explorer.html) covers the 3,555 Tensor theorems and 8,455 project declarations reached from the historical price pair. Download the HTML and open it in a browser. The [ranking](Ranking.md) separates broad reuse from the effect of replacing a single proof. The [proof guide](Mapping.md) and [comparison table](PricePaths.tsv) give a text alternative.
* [Two finite schedules](comparison/OrbTight.lean) and [fixed-width descent](comparison/OrbDescent.lean) yield [integer separation](comparison/OrbInteger.lean). One fixed pair of rates works on every sufficiently late interval with lower endpoint $Y$ and upper endpoint $Y^{38/7}$. [The return to prices](comparison/OrbReturn.lean) includes twelve distinct widths in that interval.
* I now get [whole intervals](comparison/OrbDense.lean) of consecutive widths. For every fixed $H$ and rational $a/b>1$ with positive integer numerator and denominator, there are fixed $C,D$ with $D>0$ such that every sufficiently large $Y$ admits $Y\le q$ and $(Hq)^b\le Y^a$ with integer tests at every width in $[q,Hq]$. The [transfer to every width](comparison/OrbEvery.lean) allows a larger height.
* [The direct rational test](comparison/OrbDirectPair.lean) sends the integer separator to a dual ticket by interchanging two coordinates. The [signed digit expansion](comparison/OrbDigits.lean) and [parity argument](comparison/OrbParity.lean) give a [converse](comparison/OrbEquivalence.lean). Frequent integer separation is equivalent to the original four-site `NoCrossing` assertion. The current proof supplying the frequent widths uses the historical host and compression arguments.
* [Point erasures](comparison/OrbErasure.lean) cost one extra column each. [Tiling a surviving rectangle](comparison/OrbTile.lean) allows whole [rows and columns](comparison/OrbRowCover.lean) to be removed at once. For $N=2^w$, $k$ dividing $N$, and $r$ integer columns with faces bounded by $N^B$, suppose the width has tests at $C,D$ and $2kr(Bw+1)^4\le 2^{\lfloor w/D\rfloor}$. Then a [matching of errors](comparison/OrbMatching.lean) contains more than $kN/2$ entries with distinct rows and columns at modulus $N^{C+4}$ and tolerance $N^{-C-4}$.
* [Repeated Fejér weights](comparison/OrbKernel.lean) give [simultaneous rounding](comparison/OrbChoose.lean) whenever the number of coordinates is less than $4^p$ and the specified short Fourier modes have nonnegative readings. This is a separate lemma. The current price construction still uses the earlier residue proof.
* The [DirectProbe audit](Current.json) and [declaration sets](Current.tsv) compare fifteen endpoints under one graph digest. The three supported statements for the original route, the integer route and the direct route use 5,269, 5,198 and 5,157 Tensor names. The direct price comparison avoids the simultaneous residue step. Its width supplier still uses that step. All these counts are from loaded proofs. The two revision identifiers in the receipt reflect the reuse of an identical graph.
* The [local comparison registry](Comparisons.tsv) records grouped source hashes and axiom reports. The [original direct import audit](Direct.json) and [membership table](Direct.tsv) use one pinned group called `ReturnProbe`. At the common arithmetic conclusion, the supported four-site, scheduled and integer routes reach 5,268, 5,218 and 5,197 Tensor declarations. Their continued use of the historical suppliers matters. Compare them within this group. The archived 5,250 uses a different root and the eight substitutions.
* [Comparison.py](Comparison.py) extends the sealed drivers with the comparison clients and [PricePaths.py](PricePaths.py) checks the graph from that new replay. See the run for the exact commit before relying on any hosted outcome.

## What to read

* Start with the [arithmetic receiver](orb-arithmetic27/Report.md) and the [sharp estimates](orb-arithmetic27/READ-SHARP.md).
* [The removal experiment](orb-reinforce28/README.md) explains the different cuts. [Nested readings](orb-reinforce28/Readouts.md) and [scale parameters](orb-reinforce28/Scales.md) describe the witness order.
* [Combined replay](orb-reinforce28/ReplayFinal.log) and the [sealed summary](orb-reinforce28/clients-Final/sealed.json) cover 80 additional modules with all eight replacements in force. Lean replayed 79,897 eligible declarations including 29 already present upstream. The [project walk](orb-reinforce28/WalkFinal.log) and [external walk](orb-reinforce28/LibraryFinal.log) from 278 selected targets cover 179,691 names with no missing dependency. The only recorded axioms are propext, Classical.choice and Quot.sound.
* [The comparison extension](comparison/) has 210 registered targets across 39 modules. The [input order](CheckGroups.json) records the exact groups used for local compiler checks. It sits outside the sealed 278-target record. The [action runs](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/workflows/prime-orb.yml?query=branch%3Aresearch%2Fprime-orb) distinguish source compilation from fresh kernel replay.

## The width budget

The [width supplement](width/PrimeOrbWidthBudget29.lean) keeps the 210-target inventory intact. It adds seven targets to the joined Actions replay, for 495 with the earlier 278. The [separate check](width/WidthAudit.lean) follows types and values from the new price pair. [WidthCase.py](WidthCase.py) checks its source against the original local file after accounting for the published import name and the split between proof and audit.

For any natural inner widths $u,v$, a fixed entry of the four-table contraction has absolute value at most $2^{2(u+v)}$ if each integer entry has magnitude at most one. All-one tables realize the bound. The uniform estimate $2^{2w}$ for the unrestricted tables is therefore equivalent to $u+v\le w$. The proof of `PrimeOrb.Direct.pair_by_budget` obtains this inequality from the original structure by elimination. Removing the projection name leaves the mathematical condition in force. The auxiliary count $2^{4(u+v)}$ refers to the full set of states before imposing link constraints.

## Energy and site load

The [energy proof](width/PrimeOrbEnergy29.lean) uses a smaller starting energy bound and a sharp doubled drop at each local crossing. It reaches the same price-pair type. The [local evidence](width/Energy.json) covers six sources and 35 additional targets, bringing the joint list to 530. [EnergyCase.py](EnergyCase.py) checks the import change and the line ending recorded there. [EnergyAudit.lean](width/EnergyAudit.lean) tests 46 exclusions and 18 required declarations on the full price proof.

The [raw example](width/PrimeOrbRawWitness29.lean) and [rank bound](width/PrimeOrbRawRank29.lean) use Mathlib. The [energy identities](width/PrimeOrbPatchGap29.lean) use the original polygon definitions. [Test transport](width/PrimeOrbPatchTransfer29.lean) identifies a single placement that detects excess width for any signed list. [The child proof](width/PrimeOrbPatchChild29.lean) applies the drop to the polygon while preserving its evaluation formula.

## Verification

Run these commands here with Python 3.11 or later. The first verifies archived evidence, signatures, source bindings and reachability. The second redoes the finite checks and uses NumPy. The third resolves a small scope that uses Mathlib without project suppliers.

```sh
python3 -I -B Verify.py
python3 -I -B WindowTest.py
python3 -I -B Replay.py --pure OrbJet OrbStripLaw OrbGram OrbPlanimeter OrbRows OrbCorners OrbMixture --plan
```

To check the historical source closure use [OpenAI math at the selected commit](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and [the Landau source](https://github.com/Deicyde/riemann-hypothesis/tree/ba2a065656ec7c638baa601994de3e0245ff6665/src). Set the two paths to the indicated directories.

```sh
python3 -I -B Replay.py --openai "$OAI" --landau "$LANDAU" --plan
python3 -I -B Replay.py --openai "$OAI" --landau "$LANDAU" --package-root "$PACKAGES" --out "$FRESH"
```

The second command needs stock Lean 4.37.0 on PATH, a previously populated package root matching the repository lock, and a new output directory. It rebuilds 2,411 project suppliers, 544 earlier modules and 92 additional sources. The replay installs eight replacements. The [branch workflow](../../../../.github/workflows/prime-orb.yml) uses isolated Linux runners, a clean upstream kernel and checked snapshots between jobs. It does not need access to personal directories. See [credits](NOTICE.md).

The earlier source trees are preserved as evidence. Some links in those trees name the original local build layout. Use the paths in this directory and the source inventories for the public checkout. Files in [RECORDS.sha256](RECORDS.sha256) are inside the accompanying archive. Use `Verify.py --extract-to NEW_DIRECTORY` to write a verified copy without overwriting the checkout.
