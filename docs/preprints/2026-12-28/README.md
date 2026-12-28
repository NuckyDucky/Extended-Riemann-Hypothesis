# How much of the tensor price can I rebuild?

**Nick Scott · Prime Orb · 28 December 2026**

[Eight-page paper](PrimeOrb.pdf) · [Two-page Lean Research Engine review](EngineReview.pdf) · [Interactive width map](WidthMap.html) · [Final Lean proof](../../../verification/liu-cylinder/research/prime-orb/width/PrimeOrbEnergy29.lean#L344)

**Lean checked the original price-pair existence statement with a shorter induction.** A legal crossing of width $k$ saves at least $2k$ units of integer energy. The earlier argument only needed $k$. Counting the load at every site also lowers the initial energy bound. For a four-site calculation these changes take the sufficient induction depth from 278,529 to 2,177. The general construction uses $4K$ sites. The table on page 8 measures proof depth.

The proof retains **5,113 of the original 5,250 Tensor declarations**. It drops 137 and adds two, reaching 5,115 across 93 modules. The search for a missing patch accounts for 3,849 of them. All 178 theorems classified as epics remain. These figures count dependencies, including definitions and generated helpers. They measure neither proof length nor the fraction of mathematical ideas replaced.

| Question | Where to look |
|---|---|
| What is the precise obstruction? | [The three equivalent formulations](Obstruction.md) track which constants change, who chooses the columns and when the integer test is allowed to depend on them. |
| Why do 112 declarations disappear? | [The three revisions](Exit.md) and [individual exit interviews](ExitInterviews.md) follow all 112 departures through the direct proof. The [later changes](LaterExits.tsv) cover 25 more departures and the two additions. The direct proof keeps all 822 names from the local product. |
| Where does the width condition return? | [The audit of all 530 targets](TargetUse.md) identifies seven direct callers, including two separate uses in the proof about matching errors. [The full table](TargetUse.tsv) separates names reached from each theorem’s statement from additional ones reached by its proof. |
| Can the width limit be removed? | [The six paths](Width.md) disappear when I open the record and recover its inequality explicitly. One more local-product name leaves. The [raw example and rank proof](Energy.md) explain what goes wrong if arbitrary columns are then admitted. |
| How much of the original construction remains? | [The surviving dependencies](Retained.md) partition the price proof into five steps. [The table by module](Retained.tsv) separates names that left from new ones and counts each retained name once. |

Download [WidthMap.html](WidthMap.html) and open it in a browser. The **Energy** view compares a square with the placement that detects every overspend. **Width budget** shows the sharp bound and the four final edges. **112 exit interviews** lets you filter by rank, module or stage. All calculations and records are embedded. The source links open on GitHub.

## The receiver and the purchase

| Question | Result and proof |
|---|---|
| Why do five units suffice? | [The three charges](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbBudget.lean) are bounded by 1, 3 and 1 per lane. The [original geometric lower bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean) eventually beats any fixed cap under its hypotheses. |
| How little gain can the receiver use? | With fixed regularity, a compatible pair and the required band excess, [the upper bound](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbCompareGain.lean) tends to zero. [The endpoint exponent](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbEndpoint.lean) requires fixed extra output width. |
| What exactly prevents the purchase? | [Integer separation](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbSeparation.lean) and [the crossing condition](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbEquivalence.lean) are equivalent after the constants are quantified. [The direct proof](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbDirectPair.lean) constructs the tests and then rules out the purchase. The [matching theorem](../../../verification/liu-cylinder/research/prime-orb/comparison/OrbMatching.lean) also forces errors in distinct rows and columns. |

## How to check the evidence

All six jobs passed in each of the three runs. I compared the original artifacts from both replay jobs in each run with the published records. The runs use the same eight simultaneous replacements. Each row adds targets to the previous one. The comparisons count dependencies by defining module and stop at the same 29 declarations already present upstream.

| Selected targets | What the run adds | Record | Offline check |
|---|---|---|---|
| [488](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52366601589) | 278 earlier targets and 210 comparison targets | [First joint replay](Replay.md) | [CheckReplay.py](CheckReplay.py) |
| [495](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52384237940) | Seven width results | [Width comparison](WidthReplay.json) | [CheckWidth.py](CheckWidth.py) |
| [530](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/52391466416) | 35 results on the raw witness, rank, load, placement and energy | [Energy comparison](EnergyReplay.json) | [CheckEnergy.py](CheckEnergy.py) |

From this directory in a complete checkout, run the commands below with Python 3.11 or later. These checks reconstruct the project graph and compare the records. The [replay guide](../../../verification/liu-cylinder/research/prime-orb/README.md) covers compiling Lean and repeating the kernel and external dependency checks. Each of the three replay checkers also accepts the exact joined and baseline ZIPs using `--archive` and `--baseline-archive`.

```sh
python3 -I -B CheckReplay.py
python3 -I -B CheckExits.py --receiver
python3 -I -B CheckWidth.py
python3 -I -B CheckEnergy.py
python3 -I -B CheckRetained.py --trace Crossing.Term.width
python3 -I -B CheckRetained.py --target PrimeOrb.Rows.matching
python3 -I -B CheckWidthMap.py
```

### Earlier loaded groups and engine review

- The [full inventory](AllChecks.json) binds the 210 targets to 39 modules in nine checked groups. The [twelve detailed audits](Audit.json), [price memberships](PriceSets.tsv), [obstruction paths](Producer.json) and [supplier memberships](Producer.tsv) give the counts behind the paper. The [seven workflow observations](EngineChecks.json), [route comparison](EngineRoutes.json) and [priority record](EnginePriority.json) support the tool review. The route comparison reported six changes of owner and displayed four examples. The record marks the other two recovered from the published membership tables.
- Run `python3 -I -B CheckEvidence.py` and `python3 -I -B CheckObstruction.py` from this directory to check the published records. [CheckEvidence.py](CheckEvidence.py) checks prices and workflow states. [CheckObstruction.py](CheckObstruction.py) checks the coverage, exclusions and supplier sets. Run `python3 -I -B CheckRoutes.py` to [check the owner changes](CheckRoutes.py), the incoming paths to the fit, the filename warning and the shared branch sources. A fresh kernel replay is a separate calculation.
- Download the [offline explorer](../../../verification/liu-cylinder/research/prime-orb/Explorer.html) and open it in a browser, or use the [text map](../../../verification/liu-cylinder/research/prime-orb/Mapping.md). The [ranking](../../../verification/liu-cylinder/research/prime-orb/Ranking.md) classifies 3,555 theorems by scale, impact and connectivity. There are 178 epics, 533 novels, 1,067 chapters and 1,777 poems. The historical count of 5,250 also includes definitions and generated helpers.
- The [paper source](PrimeOrb.tex) and [review source](EngineReview.tex) use pdfLaTeX. Their hyperlinks point to the source revision used for the audit.

## What transferred across the two research histories

The [ordered −23 branch](../../../verification/liu-cylinder/research/prime-orb/review-evidence/ordered23-merged.json) contributed a 14-module check of the ordered frame and turn readings. The [cylinder branch](../../../verification/liu-cylinder/research/prime-orb/review-evidence/grand-rh.json) contributed a 48-module check of the larger family and window framework. Three modules have identical source hashes in both records and in the joint import. `Family`, `PerrinFrame` and `CyclicPlane` supply the common frame and plane calculations. The [joint import](../../../verification/liu-cylinder/research/prime-orb/review-evidence/joint.json) succeeded for all $14+48-3=59$ distinct modules. This tests compatibility. A field-specific turn rule and the existence of a price for general tensors have different hypotheses.

## What the three comparison papers contributed

**Seung Ju Lee, [Arithmetic Winding Curves with Motivic Coefficients, §23](https://hexagonmath.org/pdf/2612.10291v1#page=69).** The −23 signed mark is the negative of the standard trace. Reversing this sign preserves singular values. I tested [six finite compressions](../../../verification/liu-cylinder/research/prime-orb/WindowTest.json) from a table of 21,790 good primes and checked [recovery of the signed coefficients from cylinder readings](../../../verification/liu-cylinder/research/prime-orb/WindowTest.py). These finite calculations give no asymptotic growth bound.

**Jouni Helminen, [Cycle Traces and Hyperbolicity on Products of Curves, §§6–7](https://hexagonmath.org/pdf/2612.10132v1#page=10).** In the [reflection model](../../../verification/liu-cylinder/research/prime-orb/orb-reinforce28/OrbPlanimeter.lean), one commutator entry is four times the signed area of the triangle with the origin. Its squared Frobenius norm is 32 times the squared area, so that measurement loses the sign. The [eight-corner calculation](../../../verification/liu-cylinder/research/prime-orb/orb-reinforce28/OrbCorners.lean) identifies the defect for finite-dimensional subspaces. Neither calculation supplies the four-site obstruction.

**Brice Pouly, [The cost of positive interpolation at Dirichlet zeros, §5](https://hexagonmath.org/pdf/2612.09378v1#page=9).** I checked which positivity survives the transfer to [our three class rows](../../../verification/liu-cylinder/research/prime-orb/orb-reinforce28/OrbRows.lean). Averaging over three-cycles preserves nonnegative functions and multiplies the standard trace by $-1/2$. A positive averaging rule can reverse the signed signal. The varying-modulus interpolation estimate gives no fixed-field price bound here.
