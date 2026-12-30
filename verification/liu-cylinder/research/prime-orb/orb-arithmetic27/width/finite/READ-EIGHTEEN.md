# Eighteen signed readings

I asked whether one part of a reading can tell us what to ask next. For the 81 signs carried by the two normalized Prime Orb displays, the exact worst case after the ordinary display is 18 adaptive signed coordinates. If all signed coordinates must be selected before receiving any of them, the worst case is 27. The same pair of displays also admits an 80-coordinate selection with precisely one unresolved pair of words.

Read [the two-page note](Prime-Orb-Eighteen.pdf) first. Coordinates start at zero throughout.

## Reproduce the evidence

Use Python 3.10 or later with its standard library, and a C++20 compiler such as MSVC, GCC or Clang. Extract all files to a private directory. From that directory run

```
python -B CheckEighteen.py
```

The program checks the SHA-256 manifest, compiles the two C++ sources into a temporary directory and compares the outputs of the eight checks to the enclosed logs. It compares complete output lines after removing trailing whitespace. It uses assertions, so leave Python optimization off. It requires no network, additional Python packages, GPU, saved decision trees or Lean build. This is a computational proof for a specified finite matrix. The supplied PDF and source describe the arithmetic identification separately.

With only Python, run `python -B CheckEighteen.py --python-only`. That skips both exhaustive 27-sign searches and the cross-language matrix check. It still checks the exact collision counts, one-tie witness, all prefix cuts, three-unknown optima and decoder examples. For the C++ programs the portable test is built with optimization enabled. On Windows the runner also looks for installed Visual Studio Build Tools through vswhere.

## What is measured

The input is an arbitrary word of 81 independent signs, numbered 0 through 80. It has 27 triples, with triple j in positions j, j+27 and j+54. The normalized output field is F₃. Here −1 is 2. The two totals are Y=Uw and Z=U(−x,y,z) for w=(x,y,z) in three groups of 27. The sign rule reverses the first component of each triple before addition. This is the identification in OrbArithmetic.Cylinders.formula, proved for arbitrary valid terminal choices in OrbCylinders.lean of Prime-Orb-Sharp.zip. The separate Lean evidence includes OrbCyclic.lean, OrbSigns.lean, OrbSigned.lean, OrbLastMask.lean and OrbCylinders.lean. The SHA-256 of that earlier archive is

```
debca3b57e5bd2c3f06532a65bc1a2ad8b38c84c690e9541da7656124b427612
```

The matrix U can be constructed without that archive. For input k start with T^k. For t in 1,3,9,27 take a=floor(k/t) mod 3. Use r=−a mod 3 if t divides k and r=a otherwise. Multiply by 1−T^(−t e[r])+T^(−t o[r]), with e=(4,2,2), o=(5,5,1), reducing modulo T^81−1 and modulo 3. Column k consists of the 81 coefficients in increasing order. WidthSplice.py compares this to the recursive interleaving in WidthDictionary.py on every impulse. WidthAdaptive.cpp builds the 27 first-component columns again by a separate lifting procedure.

Write U=[B C]. The first 54 rows of C are invertible. They recover Y on all 81 positions from its first 54. Each question asks for one actual coordinate Z_i. Subtracting Y_i gives (Bx)_i since −2=1. Known x then recovers (y,z) by the same inverse. The full family of 2^27 possible x occurs at one and the same Y. Set y_0=−x_0, z_0=−1 and y_j=z_j=x_j for every other j. Thus the 27-sign search is sufficient for all 2^81 inputs and necessary for this particular ordinary answer.

## Exact worst case and decoder

* WidthAdaptive.cpp groups all 2^27 sign vectors by joining a 13-sign table and a 14-sign table. It chooses the remaining questions one at a time. It checks leaf sizes, total, first and second moments. There are 4,782,969 nonempty first-answer classes, each with 7 to 58 candidate first-sign vectors.
* WidthBatches.cpp scans 0 through 2^27−1 directly. For each of nine answer pairs it groups the retained words by the other twelve answers. It chooses two positions, then two more for each remaining nonsingleton group. Its final test recomputes every completed transcript against the actual input. The matrix it reads from WidthResponses.txt is checked in WidthProtocol.py. Both exhaustive programs must reach all 134,217,728 sign vectors.
* WidthProtocol.recover(y54,read139) gets only the 54 ordinary entries and a callable that returns one actual signed coordinate. It constructs a plan from the first 14 answers using 13 free signs, then tests unused pairs in decreasing lexicographic order. The caller receives the recovered word and the trace. The Python log contains regression examples. The exhaustive evidence is from the C++ programs.
* WidthStop.recover(y54,read139) also uses the restrictions inferred from Y. The default reads no more than min(j,18) signed coordinates when j triples are ambiguous. Independent rows on the j columns suffice for j≤17. With three unknowns it uses two questions whenever possible. For j≥18 it uses the batch plan with early termination. With method="filter" it instead filters the 14-answer class using Y, stopping if exactly one candidate remains. That variant resolves more than 99.983% of uniform words by 14 signed readings. The original unfiltered program demonstrates the worst-case construction.

No deterministic adaptive procedure with 17 ternary questions separates 2^27 possibilities since 3^17<2^27. Earlier answers determine which questions follow, so their addresses add no branch. If all signed positions are fixed once Y is given, a nonzero kernel vector for the 27 unknowns is always a difference of two sign vectors. This requires 27 questions at the worst Y. The last 27 rows of B have determinant one. More generally the fixed optimum given Y is exactly j by restricting to the ambiguous columns. These bounds count coordinates, in a model in which Y is known. They give no global optimum for arbitrary interleaving. They also give no bound on the time needed to compute the arithmetic contributions or the additional tensor price.

## Exactly one unresolved pair

WidthTie.json gives 53 ordinary and 27 signed positions, and the inverse after appending ordinary coordinate 1. WidthTie.py verifies both matrix products, the common zero output and the two answers 2 and 1. The 80 rows kill v=(+,−,…,−). The inverse after completion proves that the original matrix has rank 80. Its kernel consists of 0,v,−v. In F₃ each nonzero difference comes from just one ordered pair of signs. Since v has no zero entries, the only pair is v and −v. There are exactly 2^81−1 reports. Fewer than 81 fixed linear coordinates can never separate every sign word, by the difference argument above. This construction attains the maximum number of distinct reports for 80 fixed coordinates.

The first 54 ordinary followed by the last 27 signed entries determine an arbitrary ternary input. WidthSplice.json contains inverses for all five successful prefix cuts 45,46,49,51,54 and explicit sign collisions for all 77 failed cuts. These are the cuts which take Y below k and Z from k onward. They make up a particular family of choices.

## Counts for uniform input signs

Solving by the first 54 rows of C gives the local coordinates (x₀+y₀,z₀) for the distinguished triple and (y_j−x_j,z_j−x_j) otherwise. Each possible local answer has one or two preimages. The number of ordinary answers with 2^j preimages is the coefficient of t^j in (4+2t)(6+t)^26. There are 6·7^26 distinct ordinary reports, enough for a chosen dictionary of 75 arbitrary bits per block. There are two largest fibers of size 2^27. The uniform mean of j is 7. Hence the Shannon entropy of Y is exactly 74 bits and the worst-case retained count is 81−27=54. These three numbers answer different questions.

Let A consist of the 14 selected rows of B. For a prescribed first-sign difference u, two words with the same Y have 8 choices at each zero difference, 2 choices at a nonzero distinguished difference and 1 at each other nonzero difference. Summing

    2^(81−3·weight(u)+[u₀≠0])

over nonzero u in ker A counts ordered pairs of distinct words that agree on Y and the 14 entries. WidthCollision.py independently uses a dual sum over all 3^14 frequencies. It follows by expanding equality with the three characters of F₃. An ordinary coordinate contributes 10 or 7 depending on whether the corresponding entry of Aᵀt is zero or nonzero. The distinguished coordinate contributes 12 or 6. Divide the product sum by 3^14 then subtract 2^81. Both methods give 409293273108997838992. Dividing by 2^81 gives the mean number of competitors and an upper bound on the chance of at least one competitor. The probability itself could be smaller than that bound. It assumes uniform input signs and says nothing about frequencies in a population of primes.

## Three unresolved triples

WidthStop.py tests all 2,925 choices of three unknown first signs. After subtracting the known contributions, the first row must see all three. Otherwise at least four candidates give one answer. Absorb the row's three coefficients into the signs. Their sum is zero on the two all-equal choices and each nonzero answer leaves three possible locations for the exceptional sign. To separate those three, another row must have three distinct ratios to the first. Rank supplies a separate row for the two all-equal choices. This criterion is exact.

Eight columns of B are nonzero in every row, at 0,1,3,7,9,19,21,25. Three columns from that set give only two possible ratios, forcing a third reading. These are all 56 failures in this 81-address display. The other 2,869 triples admit two questions. For example (0,1,2) permits row 2 then row 1 at zero or row 0 otherwise, whereas (0,1,3) requires three. Each case is checked against the row data. Other depths require their own classification.

Under the default method the uniform mean is at most 6.963657 further signed readings. The calculation averages min(j,18) over the exact distribution and deducts one for each of the successful three-unknown cases weighted by its probability. The distinguished ambiguity has probability 1/2 and each other ambiguity has probability 1/4 independently. Further early stops can only reduce the mean. No average-optimality claim is made.

All counts in the accompanying algorithms use integers or fractions. Displayed logarithms and decimal probabilities are rounded only for reading.
