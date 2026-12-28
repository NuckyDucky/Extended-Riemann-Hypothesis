# Prime Orb

This directory records a supported proof, a removal experiment and eight replacement stages in Lean 4.37.0. All stages keep the mathematical clients in view. The working comparison still uses the OpenAI tensor machinery. The graph of a proof is a way to locate its assumptions and suppliers. A graph cut alone does not prove the missing assertion.

## What to read

* Start with the [arithmetic receiver](orb-arithmetic27/Report.md) and the [sharp estimates](orb-arithmetic27/READ-SHARP.md).
* [The removal experiment](orb-reinforce28/README.md) explains the different cuts. [Nested readings](orb-reinforce28/Readouts.md) and [scale parameters](orb-reinforce28/Scales.md) describe the witness order.
* [Combined replay](orb-reinforce28/ReplayFinal.log) and the [sealed summary](orb-reinforce28/clients-Final/sealed.json) cover 80 additional modules with all eight replacements in force. Lean replayed 79,897 eligible declarations including 29 already present upstream. The [project walk](orb-reinforce28/WalkFinal.log) and [external walk](orb-reinforce28/LibraryFinal.log) from 278 selected targets cover 179,691 names with no missing dependency. The only recorded axioms are propext, Classical.choice and Quot.sound.
* [The comparison extension](comparison/) has its own compiler checks. It sits outside the sealed 278-target record. The [action runs](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/workflows/prime-orb.yml?query=branch%3Aresearch%2Fprime-orb) distinguish source compilation from fresh kernel replay.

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
