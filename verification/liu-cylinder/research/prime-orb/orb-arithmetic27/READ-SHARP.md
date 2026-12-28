# Nick Scott's Prime Orb | The arithmetic price and sharp intervals

Start with [the 24-page supplement](Prime-Orb-Sharp.pdf). Pages 2–12 give the price of the actual signed readings. Pages 13–23 give the proof for sharp intervals. Page 24 records what was checked. [The original 12-page note](Prime-Orb-Arithmetic.pdf) gives the first receiver and its connection to the existing arithmetic comparison.

This is a source and evidence archive. The [original guide](README.md) and [original written argument](Sharp.md) are preserved byte for byte. Their description of the pointwise extension predates its Lean proof. The supplement follows the checked argument, including the sign-flip proof, the central binomial coefficient and the one-unit delay.

## The measurement

Fix a number field \(K\) Galois over \(\mathbb Q\), \(d=[K:\mathbb Q]\), digit data \(Q\) over \(q\), admissibility constant \(C\) and regular scale parameters with component constant \(c>0\). Fix \(g\) and let \(r\) be its number of distinct conjugates. For any fixed \(0<\alpha<rc^2/d\), all sufficiently late scales with the actual `s.Excess g` have the following property.

Every admissible tuple with \(n>0\) lanes has a receiver for any compatible product-formula price. One installation precedes all compatible reductions at \(q\) and all deterministic functions of the tuple at the final site. The additional tensor price per lane is at most \(m^{-\alpha}\). In particular this applies to the transformed contributions before addition, both reported totals and the first total on its own. The first two have exactly the full visible-word gain. This is a conditional construction from a hypothetical prime excess, with no running-time bound.

| Question | Lean evidence |
|---|---|
| How is the prime hypothesis used at finite scale? | [Price with occupied length](RatePower.lean) and [the simultaneous construction](ConjInstall.lean) |
| How can we afford the whole interpolation box? | [Coefficient identity](OrbJet.lean), [strip extension](RateStrip.lean), [supply](RateSupply.lean) and [terminal reading](OrbTerminal.lean) |
| Can the growing cost per sampled interval be removed? | [Comparison at one level](MultiJoint.lean), [summable price](LayerBill.lean), [finite bound](LayerBound.lean) and [fixed margin](LayerFixed.lean) |
| Where do the \(r\) directions enter? | [Disjoint places](ConjPlaces.lean), [the rotated labels](ConjTuple.lean), [the count per strip](ConjSelect.lean), [finite receiver](ConjBound.lean) and [power estimate](ConjPower.lean) |
| What if the labels are stable under the group? | [The full range](ConjStable.lean) gives \(0<\alpha<c^2\) under that extra hypothesis. |
| Is it the actual pair? | [Last-mask and individual contributions](OrbCylinders.lean), [recovery](OrbAccess.lean), [new price](ConjAccess.lean) and [original contradiction](OrbApplication.lean) |
| What exactly is saved in the first report? | [The 81-address lower bound](Orb81.lean) uses the historical word-price hypothesis. The pair retains the full gain. |
| Where are the Lean statements? | [Rate index](RateIndex.log), [Ray index](RayIndex.log) and [Arc index](ArcIndex.log) |

The finite sufficient inequalities for the original class are
\[
 F\ge E+K_0+\tau+\log r,\qquad r(\ell-1)\ge d(E+4d+13+\tau+\log r).
\]
Here \(F/m\) is the surplus above \(\log(q)/d\) on the whole original band, \(E\) is the permitted width above \(m\log(q)/d\), \(\ell\) is its logarithmic length, and \(E,\tau\ge0\). The price is at most \(9e^{-\tau}\) at a [ready scale](ArcInstall.lean) for \(C+1\). The original excess uses \(F=b\). With \(\ell\ge c^2\log m\) and \(E=C\sqrt{\log m}\) one may take \(\tau=\alpha\log m+\log 9\) eventually. For a fixed target \(\varepsilon>0\), the single-direction result needs only \(F=E+K_0+\log(1+9/\varepsilon)\) eventually.

## Two analytic paths

The [Hecke and reciprocity path](RateAnalytic.lean) uses [qualitative continuation](ClassicReciprocity.lean) only for fixed-band lower estimates. The graph of `OrbArithmetic.Cylinders.orbit_paid` has 7,532 project names across 464 modules, including its root. It reaches `jet_read`, `Receiver.joint` and `FieldTarget.OrbitReciprocity.analytic`. The [audit](RateAudit.py) checks it avoids the signed lower bound, `Windows.signed_core`, the no-excess result and the sharp prime-count path. There is no separate large auxiliary prime at the final reading.

The [sharp prime-count path](RayChebotarev.lean) uses [the earlier signed comparison](OrbSignedCore.lean), [uniform band control](ArcUniform.lean), [rounded tests](RayTransfer.lean), [signed differences](RayTwin.lean), [parity](RayPrimeK.lean), [delayed induction](RayBoot.lean), [two periods](RayMeet.lean), [partial summation](RayAbel.lean) and [the rational-prime indicator](RayClass.lean). It bypasses the final cylinder contradiction, the downstream recovery theorem and the later qualitative receiver. It also gives [a Mertens estimate](RayMertens.lean) and [closed endpoints](RayClosed.lean). The variables \(X,Y\) in `Sharp.chebotarev` are real, the interval is \([X,Y)\), the field is fixed, and the set of automorphisms is closed under conjugacy. The constants are existential. On very short intervals the error may exceed the main term.

Both results rely on the historical tensor and digit project. No independent elementary proof of ERH or priority claim is intended. See [the provenance guide](Sources.md) for HexagonMath references and earlier local work. The two cylinder sizes are characteristics of the two displays. The interpolation is in characteristic zero.

## Verification levels

| Snapshot | Local files | Project modules | Safe declarations | Already upstream | Selected roots | Printed axiom reports |
|---|---:|---:|---:|---:|---:|---:|
| [Original](Audit.log) | 99 | 2,487 | 72,462 | 28 | 52 | 349 |
| [Sharp](SharpAudit.log) | 147 | 2,535 | 73,077 | 28 | 83 | 527 |
| [Rate](RateAudit.log) | 242 | 2,650 | 75,440 | 29 | 128 | 716 |

Counts are nested. The [combined kernel log](ReplayRate.log) records 25,797 directly referenced upstream constants present, relative to the pinned environment of 11,701 Lean and library modules. [RatePins](RatePins.log) checked 2,408 project sources and 10,284 artifact hashes. The 45 [private qualitative modules](classical/sources.tsv) include 44 adapted historical sources, seven with existing 4.37 repairs, plus the local reciprocity bridge. Their 114 warnings across 18 logs are preserved. See the [historical license](classical/LICENSE). All printed axiom reports were within `propext`, `Classical.choice` and `Quot.sound`.

In Rate, 310 repeated theorem entries have the same type. Four have differing declaration data. The [replay](ReplayRate.lean) uses one declaration per name, checks matching types and checks the types after replay. It excludes 150 partial or unsafe compiler entries. The selected project closures reach none of those entries. See [duplicates](rate/repeats.tsv), [closures](rate/closures.tsv) and [axioms](rate/axioms.tsv).

[CrossAudit](CrossAudit.log) checked all earlier project names, in-project edges, status flags and local module receipts against Rate. In [Sharp](sharp/closures.tsv), `Sharp.chebotarev` reaches 19,340 names including the root across 909 modules. The same names and edges occur across 910 modules in Rate. The first recorded owner changed for two repeated names on this path, `Tent.straight.congr_simp` and `dLog.eq_1`.

The Lean Research Engine [project walk](engine/SharpAudit.engine.txt) and [full walk](engine/SharpAll.engine.txt) concern the archived `sharp437` profile only. The latter reached 120,808 other names, reports `graph_complete = true`, `truncated = false`, `missing_count = 0`, and `forbidden_status = absent_in_graph`. Both axiom policies passed. The graph back-edge flag includes constructor links. The portable check compares the recorded full report and retraces the required project paths. It does not repeat the external walk. The working `orb27` source index is for discovery.

## Reproduce

From a fresh extraction use Python 3.11 or later. The scripts read local receipts and regenerate the corresponding closure and axiom tables. They require no compiler for the following commands.

```powershell
python -X utf8 -B Audit.py
python -X utf8 -B SharpAudit.py
python -X utf8 -B RateAudit.py
python -X utf8 -B CrossAudit.py
python -X utf8 -B RateAudit.py --trace Cylinders.orbit_paid
```

The [combined manifest](SHARP-SHA256.txt) covers every packaged file except itself. The [original manifest](SHA256.txt) covers only the 324 original files. The [archive script](SharpArchive.py) validates the ZIP after fresh extraction. Use its `--verify` option only with this trusted archive since it executes the included audit scripts.

For an actual replay, use a private copy in the pinned ERH workspace. The local [driver](RateCheck.ps1) calls the shared gate once per Lean process. It reuses private receipts where valid and runs the combined replay afresh with `-Kernel`. Use the canonical local runtime for the pin and live checks.

```powershell
$py = "$HOME/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe"
& ./RateCheck.ps1 -Kernel
& $py -X utf8 -B ./RatePins.py
& $py -X utf8 -B ./RateAudit.py --live
```

The project imports and the shared Lean installation are not inside the ZIP. The archive preserves the evidence from the completed local replays. Fresh builds can produce different object hashes and should keep their own receipts.
