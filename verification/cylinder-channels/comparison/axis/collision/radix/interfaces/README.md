# What the two inputs supply

The [packed proof](../README.md) already closes the field statement. To locate its largest dependencies we compiled a second version, [AxisInterfaces](AxisInterfaces.lean), with two explicit inputs. Its last theorem has type

```lean
OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing →
OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MirrorBound →
ExtendedRiemannHypothesis.Statement
```

The two inputs have different jobs. The first rules out certain approximations of a crossing of two wires by a small sum of square contractions. It enters the construction of a price with Euclidean distances. The second gives an eventual lower bound for the additional price of revealing a permuted word on the reflected page. It enters the digit argument. Both feed the same signed cylinder criterion.

## Which modules are involved?

The [route calculation](module_routes.py) follows every kernel reference from the root of the packed proof. For each selected declaration it removes the outgoing references, walks the remaining graph, and identifies the modules which became unreachable. It also records which direct inputs led to each such module. Modules with a second route into the proof stay in the graph.

The [route data](routes.json) predict 92 modules specific to the mirror input and 74 specific to the crossing input. The [separate Lean trace](evidence/report.json) with both arguments explicit loses exactly those 166 OpenAI proof modules, with zero additions. It keeps the previous 53 watched theorem paths and records two more. The conditional build has 703 OpenAI imports and reaches 668 OpenAI modules in the proof.

This is a way of identifying work to replace. The counts for the closed proof only change after the inputs are supplied. The [vertical transport build](../strip/README.md) supplies both and measures the result.

## Reproduce the checks

Run from this directory. The default command checks archived evidence. The last command requires the [pinned toolchain and suppliers](../../../README.md) and a fresh output directory.

```sh
python -B -X utf8 verify_inputs.py
python -B -X utf8 verify_inputs.py --path AxisPrice.laws
python -B -X utf8 verify_inputs.py --upstream /path/to/math/lean --prepare /path/to/work --build
```

The [recorded replay](evidence/replay.log) starts with 158,684 reachable declarations. Its final type includes both hypotheses. The [graph driver](InterfacePaths.lean) compares the statement definitionally with the entire continuation of the pole-cleared Dedekind zeta function and the positive-real-part zero condition for every number field. The [audit implementation](records.py) checks the root type, dependency names, replay and object hashes separately.

Upstream arguments come from [OpenAI math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) under [Apache 2.0](../../../../UPSTREAM-LICENSE).
