# Lean 4.37 class field theory port

The [nine roots](roots.txt) use 1,030 modules in the [vendored Lean sources](../../../vendor/class-field-theory/Lean4). The [vendor note](../../../vendor/class-field-theory/README.md) identifies the upstream class field theory tree bundled with AxiomMath at revision `09afbb4ce6570c1615d58509dc197fc9f0956b7d`. The original authors and Apache 2.0 notices remain in those sources. The changes here adapt that code to Lean 4.37.0 and the repository's [Mathlib pin](../../../lakefile.toml).

The [patch](lean437.patch) uses zero-context unified diffs relative to the vendor's `Lean4` directory. The [index](sha256.tsv) records each dotted module name, the SHA-256 of the original file and the SHA-256 after patching. Both hashes use UTF-8 bytes with LF line endings.

Run the following from the repository root with Python 3.10 or later. The first command checks the patch in memory. The second writes only the changed Lean files into a new directory.

```sh
python3 stable-ports/vendor/class-field-theory/materialize.py
python3 stable-ports/vendor/class-field-theory/materialize.py --out cft-overlay
```

The [source checker](../README.md) reads the changed modules from [materialize.py](materialize.py) and the remaining modules from the original vendor directory. No library build or network access is needed to check the hashes. The three [local definitions](local.txt) outside the historical group are checked separately.

The main changes update algebra equivalences and scalar actions, relate absolute-value completions to uniform completions using explicit maps, and adapt norm, ramification and multiplicity arguments to the current Mathlib interfaces. The hash check verifies those edits byte for byte. Lean compilation and kernel replay are separate checks. These nine roots cover the class field theory dependencies of the historical proof graph. The final field statement has additional dependencies.
