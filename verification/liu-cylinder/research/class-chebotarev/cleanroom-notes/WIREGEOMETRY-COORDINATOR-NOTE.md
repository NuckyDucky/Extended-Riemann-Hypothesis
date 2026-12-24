# Coordinator note (not for the implementer)

This note records what the spec writer saw, for the later leakage review. The implementer must not read it.

- `SPEC.md` was written after reading **[OpenAI]** `Tensor/WireGeometry/Defs.lean`, which supplied the definitions verbatim as the interface. It also drew on:
  - the statement of `Family.plane` in `Comparison.lean:304`;
  - the 30-line body of `Family.plane`: insert the tripod point at the Gromov-product position, then apply the comparisons;
  - the names and statements of `Family.cat` (a CAT(0)-type comparison), `HasPlane`, `Local.line` and `Local.acute`;
  - the docstrings of `Realize`, `Sector` (Busemann convex sectors) and `Rigidity` (the dual parallelogram law, hence an inner product).
- Possible steers in `SPEC.md`:
  - The literature list names Bridson–Haefliger (CAT(0), flat triangles) and Jordan–von Neumann. These are the standard references for this kind of statement, and they also match OpenAI's route.
  - A Berg–Nikolaev or Sato item (quadrilateral characterization of CAT(0)) was drafted and then removed as too specific.
- `SPEC.md` contains no proof outline, intermediate statements or lemma names from OpenAI's files.
