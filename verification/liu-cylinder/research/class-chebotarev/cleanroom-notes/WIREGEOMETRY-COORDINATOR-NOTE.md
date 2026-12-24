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

## Implementer's provenance report (status 1, 24 December about 09:50)

**Outside context seen.**
- (a) The project's auto-memory index lines, at session start.
- (b) Copies of Nick's recent chat messages. These arrived inside the coordinator's status-request message. They covered the order calculus, the "no fermion hint" line, the quaternion/fermion/Clifford quote, and the "agents should report" request.

**Judgement.** The implementer says it used none of it, and that its proof route predates the copies. For Theorem P the fermion mechanism is irrelevant: the crossing law is a given hypothesis (`WireLaws.crossing`), and the theorem is pure metric geometry. **Independence of this track is not affected.**

**Route, as reported (all classical or the implementer's own).**
1. Gromov-product points.
2. Blow-up at an interior point, using Busemann convexity.
3. Affinely straight sectors (Foertsch–Lytchak–Schroeder 2007, arXiv:0705.1042, Prop. 5.3).
4. Homogeneity, giving a normed plane.
5. Crossing law plus Busemann functions plus Cauchy–Schwarz, giving the dual parallelogram inequality at smooth directions.
6. Rademacher.
7. Jordan–von Neumann.

**Numerics.** The crossing law holds in E² and (numerically) in H². It fails in the ℓ⁴ plane, with worst violation 2√2 − 2, the dual von Neumann–Jordan constant.

**Rule note.** A WebFetch of that arXiv paper saved a PDF under a `.claude` path automatically; the implementer did not open it.
