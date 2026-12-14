# ERH research article and instruments — GitHub Pages

This folder contains the public-facing showcase. It is deliberately separate from
the Lean proof, mathematical documentation, historical inputs and certificate
records. The existing sixth-pass-graph workflow remains the
sole site publisher; its deterministic numerical replays still run before any
Pages artifact is uploaded.

## Publishing route map

- / — site/proof/index.html, the text-rich research article: definitions,
  full cylinder, signed volumes, quaternion readings, synchronized late windows,
  the field proof and its source notes.
- /lab/ — site/lab/index.html, a client-side filterable instrument index.
- /widgets/prime-cylinder/ — the preserved original 3D sextic prime-cylinder engine from
  docs/figures/sextic-cylinder-2026-12-02.html. The live companion uses the
  engine's own triangle, prime events, marked S3 permutations, signed box
  weights and positive/negative disk integrals, with numbered source notes.
- /widgets/stirling-correction/ — the exact infinite dyadic/Laplace identity
  from lean/SuperZeta/StirlingCorrection.lean, evaluated numerically in-browser.
  The displayed tail estimate bounds only the omitted series, not roundoff or quadrature.
- /widgets/quaternion-painting/ — backwards-compatible redirect to the unified 3D prime cylinder. Historical model scripts remain source-only.
- /graphs/ — the **existing** verified sixth-zero SVG instrument with
  original data and interactive selectors, now skinned for the dark site.
- /two-input/ — the **existing** two-input angular map with its original
  validation and interactive controls, now skinned for the dark site.
- /proof/ — backward-compatible redirect to /.

The tools/stage_proof_homepage.mjs script copies the static assets and relocates
the generated graph. All links are relative to the GitHub Pages project path
(/Extended-Riemann-Hypothesis/); no absolute-root URLs or framework router are
required. Equations use native MathML and text. There is no server-side API,
database, package CDN or runtime build.

## Homepage and cylinder interaction

The homepage embeds the original cylinder with both 3D views, its full timeline,
selectors, numerical readings and profile. Same-origin, source-checked messages
resize the iframe to its content and mirror the engine's readings in the article.
The homepage does not compute a substitute prime model. Article-specific CSS is
scoped to `body.article-home` so the existing lab and instruments retain their
shared styling.

Both the slow clockwise camera orbit and the prime/quaternion motion play on
load. Dragging a 3D view, using its arrow keys or adjusting a camera slider stops
only automatic orbit; mathematical playback continues. The small bottom-left
Pause control freezes both automatic motions. Resume preserves a manually held
camera; Resume rotation explicitly restores the camera's rotation. The selected
segment loops. Reduced-motion preference starts paused, and explicit Play opts
in. Hidden/offscreen frames suspend their clock without catching up on return.

The late-window section cites the current `FourRoutes.Together` theorem and its
supplied witnesses, alongside `AxisSparse.meet` for the same-scale contradiction.
The displayed sextic score is distinguished from the degree-24 comparison's
residue restriction and normalization. Historical sources retain their pinned
links; the lab and widget no longer present historical open-status text as the
current result.

## Verification and boundaries

Run node --test tools/test_widgets.mjs to check the mathematical browser
models. Run node --check over the homepage, lab and widget ES modules for syntax.

The GitHub Actions workflow also runs the original graph numeric checks and
tools/check_pages_layout.mjs on the **assembled** publication directory, checking
all widget routes and the retired Christmas widget's absence.

Browser interactions are demonstrations; they neither prove ERH nor upgrade the
scope of any Lean certificate. Formulas are traced to exact source files. All
historical archive/ snapshots and mathematical .lean sources are preserved.

## 3D source identity

The original self-contained 3D cylinder is reproduced from the pinned
`docs/figures/sextic-cylinder-2026-12-02.html` widget. Only the publication
appearance, preset selection, playback/camera controls and read-only companion
state are altered.
The cited labels and explanatory quotations come from the pinned README and
original Lean source. The green markers are the original completely split
prime events, and the area readouts reuse the original `boxVolumesAt` function.
