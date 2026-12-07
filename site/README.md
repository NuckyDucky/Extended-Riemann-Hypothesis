# ERH interactive site — GitHub Pages

This folder contains the public-facing showcase. It is deliberately separate from
the Lean proof, mathematical documentation, historical inputs and certificate
records. The existing sixth-pass-graph workflow remains the
sole site publisher; its deterministic numerical replays still run before any
Pages artifact is uploaded.

## Publishing route map

- / — site/proof/index.html, the main dark-chrome research showcase.
- /lab/ — site/lab/index.html, a client-side filterable instrument index.
- /widgets/prime-cylinder/ — finite cubic root classifications and prime-box
  weights, displayed in an *illustrative* mod-23 cylinder projection.
- /widgets/stirling-correction/ — the exact infinite dyadic/Laplace identity
  from lean/SuperZeta/StirlingCorrection.lean, evaluated numerically in-browser.
  The displayed tail estimate bounds only the omitted series, not roundoff or quadrature.
- /widgets/quaternion-painting/ — the ordered three-reading map and explicit
  inverse from validation/prime-cylinder/SexticTriplePaint.lean.
- /graphs/ — the **existing** verified sixth-zero SVG instrument with
  original data and interactive selectors, now skinned for the dark site.
- /two-input/ — the **existing** two-input angular map with its original
  validation and interactive controls, now skinned for the dark site.
- /proof/ — backward-compatible redirect to /.

The tools/stage_proof_homepage.mjs script copies the static assets and relocates
the generated graph. All links are relative to the GitHub Pages project path
(/Extended-Riemann-Hypothesis/); no absolute-root URLs or framework router are
required. There is no server-side API, database, package CDN or runtime build.

## Verification and boundaries

Run node --test tools/test_widgets.mjs to check the mathematical browser
models. Run node --check over the homepage, lab and widget ES modules for syntax.

The GitHub Actions workflow also runs the original graph numeric checks and
tools/check_pages_layout.mjs on the **assembled** publication directory, checking
all widget routes and the retired Christmas widget's absence.

Browser interactions are demonstrations; they neither prove ERH nor upgrade the
scope of any Lean certificate. Formulas are traced to exact source files. All
historical archive/ snapshots and mathematical .lean sources are preserved.
