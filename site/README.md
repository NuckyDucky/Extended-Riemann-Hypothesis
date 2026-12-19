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
- /widgets/triple-helix/ — the prime cylinder at 59 and six successive doublings, with wave and triangle views. The integer counts and clockwise rotations are tested in tools/test_widgets.mjs.
- /widgets/dottie-spire/ — original and hybrid 4K rasters with the directed first-return data. Verification lives in verification/dottie-returns.
- /widgets/prime-cylinder/ — a rebuilt two-view instrument using the original
  mathematical engine from docs/figures/sextic-cylinder-2026-12-02.html. The
  triangle, prime events, marked S3 permutations, signed box weights and disk
  integrals retain their original definitions. The article supplies the source
  notes and mathematical explanation.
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
The staging script adds a content-derived version to the article's stylesheet,
module and cylinder URLs so cached child resources match each published release.

## Homepage and cylinder interaction

The homepage embeds the cylinder and quaternion views, one cutoff timeline,
numerical readings and a signed-density profile. The interval 821–853 repeats
during playback. There is no segment selector. Same-origin, source-checked
messages resize the iframe and report playback status; the numerical readings
appear once, inside the instrument. The homepage does not compute a substitute
prime model. Article-specific CSS is scoped to `body.article-home` so the
existing lab and instruments retain their shared styling.

The two visual windows have equal dimensions. Their cameras are independent;
each has its own rotation control and a lock icon inside its top-right corner.
Dragging or using arrow keys holds only that view's automatic rotation. A locked
camera ignores manual camera changes while the quaternion and the other view
continue. Locking preserves the previous rotation preference: unlocking an
automatically rotating view resumes its orbit; unlocking a manually held view
keeps it held. The small bottom-left Pause control freezes mathematical playback
and both automatic camera rotations. Resume preserves both cameras' preferences.
Reduced-motion preference starts paused; explicit Play opts in. Hidden/offscreen
frames suspend their clock without catching up on return.

Corner A is red (#ff626b), B is yellow (#ffd45a), and C is blue (#5e9eff) in the
rendering, legend and article. All three are carried by the same unit quaternion;
camera locks do not freeze individual corners. Green marks completely split
primes. Teal and pink distinguish the positive and negative signed areas.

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

The mathematical core is retained from the pinned
`docs/figures/sextic-cylinder-2026-12-02.html` widget. Its old presentation has
been replaced with a compact two-view interface, separate camera states and one
set of live readings. Prime classification, rotor multiplication, interpolation,
signed scores and area integration retain their original functions. The green
markers are the original completely split prime events, and the area readouts
reuse `boxVolumesAt`. Historical snapshots and Lean source are unchanged.
