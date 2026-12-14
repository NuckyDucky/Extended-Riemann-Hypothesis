# ERH preprint — three-pass adversarial audit

**Date:** 13 December 2026 (US Central time)  
**Source pin:** `346c1f3fe0caaf773dfe3cdd23cf9c622580cb53`  
**Audited manuscript:** `ERH_Preprint_Audited.pdf` and `ERH_Preprint_Audited.tex`

## 1. Mathematical statements, constants and quantifiers

The audit compared the manuscript with the pinned definitions, theorem statements, proof bodies, and source guides. Corrections concern the exposition, not changes to the repository theorems.

| Location | Finding in original | Correction in revised manuscript |
|---|---|---|
| §§7.1–7.2 | The presentation of per-direction meromorphic readings obscured the actual dependency: the final relative route proves continuation of subgroup sums directly. | Specify `OrbitAnalyticTurn.fixed`, `identity`, and `layer`, followed by `AxisLayer.analytic`. State the residue of the fixed-subgroup sum and subtract the identity series before normalizing. The specialized individual-turn theorem follows from the equality of the two turn weights. No general individual-direction continuation is assumed. |
| Chapter 7 introduction | Wording about earlier ERH declarations was broader than the named-exclusion evidence. | State the direct assembly and recorded named exclusions, retaining the imported mathematical suppliers. |
| §8.2 | The block mean was described without its weighting. | Give the exact reciprocal-cutoff weights `1/(n(n+1))`, their normalization, and the degree-weighted split-prime coefficient. |
| §8.3 | “On the same windows” could be read as a claim for every qualifying window. | Preserve the source quantifiers: the width is fixed first, common starts are cofinal, and the eventual radical-exponent threshold depends on the chosen window. |
| Chapter 10 | The modular fit and integer contrast hypotheses were not explicit. | State positive bit width, binary products, integer modulus, real coefficients, pointwise modular errors, natural-valued local tests and integral contrast matrices. |
| Chapter 4 | The height-31 count was not explicitly restricted to the open critical strip, and a source filename was missing its `Dedekind` prefix. | State the strip, height and multiplicity conditions and correct the source link. |
| Chapters 3, 5, 9 | The normalized radius product, integral rank losses and Gaussian Mellin multiplier needed precision. | Give the radius-product normalization, specify integral rank losses and variable copy-matrix dimension, and record the Gaussian transform on `Re z > 2`. |
| Appendix D | The historical repair summary's acceptance flag was described generically. | Transcribe `proofAcceptanceIssued=false` and `denseAuditPassed=true` separately. |

### Independent arithmetic checks executed during review

These checks are distinct from Lean kernel verification. Exact integer or rational arithmetic was used where indicated; numerical checks do not establish analytical theorems.

| Check | Result |
|---|---|
| Determinant-coefficient moment recurrence through degree 180 | All 180 scaled moments `(2j)! p_j` integral; `p_1 = 2`, `p_2 = 10/3`, `p_8 = 80548636834/638512875`. |
| Two rational Dottie-root bounds | Both determinant-moment endpoint inequalities and both alternating-cosine endpoint inequalities passed. The bounds yield the same first 110 digits. |
| Dottie root and marked height (high-precision numerical) | Root begins `0.73908513321516064165531208767387340401341175890075746496568063577328465488354759459937610693176653184980124664`; height `4526119322477.945393319207328856950230245…`. |
| Original π approximation (high-precision numerical) | Signed error `-8.682007272724980820302471 × 10^-20`. |
| Twelve-class matrix (exact) | `QQᵀ = 4I`; `C₃C₃ᵀ = diag(6,2,3)`; `MMᵀ = diag(24,8,12,24,8,12,24,8,12,24,8,12)`. |
| Finite-grid sufficient integer schedule | 9/9 inequalities passed for `k = 0,…,8`, with exponents `3,15,31,50,70,92,116,140,165`. |
| Direct cubic root counts in the cell at 853 | Turn primes `541,577,601,673`; split primes `829,853`; signed score `-11.010860765755453745…`. |
| Shared window of cells 829–876 (root counts and numerical integral evaluation) | Positive area `0.0954347941533411212…`; block-mean area `0.572759909181083735…`; ordered distant-pair integral `-2.59342061448518146…`. |
| Squarefree product | `59 × 61 × 71 × 79 = 20,186,791`. |
| Formal-target table | 41 rows, 110 outermost clauses, 621 explicit `Prop` definitions, 7,424 source lines. |

## 2. Formal theorem, dependency record and replay provenance

The pinned `FiniteGridERH.lean` concludes:

```lean
theorem supplied_erh : _root_.ExtendedRiemannHypothesis.Statement :=
  conclusion supplied_line
```

The exact statement source quantifies over a number field, an entire regularized Dedekind zeta continuation, agreement on `1 < s.re`, and the implication from a zero at `0 < s.re` to `s.re = 1 / 2`. The manuscript retains this type and the final source's dependency on the control theorem obtained from `Recovery.matrix_obstruction` and the relative tower result.

### Actual stock-kernel execution record

- Workflow: [Standalone ERH proof, run 49151536087, job 151199306459](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/actions/runs/49151536087/job/151199306459)
- CI commit: `10fd6350a6ed51deb15a04b6bebf16e544974931`.
- Conclusion: success. The source inventory, stock Lean installation, and replay steps succeeded.
- The two complete Git tree listings were compared. **19/19 XZ proof parts and the manifest have unchanged Git blob IDs** at the manuscript's pinned revision. The verifier and the exact statement source also have unchanged blob IDs.

Relevant lines from the retrieved CI log (UTC):

```text
2026-12-13T19:11:12.5898214Z SOURCE_INVENTORY_PASS 5491 modules, 164731 declarations
2026-12-13T19:11:40.2915041Z EXPORT_SHA256 50c6ed126bb79b0f0f05eaf67e7b7f27493b4152a3eeaac06b148d723c702e17
2026-12-13T19:11:40.2916058Z STATEMENT_SHA256 8d643a7bfc9a64c77bcb8975116aa6951ed9875921096fe5b7a6358b1dd70480
2026-12-13T19:11:52.5689040Z AXIOM Classical.choice
2026-12-13T19:11:52.5689394Z AXIOM Quot.sound
2026-12-13T19:11:52.5689683Z AXIOM propext
2026-12-13T19:11:52.5690154Z ROOT FieldTarget.FiniteGrid.supplied_erh TYPE ExtendedRiemannHypothesis.Statement
2026-12-13T19:11:52.5690779Z Running leanchecker --from-export in an empty directory...
2026-12-13T19:33:18.4589313Z Lean default kernel accepts the solution
2026-12-13T19:33:18.4589938Z STANDALONE_ERH_PASS FieldTarget.FiniteGrid.supplied_erh
```

The pinned compiled-module replay record separately reports 164,731 closure declarations, 164,728 replayed at trust zero, and `BODY_EQUAL`. The dependency report records 5,491 source modules, 942 grid objects, 216 watched paths, 322 named exclusions, and 761 contributing upstream OpenAI modules. These are source-record counts; they are not an independent review of every imported theorem.

The manuscript now references the successful CI job directly and pins its checkout command. The optional statement-only reference re-export comparison is distinct from the hash check and is not established by the retrieved job log. No new local kernel replay was performed in this audit: neither Lean nor the physical Windows checkout was available. The historical saved Windows records were reviewed. No repository modifications or Work mode were used.

## 3. Source references, PDF and reproducibility

- The original 102 distinct pinned source paths were compared with the complete Git tree: 101 existed; one was corrected. All five newly added pinned source paths exist. Revised total: **107/107 pinned source paths** resolve in the tree.
- Repository tree: 10,147 entries, including 8,783 file blobs and 5,500 paths ending in `.lean`. This is distinct from the 5,491-module proof-source archive, which includes library modules.
- Recompiled the revised LaTeX with `latexmk`/pdfLaTeX. No undefined references, overfull boxes, or final compilation warnings were reported. Minor underfull-box diagnostics remain in dense table prose.
- Rendered and reviewed the revised PDF. Removed three unnecessary continuation pages by shortening redundant prose and compacting the source register without dropping its links.
- Final PDF: 69 pages, 79 bookmarks, 636 link annotations; no blank pages, unresolved `??` markers, out-of-page text blocks, or invalid internal destinations found by the automated scan.
- Final PDF SHA-256: `159fa494f9d79964b9aac38d1e4be3cf16286ec26a15535aafee237343dcc3d5`.

## Scope of conclusion

The audit found and repaired source-to-manuscript mismatches. It did not find a conflicting target type or replay result in the inspected terminal proof chain. It corroborates the recorded successful stock Lean replay with unchanged proof data, rather than claiming to have freshly executed the full 1.849 GB export or independently re-proved every theorem in its dependency closure. The paper is an exposition and cross-reference of the repository's formal result, not a complete handwritten proof of all 164,731 declarations. The original PDF and TeX remain unchanged.
