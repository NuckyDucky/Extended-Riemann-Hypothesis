# Ordered quaternion integration in both price routes

**GOOD NEWS.** [PrimeOrb.QuaternionPrice.pair](PrimeOrbQuaternionPrice29.lean) has the exact old price-pair type. Both the routing proof of Slots.windows and the grafting proof of exact expansion now pass through chronological quaternion integration.

## Source and conventions

QuaternionIntegration-v2, section 1 specifies Hamilton multiplication in walking order and names [PaintPath.planimeter](../../../../liu-cylinder/research/hankel/PaintPath.lean#L54). The supplement checkout was c4bc7ee61694257651aca142b4a2243fb92b0fae. The supplement receipt matches [QuaternionOrder.lean](../../../../orb-cylinder/proofs/QuaternionOrder.lean) at SHA-256 5A048739C1ABB71A4112611898ADBFA0D43ADF896F2B285303F7CFF6F7E8A323. Its fourth-degree commutator is a separate result.

[PrimeOrbQuaternion29.lean](PrimeOrbQuaternion29.lean) imports the actual PaintPath and [PaintSecond](../../../../liu-cylinder/research/hankel/PaintSecond.lean) from the erh437 pin. Put \(q_r=u_r\mathbf j+v_r\mathbf k\) for each rational increment after real casting. Set \(S=\sum q_r\), \(I=\sum_{r<s}q_rq_s\). Earlier factors stand on the left. Grouping the pairs by first element gives the recursive integral. The checked expansion reads
\[
  \prod_r\mathrm{stroke}(q_r)=\mathrm{jet}(1,S,I).
\]
The theorem to_path identifies this product with PaintPath's vertex recursion at any starting point, including empty and open lists. Closing adds \(S(-S)=|S|^2\) to the quadratic coefficient. If \(E\) includes the closing chord, the open scalar is \(E/2-|S|^2\) and the closed scalar is \(E/2\). Their imaginary parts agree.

| Measurement | With straight-chord area \(A\) |
|---|---:|
| CylinderPlanimeter.closedArea | \(A\) |
| Rational Map.area cast to real | \(2A\) |
| Ordered quadratic coefficient \(I_{\mathbf i}\) | \(2A\) |
| Stored mixed jet entry, component \(\mathbf i\) | \(4A\) |
| Real matrix commutator sum, entry \((0,1)\) | \(4A\) |

The mixed jet doubles because its central mark is the sum of two commuting square-zero marks. The orientation test gives \(+1\) for unit horizontal then vertical steps and \(-1\) in reverse order. No fourth-degree scalar is inferred here.

## Price and verification

If \(x+\sum a=0\), prepending \(x\) to \(a\) adds a real quaternion product, with zero \(\mathbf i\)-component. This yields exact rational closure through PaintPath.planimeter and the [rational bridge](PrimeOrbSignedArea29.lean), then the private network substitution. Starting from the [wider comparison](Closure.md), the price proof changes these two inputs and rechecks exactly the 29 affected consumers.

The [audit](PrimeOrbQuaternionAudit29.lean) requires planimeter, open_path, stroke, jet_mul, product expansion, the ordered integral, the new closure and graft and all designated downstream consumers. It excludes the old closure, graft, translate and former endpoints, and rejects imports containing QuaternionTensor. The result reaches **93,844 declarations**, **193 exclusions, 140 required and zero missing**. The [bridge](../../../reports/orb-phase2-29/area/PrimeOrbQuaternion29-4.log) and [price endpoint](../../../reports/orb-phase2-29/area/PrimeOrbQuaternionPrice29-2.log) report only propext, Classical.choice and Quot.sound.

Successful receipts record verified source and object hashes and library order. `QuaternionJoin.json` and `QuaternionAuditInputs.json` are the working inputs. Earlier drafts and QuaternionPriceInputs.json used incomplete import orders. All 288 duplicate top-level object names in the joined roots had matching hashes. I reused the existing SuperZeta-only view under work/alpoge-local-437/price23/view, verifying all 141 objects by file identity and hash against the two pinned roots. No shared links changed.

The refreshed catalogue workflow matched the pinned revision 4d5f55fe057f4659738053f71b7ff32ad7364d86cbc64f022abdfded4f0e5ef4. Its [full graph audit](QuaternionCatalogueAudit.json) found all six requested paths including planimeter, jet_mul and both downstream branches. It reached 93,843 dependencies excluding the root, with a complete graph, zero missing, no requested forbidden path, and the same three standard axioms. Its back-edge flag lists core structures and constructors such as NumberField.mk. These numbers agree with the local traversal after accounting for the root. Both checks use the loaded Lean 4.37 environment. No separate rebuild of all imports was performed. The rest of the original construction remains in use.
