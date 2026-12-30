# Six simultaneous marking bounds

[FlagScans](PrimeOrbFlagScans29.lean) joins [the six height theorems](../../PrimeOrbShort29.lean) and the [two quaternion criteria](../quaternion/PrimeOrbQuaternionTest29.lean) in Lean 4.37.0. Every result holds for any family \(t:\mathrm{Fin}\ r\to\mathrm{Term}\ w\) with \(\mathrm{Binary}(t_j)\) at each index and the displayed length condition. The height bound is pointwise \(2^{Cw}\) on an integer function on **all** ordered quadruples. Existence is per list.

| Length condition | C | Arithmetic witnesses (b,h) | Direct count for Flags | Direct count for FlagScans |
|---|---:|---|---:|---:|
| \(2r+25\le3w\) | 86 | (5,79) | 15,124 | 16,830 |
| \(2r+52\le3w\) | 58 | (4,52) | 15,124 | 16,830 |
| \(5r+97\le8w\) | 25,060 | (38,25020) | 15,125 | 16,831 |
| \(5r+161\le8w\) | 2,246 | (19,2225) | 15,125 | 16,831 |
| \(11r+361\le18w\) | 241,705 | (96,241607) | 15,193 | 16,900 |
| \(11r+451\le18w\) | 81,866 | (66,81798) | 15,193 | 16,900 |

## Statement and consistency checks

The two separate existential propositions Marked and Doubled could alone leave different witnesses. The third conjunct Shared supplies **one and the same integer marking** \(f\) for both comparisons at every listed reading and the target. For any reading \(g\), put \(z=\sum_x f(x)g(x)\). The [ordered product identities](../../../../../orb-cylinder/proofs/PrimeOrbQuaternionProduct29.lean) give equality through degree three. At degree four the differences in the two comparisons are \(\mathrm{base}(4s z)\) and \(\mathrm{base}(4s z^2)\). Hence both comparisons commute through degree four on each listed reading, and both first fail at degree four on the target. The moving calibration uses two passes with abscissas \(f(x)g(x)\) and respective ordinates \(+1,-1\). The bound concerns \(f\). It places no additional bound on those products or on the quaternion coefficients.

I compared all six hypotheses in the arithmetic, the signed-list consumer and the shared-mark theorem. Independently evaluating the integer margins at each phase gave Constants. The equations in [the arithmetic proof](../flags/PrimeOrbFlagHeight29.lean) match [Room](../../PrimeOrbTwo29.lean) with \(p\) from the upper side and \(q\) from the lower. Every final exponent is \(C=h+b+2\). Each length condition already implies the necessary positive width. Reflection complements the *padded* split. When a column has strict slack \(u_j+v_j<w\), its actual channel count can only decrease. These inputs allow repeated terms and signed table entries, including zero.

The [first strip](../../PrimeOrbFrame29.lean) prepends a vector killed at every older pivot, giving \(x_j(c_k)=0\) for \(j<k\). The [second strip](../../PrimeOrbFlagBox29.lean) uses both triangular systems for \(j\le k\). The [output rule](../../PrimeOrbFlagSelect29.lean) chooses the last active Y row, or the last active G row if all Y vanish. The cross equations eliminate G at every designated letter. In the second case the nonzero diagonal is \(x_k(c_k)G_k(u)\). The [actual tensor step](../../PrimeOrbTwo29.lean) embeds the resulting mask into one output slice and tests the crossed target there. This recovers the same nonzero diagonal value. The final crossed reading uses the original labeling after any reflection.

These are unconditional bounds for the indicated **linear** list lengths. For fixed positive \(D\), the eventual range \(r\le2^{\lfloor w/D\rfloor}\) still extends beyond these lengths. This argument alone supplies no recurring exponential-list test or price pair.

## Checked environment and audit scope

The ordered library list includes the quaternion supplement, the two DirectProbe paths, the ten arithmetic captures, ten signed-list captures and two scan captures. I matched the signed-list portion of this order to the exact Short receipt. The earlier Flags receipt has Halves before Eighths, while Short has Eighths before Halves. Those two checked directories have disjoint module names. The only repeated module paths in the join are 46 shared SuperZeta objects, all matching both file identity and digest. Evidence preserves 24 source, object and receipt records with the historical library order for each capture, the two project pins and the four core object digests. The audit import appends the successfully checked FlagScans object.

[The scan check](../../../../reports/orb-phase2-29/simultaneous/flags-join/PrimeOrbFlagScans29-1.log) prints the standard three axioms for all six newly joined statements. [The direct walk](PrimeOrbFlagScansAudit29.lean) traverses types and values from each of the twelve roots in one loaded environment. The successful log includes the root in the counts above. All twelve walks found zero missing declarations, only propext, Classical.choice and Quot.sound, and none of the 29 forbidden names. Every walk reaches exactly 13 OAI declarations, all in Crossing under the PatchCrossing owner. They comprise Label, Table, Term, its constructor and projections, and contract. This includes the width evidence and exponent field. No historical obstruction, host estimate or compression proof occurs in those references. Every direct height reaches 19 FieldTarget declarations. The scans reach 62, including the quaternion calculations and their scalar constants. The log records the full unions of OAI, FieldTarget and PrimeOrb names. The broad import header contains 14,581 modules and no QuaternionTensor. The restriction is on reachable declarations, including their types and bodies. The shared imports were reused without a fresh independent rebuild.

## Catalogue comparison

The arithmetic snapshot and [six full arithmetic audits](AuditsLowHeight.json) agree on version and graph. Counts excluding each root are 6,784 at slope 3/2, 6,785 at 8/5 and 6,862 at 18/11. Every full arithmetic graph is complete, with zero missing names, only standard axioms, all required dependencies found, no OAI module and none of the 53 named exclusions. The local-only trace stops at the import boundary and has no role in these full graph counts.

The subsequent [unequal alphabet calculation](../flags/Unequal.md) keeps these gaps and obtains smaller heights. Its [signed-list theorems](../unequal/PrimeOrbUnequalHeight29.lean) and [quaternion markings](../unequal/PrimeOrbUnequalScans29.lean) are checked in a separate project.
