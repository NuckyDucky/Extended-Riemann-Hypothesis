# Two alphabet sizes in the signed-list theorem

All six signed-list theorems and all six quaternion marking consequences passed with the shared Lean 4.37.0 compiler. For every binary list of the indicated length, the separator is integral with pointwise magnitude at most \(2^{Cw}\). Each marking theorem gives the original two criteria and one marking common to both scans. See the [count and threshold argument](../flags/Unequal.md) for the derivation and the [signed](PrimeOrbUnequalHeight29.lean) and [marking](PrimeOrbUnequalScans29.lean) statements for the exact quantifiers.

| Condition | \(C\) | Signed closure | Marking closure |
|---|---:|---:|---:|
| \(2r+25\le3w\) | 37 | 15,158 | 16,869 |
| \(2r+52\le3w\) | 27 | 15,158 | 16,869 |
| \(5r+97\le8w\) | 7,286 | 15,159 | 16,870 |
| \(5r+161\le8w\) | 749 | 15,159 | 16,870 |
| \(11r+361\le18w\) | 65,132 | 15,227 | 16,939 |
| \(11r+451\le18w\) | 22,775 | 15,227 | 16,939 |

The [audit](PrimeOrbUnequalAudit29.lean) followed the types and values of all twelve roots in one loaded environment. Each count includes the root. It checked every referenced declaration, the requested paths and the same 60 exclusions per root. It found no missing constants. The only axioms were Classical.choice, propext and Quot.sound. The only 13 OAI declarations reached belong to the Crossing interface. The header check also confirms that no QuaternionTensor module was loaded. See the raw audit log, [summary with log hashes](evidence/Summary.json) and capture receipts. This is a check against shared imports. A fresh replay of all dependencies would require a separate build.

Use the ordered signed library list or marking library list with the shared guard. The [box log](../../../../reports/orb-phase2-29/simultaneous/unequal/evidence/PrimeOrbUnequalBox29-1.log) records style warnings about an unnecessary tactic combinator and a deprecated conditional rewrite. The checked source and receipt are retained together.

The two numerical second-box conditions have the same threshold if one allows the height constant to change. The gains concern the size of the integer readings at each fixed list range. They do not establish the exponentially long list criterion.
