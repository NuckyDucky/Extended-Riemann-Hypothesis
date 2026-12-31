# The two Mersenne norms

E31.Pair.at_11 and E31.Pair.at_23 in Pair31.lean respectively prove

| n | signed | mass | reps A | reps B |
|---:|---:|---:|---:|---:|
| 2^11−1 = 23·89 | 0 | 0 | 0 | 0 |
| 2^23−1 = 47·178481 | 1 | 4 | 4 | 2 |

The theorem E31.Pair.turn uses other_balance and first_regular to evaluate any prime >23 represented by B. E31.Pair.two_turns proves the second row for any pair of coprime primes >23 represented by B. The concrete inputs are B(−4,3)=47 and B(166,177)=178481. The prime checks use kernel-checked norm_num. For the first row, E31.Pair.at_89 uses the actual Legendre table through E31.Mass.prime_value. The ordinary mass is zero because ε(89)=−1. Multiplicativity and E31.Pair.mass_zero give both representation counts and the signed value. The exceptional prime 23 needs no unramified assumption. E31.Pair.counts inverts the signed and mass definitions for every nonzero input.

Test.py independently enumerates each representation using (2ax+y)² + 23y² = 4an for a=1,2. The exhaustive square-root and divisibility checks give the explicit signed points in Result.json, including the six points at 8388607.

Check1.log contains eight reports with propext, Classical.choice and Quot.sound only. The Lean 4.37.0 shared checker used stable Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a and ../ConsumerLibs.json. The source SHA-256 71ff3028690c48a5b3cdc56ac46712c23fd92d61daeea29465505fb9e2cd9e09 and object SHA-256 325aba119bb366b308ab4a666222d3496b05ecaac29599fa72f33af6828d5be7 agree with Receipt.json. ConsumerLibs.json includes the captured object for subsequent users.

Night prior on 178481 returned a coincidental numerical substring. History.json, Equiv.json, Get.json and Discover.json track the more useful historical other_balance theorem. Its full historical audit reached 6683 names with no missing names. The shared bridge from_other → OrbCrofton.transfer_of_rule is described in ../README.md and audited in ../Bridge.json. The new calculation directly instantiates other_balance, from_other and first_regular using explicit witnesses. This supplies individual arithmetic values, without a claim of asymptotic cancellation, a new graph audit, or a bounty award.
