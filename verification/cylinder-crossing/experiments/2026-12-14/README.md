# Adversarial and bitwise crossing controls (2026-12-14)

Separate research extension to [the finite cylinder development](../../README.md), based on main revision `39a4e2ea22cb7407ad632ab3a62d696375565609`. These controls do **not** replace the existing proof term, establish `BalancedCounts` for arbitrary lists, or remove the subsequent price/mirror/digit dependencies.

## Exact integer replay

The original experiment archive SHA-256 is `a2843d9dadecab2654caca1fec9187470d461bb0ed2bd89b75f13248674976dd`. This directory preserves a compact reproduction: five sparse signed block witnesses, random seeds and exact hashes of the regenerated full counter arrays, plus the bitwise replay source and its recorded output. The original search (MILP/LLL) is not needed for replay. NumPy 2.3.5 is pinned to reproduce the random masks exactly.

| Width | Alphabet | Counters | Positive words | Negative words | Match difference |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 256 | 8 | 32 | 32 | 4 |
| 9 | 512 | 16 | 56 | 56 | 4 |
| 12 | 4096 | 24 | 96 | 96 | 4 |
| 15 | 32768 | 32 | 112 | 112 | 4 |
| 8 | 256 | 22 | 88 | 88 | 4 |

The first four lists consist of full-width hash counters constructed to agree with the crossing on all 128 initial parity blocks. The last adds 14 controls/dense binary terms. Each replay checks legal hash widths, the exact hash array digest, equal initial readings, all three-site marginals, disjoint unit signed support, zero total difference for every counter, and target difference four. The largest experiment has injective *joint* hash codes on the 16384 paired labels; a single hash need not be injective.

For the signed bitwise controls let P(a,b,c,d) = [a=d][b=c], Q(a,b,c,d) = (b-a)(d-c) for binary inputs. The crossing Y = P+Q has the two legal width-one realizations checked in the script. Multiplying the identity over w bits gives a family of 2^w signed terms. Selecting a different contrast for each of two fixed bits produces a product test: each local contrast takes values 2 on its designated term and 0 on the other. For the remaining bits the two single-input selectors return 1 on the designated term and 0 on the other. Thus the factorized test against the family has pairing 4 on the omitted term and 0 on every other term. The two contrasts vary opposite site pairs, so every three-site marginal vanishes; their two eight-word supports give 64 distinct words with unit signed multiplicity. The Python replay checks every omission through width 8 (508 omissions). A single repeated adjacent-bit parity test can miss the Q term entirely.

The full family uses N terms, not the required subexponential budget. The 64-word witness annihilates the other signed terms in this specific family; it does not assert annihilation of every individual nonnegative term obtained by expanding their signs. Arbitrary mixed-width independent ordinary lists remain the research target of `CylinderCore.lean` and `CylinderBalanced.lean`.

## Reproduce

From this directory, with Python 3.10+ and NumPy 2.3.5 installed:

    python -I -B replay_adversarial.py
    python -I -B cylinder_bitwise_controls.py --output /tmp/cylinder_bitwise_controls.json
    cmp cylinder_bitwise_controls.json /tmp/cylinder_bitwise_controls.json

The local integer identities, word recurrence and factorized pairing are separated into `BitwiseIdentity.lean` for stock Lean 4.35.0, without imported tensor theorems. The existing Cylinder crossing workflow retains the original 98-root replay and runs these experimental checks separately; see the action result for the status of the new Lean source. The full arbitrary-width multiset embedding and generalized obstruction have not been certified by this addition.
