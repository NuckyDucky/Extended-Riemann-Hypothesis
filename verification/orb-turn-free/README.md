# Turn weights on the prime cylinder

For a prime \(p>23\) let \(B(p)\) count the integral solutions of
\(2a^2+ab+3b^2=p\), counting both signs. Put \(d(p)=(p-1)\log(p)/p^2\).
We prove that \(z^3-z-1\) has no root modulo \(p\) precisely when
\(B(p)=2\). In the other cases \(B(p)=0\). The prime has weight
\(\tfrac32 B(p)d(p)\) in the turn sum and one sixth of this weight in the
sextic average. On the regular band every prime in the sum exceeds 23.

## Results and hypotheses

* [Swap](proofs/Swap.lean) and [TurnClass](proofs/TurnClass.lean) compute the commutator count and its value on the square of a Frobenius permutation. [WindingPrice](proofs/WindingPrice.lean) proves both directions of the representation test. [TurnPaint](proofs/TurnPaint.lean) accounts for the two signs.
* [VolumeKernel](proofs/VolumeKernel.lean) and [TurnCells](proofs/TurnCells.lean) relate the weighted integral to the prime sum. [TurnBounded](proofs/TurnBounded.lean) compares the integer lifts with the real span at fixed height.
* [TurnLocal](proofs/TurnLocal.lean) proves an equivalence with a strict signed integral inequality on a subinterval of arbitrarily small prescribed maximum length. We choose \(q>1\) before the fixed regularity parameters \(J,c\).
* [TurnMean](proofs/TurnMean.lean) proves the mean estimate with any fixed positive relative error on intervals with a fixed positive minimum length. [TurnMoving](proofs/TurnMoving.lean) explains the role of fixed regularity.
* [TurnSquare](proofs/TurnSquare.lean), [TurnRaw](proofs/TurnRaw.lean) and [TurnFront](proofs/TurnFront.lean) give sufficient conditions for the shrinking error \(6b/M\). The energy bounds in these implications are hypotheses.

The shrinking error estimate and construction of a compatible pair of prices remain separate questions. The separation theorem in the earlier paper retains its historical proof. This check retains OpenAI arithmetic, band and analytic inputs. The [source notes](Ledger.md) describe their role.

## Reproduction

The [workflow](../../.github/workflows/orb-turn-437.yml) checks out both external revisions, installs Lean 4.37.0, resolves locked packages and compiles every project module from source. The Mathlib dependency uses its locked cache. The runner retains the logs and graph for 30 days.

From the repository root with Python 3.11 or later, set OPENAI to the lean directory at openai/math revision 0a7d702ba75db81ba09de7600adeefcd637588c1 and LANDAU to the src directory at Deicyde/riemann-hypothesis revision ba2a065656ec7c638baa601994de3e0245ff6665. For the second command, put Lean 4.37.0 on PATH, use an existing [locked package root](../lean437/check.py) and choose a fresh output path.

~~~sh
python3 -I -B verification/orb-turn-free/Verify.py --plan \
  --openai "$OPENAI" --landau "$LANDAU"
python3 -I -B verification/orb-turn-free/Verify.py \
  --openai "$OPENAI" --landau "$LANDAU" \
  --package-root "$PACKAGES" --out "$OUT" --workers 2
~~~

The first command checks the source digests, ports, imports and query inventory. The second compiles the 1,473 project modules and checks 166 axiom reports from 27 proof files. [ReplayTurn.lean](ReplayTurn.lean) reads the project objects, resolves their imports, replays the project declarations against the upstream library and traverses types and proofs from the reported roots. It checks 27 named theorems explicitly. It rejects missing owners, forbidden names, project axioms and axioms outside propext, Classical.choice and Quot.sound in the traversed closure. The driver records repeated names, partial or unsafe declarations, upstream declarations and module ownership separately.

The graph table records project edges. The closure printed by the driver also follows dependencies in the upstream library. The terminal line beginning VERIFIED requires the actual loaded project inventory to agree with the source plan.
