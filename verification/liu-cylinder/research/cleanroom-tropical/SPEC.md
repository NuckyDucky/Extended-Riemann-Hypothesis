# Clean-room specification: tropical comparison and extension theorems

*Written 24 December 2026 for a clean-room Lean proof. This file gives statements and literature only. It contains no proof outline from any prior formalization.*

## Rules for the implementer
- Work only in this folder: `~\ERH-Link\cleanroom-tropical-20261224\`.
- On this machine, read **only** this folder and the Mathlib sources under `~\ERH-Local\L37\stable\.lake\packages\mathlib\` (for API lookup).
- Do **not** open anything else. In particular, do not open any path containing `OAI`, `OpenAI`, `openai`, `Tropical`, `CHECKPOINTS`, `class-chebotarev`, `push-20261224`, `review`, `vendor`, `.codex`, `.claude`, `Documents` or `memory`.
- On the web, use only arXiv (`arxiv.org`) and publisher pages for the papers listed below. Do not open GitHub or any page mentioning OpenAI's mathematics repository. If a search result points there, skip it.
- The goal is a proof traceable to the published literature. Record in `NOTES.md` which paper and section each step follows.

## Setting
`A` is a commutative monoid (`CommMonoid A`) with a join-semilattice structure (`SemilatticeSup A`), where multiplication distributes over joins:

  (D) (a ⊔ b) * c = a * c ⊔ b * c for all a b c.

`R : A → A → Prop` is a relation with:
- (R1) x ≤ y → R x y, where ≤ is the join order of the semilattice;
- (R2) R x y → R y z → R x z;
- (R3) R x y → R (x * z) (y * z);
- (R4) R x z → R y z → R (x ⊔ y) z;
- (R5) R 1 x for all x.

`u : A` is a **power unit**: for every x there is n : ℕ with R x (u ^ n).

A **price** for a relation S on a type with `*`, `⊔` is a function `v : _ → ℝ` with:
- (P1) S x y → v x ≤ v y;
- (P2) v (x * y) = v x + v y;
- (P3) v (x ⊔ y) = max (v x) (v y).

(Literature: in additive notation these are monotone semiring homomorphisms into the tropical (max-plus) reals. The structure (A, ⊔, *) is an idempotent semiring without zero, and R is a semiring preorder with x ≤ x ⊔ y and 1 least.)

## Theorems to prove
State them in your own namespace `CleanRoom.Tropical`, for arbitrary types with the instances above. Pass (D), (R1)–(R5), power units and prices either as explicit hypotheses or packaged in your own structures. A later bridge will supply exactly the hypotheses listed here.

**Theorem C (comparison).** If every price v for R satisfies v x ≤ v y, then for every m : ℕ there is j : ℕ with 0 < j and R (x ^ (m * j)) (y ^ (m * j) * u ^ j).

**Theorem E (extension with constraints).** Let `L U : A → ℝ → Prop` satisfy:
- L 1 0;
- L x p → U x p;
- L x p → L y q → L (x * y) (p + q);
- U x p → U y q → U (x * y) (p + q);
- U x p → U y q → U (x ⊔ y) (max p q);
- U u c for some real c;
- consistency: L x p → U y q → R x y → p ≤ q.

Then there is a price v for R with v x = p whenever L x p, and v x ≤ p whenever U x p.

**Theorem I (extension along a map).** Let `B` be a second type with `CommMonoid B` and `SemilatticeSup B`, and let `S : B → B → Prop` be any relation. Let `v : B → ℝ` be a price for S, and `f : B →* A` a monoid homomorphism with f (x ⊔ y) = f x ⊔ f y. Suppose R (f x) (f y) → S x y, and that f u' is a power unit for R for some u' : B. Then there is a price w for R on A with w (f x) = v x for all x : B.

**Lemma A.** For reals x y c: if n * x ≤ n * y + c for every n : ℕ with 0 < n, then x ≤ y.

## Literature to work from
- V. Strassen, "The asymptotic spectrum of tensors", J. reine angew. Math. 384 (1988) 102–152 (the spectral theorem for preordered semirings).
- T. Fritz, "A generalization of Strassen's theorem on preordered semirings" (Order, 2022; on arXiv).
- T. Fritz, "Abstract Vergleichsstellensätze for preordered semifields and semirings I" and "II" (on arXiv).
- J. Zuiddam's PhD thesis, "Algebraic complexity, asymptotic spectra and entanglement polytopes" (2018), and A. Wigderson and J. Zuiddam, "Asymptotic spectra: theory, applications and extensions" (survey, 2023).

Look these up by title on arXiv.

## Checking
Lean 4.37 with Mathlib only:

```powershell
& '~\ERH-Local\L37\Check-SharedLean.ps1' -Source <file> *> <log>
```

Pass no `-ProjectLib`. Run one file per job. Do not initialize Lake, update dependencies or download caches. Each final theorem must depend only on `propext`, `Classical.choice` and `Quot.sound` (add `#print axioms` lines). No `sorry`.

## Deliverables
- `CleanTropical.lean`, or several files, proving C, E, I and A.
- `NOTES.md`: the literature source for each step, any deviations, and the axiom report.
