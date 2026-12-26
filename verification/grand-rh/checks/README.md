# Reproducing the numerical tables

I use CPython 3.12.14 with assertions enabled. From this directory, the quick run needs only the standard library. The full run uses NumPy 2.3.5, mpmath 1.3.0 and python-flint 0.8.0. It rebuilds the large inputs in temporary storage. Allow about 1 GiB of memory and 200 MiB of temporary storage.

```sh
python -B Verify.py
python -B Verify.py --full
```

| Files | What the program checks |
|---|---|
| [BudgetTest](BudgetTest.py) · [results](BudgetTest.json) | Exact sign-word energies, two-piece libraries, ordered products and the 64-position recursion. |
| [Seams](Seams.py) · [results](Seams.json) | Five first returns among actual cubic primes, with outward intervals for both costs and the final residuals. |
| [SignAtlas](SignAtlas.py) · [results](SignAtlas.json) | All binary sign strings through length 20, symmetry classes and polynomial equalities. The [proof](../notes/SignClasses.md) explains the specialization test. |
| [Delta and cubic checks](delta/README.md) | Ten saved comparisons including the degree tower, the two-degree reading, and nested cutoffs. |
| [Supplementary calculations](supplement/README.md) | Eleven checks, including rational sums, interval tests and exploratory numerical comparisons. |

The quick run recomputes BudgetTest and Seams and checks the stored Delta evidence. The full run also rebuilds the sign catalogue and all Delta and supplementary calculations. The two linked subdirectories describe their rounding, numerical tolerances and assumptions. A reproduced calculation at finite height alone cannot establish an asymptotic estimate.
