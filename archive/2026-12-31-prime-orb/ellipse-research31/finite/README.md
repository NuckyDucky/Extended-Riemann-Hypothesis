# Finite certificates and two written refinements

## Pinned Lean result

[Finite31.lean](Finite31.lean) uses the common definitions of \(\texttt{E31.normRow}\), \(\texttt{E31.row}\), and \(\texttt{E31.row_identity}\) for standalone testing. Retain only one copy of these definitions when integrating the row modules. The public conclusions are:

* \(\texttt{E31.finite_cover}\) covers every row point of norm at most any integer \(D\le827\) inside \([-23,23]\times[-28,28]\).
* \(\texttt{E31.finite_rows}\) bounds the complex row sum in this rectangle by \(2c\sqrt D\) for \(D\ge1\), \(c\ge1\), a bounded unit-norm-or-less \(c\)-periodic weight, and either \(D\le63\) or \(c=1,\ D\le827\). The factor two precedes normalization to signed coefficients.
* \(\texttt{E31.finite_table}\) proves the signed values through 23 for a sequence identified with the rectangle's weighted sum at cutoff 23 for all complex weights. The identification is supplied by the actual representation-count bridge in integration.

The generic \(\texttt{E31.Short.decode}\) uses radix 4096 and reduction modulo 4095 to certify every prefix of a packed histogram with at most 4094 entries. \(\texttt{one_ok,two_ok,three_ok,many_ok,twenty_three}\) are kernel reductions. The first four require only propext in the successful [check3.log](check3.log). The large-period test uses 64 distinct residues for the 63 indices and compares to coefficient four. The first two development logs have proof errors and are superseded. There is no external certificate input.

Source SHA-256 d8fd15aecaed75421ad0f1b0d3befbcb2fb8a1f5853f9b4aaa0953fc284dc793. Object SHA-256 da70d717c6786f8b25526b1faee476bd7d21ef297d592255aaf11f11273c9d9e. [Build receipt](Links.json), [loaded library and pin](Loaded.json), [workflow](WorkflowLatest.json). The single-file check used Lean 4.37.0 commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d and Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a with no project libraries. The queue recorded worker PID 83916, 5.843s wait, 17.391s held, 1304.52 MiB peak resident and 3559.5 MiB peak commit.

The [rows](RowsAudit.json), [cover](CoverAudit.json) and [table](TableAudit.json) full graph audits reached 13,695, 3,833 and 9,911 names respectively. Each graph completed with zero missing names, required paths found, standard graph axiom policies passing and explicitly listed forbidden names absent. The sources import only Mathlib. Graph back-edge flags remain visible in the engine outputs. These checks concern the pinned working graph, without a fresh transitive replay or any claim of bounty credit.

## Written work

[Sharper.md](Sharper.md) gives a row-mean conductor bound \(\sqrt{c\tau(c)}\) on every consecutive interval, plus an independent sharp result for \(c\ge2\). [Diagonal.md](Diagonal.md) gives the simpler diagonal argument, sharp constants when all periods start at 2, 3, 4 or 5, and a separable Fourier proof of sublinear period loss. [The reviewer's dual approach](../review/Dual.md) supplies a stronger asymptotic argument. The new proofs in the two notes here are written only. Reproduce the exact exceptions with Python 3.11 or later under this directory using `python -B Sharper.py` and `python -B Diagonal.py`.

## Library search

[CRT discovery](Discover.json) led to the complete histogram equivalence. It does not itself count incomplete intervals. The [historical inverse discovery](Product.json) found an application of other_balance to the balance premise of from_other for exists_rule. [Its full audit](ProductAudit.json) reaches both but the conclusion classifies prime rules, with no short-range numerical estimate. [Gauss discovery](Gauss.json) led to the quartic line caller where primitiveness of the standard additive character supplies the primitive input to a finite Fourier calculation, [path checked](FourierAudit.json). The mixed even and composite quadratic averages are instead derived directly in the written note. Searches included the declaration histories and equivalents, type searches on ellipse and Gauss symbols, and Night prior scans. No claim of historical novelty is intended.

