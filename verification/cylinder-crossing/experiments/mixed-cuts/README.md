# Mixed digit cuts: independent obstruction for block-factorized lists

This is a restricted, uniform, signed/modular result. The unrestricted
`BalancedCounts` obligation, all-field proof, and published proof exports
are unchanged. No compression/diagonalization theorem is used in the
new argument.

## Hypothesis and common cut

Fix a common partition of the w external bits into blocks of heights
h_i <= B (B is fixed). Each four-site term is a product of local
four-site contractions on these blocks, with internal widths u_i,v_i
satisfying sum_i(u_i+v_i) <= w. Local overallocations are allowed; the
budget is global. Local faces can have entries -1, 0, 1. The external
block partition is shared across the whole list.

For each block independently choose AB|CD (side 0) or AD|CB (side 1).
The target remains the identity after this mixed row/column indexing.
Its row dimension is 4^w. One local matrix factors through at most

    p_i(0) = min(4^h_i, 4^v_i),
    p_i(1) = min(4^h_i, 4^u_i)

integer columns. For the first option contract the two adjacent faces
over their shared index i (respectively j); the exposed indices x,y
give the 4^v_i ports. For the second contract over x (respectively y)
with i,j exposed. If the port cap exceeds the row dimension, use the
row identity and the matrix itself. Every left-factor entry is bounded
by 2^u_i or 2^v_i, or by 1 in the identity factorization. Multiplication
over blocks gives integer factors with left entries bounded by 2^w.
All local contractions and the two factorizations are directly checked
in probe.mjs on the finite examples.

Let d_i count the deficient directions (u_i<h_i and/or v_i<h_i). Each
missing direction loses at least a factor four of its local row budget.
Consequently

    (p_i(0)+p_i(1))/(2*4^h_i) <= (5/8)^d_i.

Since 2*h_i <= u_i+v_i+B*d_i, summing gives sum_i d_i >= w/B.
With l=floor(w/B), the sum over all 2^m mixed cuts of the port budget
of a term is at most 2^m*4^w*(5/8)^l. Sum over all r terms before
selecting the cut. If 2*r*5^l <= 8^l, some single mixed cut has at most
4^w/2 ports across the entire list.

MixedCut.lean certifies this exact integer averaging argument, including
global overallocations and the explicit cofinal budget w=2*B*k,
k>=3, r<=2^k. No real analysis or tensor imports are needed for these
statements. See GitHub Actions for compilation status.

## Integer separation and modular errors

On the chosen cut concatenate the left-factor columns. There are
4^w rows and at most 4^w/2 integer equations, with entries bounded by
N=2^w. The existing CylinderCut.kernel theorem gives a nonzero
integer row test f with |f_i| <= N^6. Fix a column q where f_q != 0.
The test supported on this column annihilates every term and its
target reading is f_q, because the target is the identity in the
mixed indexing. Its l1 norm is at most N^8. Thus the modular error
argument of CylinderSeparation.detect applies with Q>N^8, regardless
of signs or coefficients. The witness is polynomial-height with a
fixed exponent. The existing centering theorem can be applied where
its block-closure hypotheses are available.

This proves the bounded-block obstruction by the stated mathematical
reduction. The Lean file in this directory certifies the port-budget
selection, not the entire new factorization-to-kernel assembly. The
latter uses already existing kernel and modular detection lemmas, with
a new mixed-index embedding still to formalize.

The same argument covers a list expressed as a signed sum of at most
2^k such block-factorized terms in total. Arbitrary original local
masks may couple the blocks and have large separation rank; the
original Term interface does not imply a bounded block expansion.
Tensor powers of an arbitrary fixed-width term only make whole
copies into blocks, which does not give the needed bound at that
original width. These restrictions must not be silently dropped.

## Replay

    node probe.mjs > /tmp/mixed-results.json
    cmp results.json /tmp/mixed-results.json
    lean -DwarningAsError=true MixedCut.lean

The seeded probe checks 800 random global width profiles, 600 exhaustive
sums over mixed cuts, and explicit original-contraction integer witnesses
for 16 signed families. Both ordinary global orientation capacity bounds
exceed half the target dimension in these 16 families, while the mixed
cut meets the budget. Large width 32, 64 and 128 examples check exact
integer capacity arithmetic only, not dense tensors of those sizes.
All integer kernel witnesses in the finite examples are replayed against
the original local contractions, not just against a numerical rank
estimate. No solver is required. The search uses deterministic conditional
expectation to choose a cut and integer elimination to construct a witness.
