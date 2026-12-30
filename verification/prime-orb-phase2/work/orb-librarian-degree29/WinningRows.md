# Winning rows and equality in the reciprocal degree bound

Written argument over any field. No independent Lean check of this argument is claimed.

Write S_i for the support of row i, r_i = |S_i| and c_j for the support size of column j. Only supported entries appear in the rational charge Q = ∑_{M_ij≠0} 1/(r_i c_j). Zero rows and columns are harmless, including the empty matrix.

## A fixed order suffices

Order the rows by (r_i, tie index), with distinct tie indices chosen once. For every nonzero column j let w(j) be its first supported row. Let W be the winning rows, and n_i the number of columns won by i. The winning rows are independent. In a nonzero linear dependence, choose the last winner carrying a nonzero coefficient and evaluate the relation on a column won by that row. All earlier rows vanish there and all later coefficients vanish, contradicting the nonzero product in the field. Equivalently, selecting one won column for each winner exhibits a lower triangular minor with nonzero diagonal.

In Mathlib the row argument can use Fintype.linearIndependent_iff, then LinearIndependent.rank_matrix on M.submatrix Subtype.val id with winner subtype W, followed by Matrix.rank_submatrix_le (LinearAlgebra/Matrix/Rank.lean lines 608 and 322). No assumption about an order on the field enters.

For each nonzero j, q_j = (1/c_j) ∑_{i:j∈S_i} 1/r_i ≤ 1/r_{w(j)}. Summing yields Q ≤ ∑_{i∈W} n_i/r_i ≤ |W| ≤ rank M. There is an exact deficit identity

    rank M − Q
      = (rank M − |W|)
      + ∑_{i∈W} (r_i − n_i)/r_i
      + ∑_{j:c_j>0} (1/c_j) ∑_{i:j∈S_i} (1/r_{w(j)} − 1/r_i).

Every summand is nonnegative. The first is integral, so deficit below one already makes the winners a row basis. The second detects any winner that loses a supported column, even in a degree tie. The third detects any column incident to unequal row degrees. Transposing gives the complementary column test.

## Equality classification

When Q = rank M every nonzero column sees a single row degree, and each winner wins its entire support. Thus the winning supports are disjoint and partition the nonzero columns. The winners are a basis of the row span. Every nonzero row is a combination of winners whose nonzero coefficients give a disjoint union of their supports, with no cancellation possible. Pick one participating winner. Its columns meet the given row, so its degree equals the whole row's degree. This leaves room for no further participating winner. Each nonzero row is therefore proportional to exactly one winner.

After independent row and column permutations and ignoring zero rows or columns, the matrix is block diagonal with full-support rank-one rectangular blocks. Conversely, an a by b block of this form contributes ab/(ba) = 1 to Q and one to rank. This proves the characterization including the empty collection of blocks.

For a flattening, equality forces two nonzero fibers on the same side to have disjoint supports or identical supports and proportional values. On each occupied rectangle all two-by-two minors vanish. These checks are local to each flattening. No claim about simultaneous equality in other inequalities or a square-size conclusion is needed.
