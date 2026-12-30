# A direct trace route to the minority-count basis

The goal concerns the polynomial obtained after adding two whole traces and changing the sign. There is a way to keep the word order throughout the calculation without enumerating its Laurent coefficients.

Write A and B for the two matrices. Set a = tr A, b = tr B. For the actual letters, c+d = 1, cd = 1 and zu = 1, where d denotes the conjugate phase and u the inverse of z. Matrix multiplication gives

    det A = det B = 2
    a+b = t = z+u
    ab = t²−3
    tr AB = −ab−2.

These identities make no appeal to an eigenbasis shared by unrelated primes. The trace expansion works on every pair satisfying the displayed invariants.

## A parity-preserving integral correction

For any nonempty word w of length n, let m be the ordinary commutative product of its letter traces. Then

    tr w = m + 2 e

where e is an integral combination of monomials in a and b of degree at most n and parity n. The empty word has trace 2, so the correction claim is made only for nonempty words. The proof uses induction by length. For two equal adjacent letters use the two-by-two Cayley–Hamilton identity. It handles both A A U and A B B U. The remaining length-three prefix is A B A. In this case the matrix identity is

    A B A = tr(AB) A + 2 (B − b I).

For the suffix U the correction becomes

    −ab e(AU) − m(ABAU) − tr(AU) + tr(BU) − b tr(U).

The first two summands have the full degree allowance. The others use the allowance smaller by two. The length-two mixed case uses tr AB = −ab−2 directly. All these formulas apply with the two generators interchanged.

Pairing e with its swapped evaluation reduces each monomial pair to

    (t²−3)^min(i,j) L_|i−j|(t),
    L₀ = 2, L₁ = t, L_{k+2} = t L_{k+1} − (t²−3) L_k.

Thus the signed paired polynomial is minus this expression for the word counts, plus twice an integral polynomial of the same degree allowance and parity. This justifies the reduction modulo two directly on integral rows. The balanced row has L₀ = 2, making divisibility literal.

## The divided row and the rational span

At t = 0 the trace identities allow the matrix with rows (0,−2), (1,√3), and its negative. This specialization is legal because the polynomial expansion works on *every* frame with the four scalar invariants. Its square has trace −1 and determinant 4. For length 2q and q copies of each sign the divided value is (−1)^(q+1) times the trace of the q-th power of that square. The integral recurrence yields an odd value for every q positive.

Place this divided row first if the length is even. The unbalanced rows have zero constant term modulo two. Their reductions at t = 1 have distinct initial orders 2j. The tests of the constant term and of these Taylor coefficients therefore give a triangular matrix with unit diagonal modulo two. Its integral determinant is nonzero, giving rational independence. Undoing the permutation and rescaling the divided row preserve independence. Finally every term belongs to the span of the powers with the required parity, which has at most the number of chosen rows as its dimension.

The argument avoids needing a formula for individual Hamming coefficients. It does not by itself check equation (248).

The complete argument passed [Minority-3.log](Minority-3.log). See [the general theorem](Minority.lean#L684) and [the original phase and unit-circle specialization](Minority.lean#L944).
