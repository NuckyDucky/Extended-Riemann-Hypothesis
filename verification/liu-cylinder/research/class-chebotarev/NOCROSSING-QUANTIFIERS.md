# What NoCrossing asks, and how our lower-bound tools relate to it (24 December)

Read from OpenAI's `Tensor/Diagonal/PatchCrossing.lean`, for comparison only.

## The statement

`CrossingRule`: ∀ A D (D > 0), ∃ C, eventually in w, there exist r ≤ 2^{w/D} terms t. Each term t has:
- widths u_t + v_t ≤ w;
- integer tables t₁, …, t₄ of height ≤ 2^{Cw};
- a dyadic scalar 2^{e_t} with |e_t| ≤ Cw.

For every x₁, …, x₄ there is an integer z with
  |[x₁=x₃][x₂=x₄] − Σ_t 2^{e_t}·contract_t(x) − 2^{Aw}z| ≤ 2^{−Aw}.

Here contract_t(x₁,x₂,x₃,x₄) = Σ_{i,j,a,b} t₁(x₁,i,b) t₂(x₂,i,a) t₃(x₃,j,a) t₄(x₄,j,b), with i, j of width u and a, b of width v. This is exactly the four-cycle term of `numerics/sat_w3`. Its (u,v) type corresponds to the type classes there: H = (w,0), V = (0,w). NoCrossing = ¬CrossingRule.

## Flattening ranks

The crossing tensor X_w = [x₁=x₃][x₂=x₄] has rank 4^w in the flattenings {12}|{34} and {14}|{23}, and rank 1 in {13}|{24}. A (u,v) term has rank ≤ 4^v in {12}|{34} and ≤ 4^u in {14}|{23}.

## Why exact (F₂ or flattening) lower bounds do not directly give NoCrossing

1. **Quantifier order ∀A ∃C.** C is chosen after A and can exceed it. Tables of height 2^{Cw} then make Σ larger than the modulus 2^{Aw}, so z can be anything. Real flattening bounds need z = 0, and that is forced only when the sum stays below the modulus, roughly A > 5C + 2 + 1/D. That regime is the opposite of the adversary's choice.
2. **Dyadic scalars and carries.** With e_t < 0, clearing denominators gives 2^{Cw}X ≡ Σ 2^{e_t+Cw} contract_t (mod 2^{(A+C)w}), up to an error of size 2^{(C−A)w}. Bit Cw then recovers X as a *rounding* of the sum, not as a linear combination. So the F₂ four-cycle rank (the w = 3 question r(X₃) ≤ 7) is **not** directly a lower bound for `CrossingRule`.
3. **Even with z = 0, flattening alone is too weak.** The constraints Σ_t 4^{u_t} ≥ 4^w and Σ_t 4^{v_t} ≥ 4^w are met by two terms, one (w,0) and one (0,w). Our lemmas (ii)–(iii) are exactly what rule out such few-term splits exactly at w = 3: an H term leaves rank ≥ 28, two H terms leave ≥ 16.

## Consequences for the program

- **The two lines today are opposite directions.**
  - The fermion and cylinder line (STUDY-SHIFTED §4a–4k) builds *constructions*: upper bounds, feeding `shifted` and `plane`.
  - NoCrossing is a *lower bound* against approximate, modular, dyadic decompositions with far fewer terms (2^{w/D}) than the trivial 2^w.
  - **No construction can prove NoCrossing.** An independent proof needs a lower-bound method that is robust to both the modular wrap and the dyadic rounding.
- **The finite F₂ work (`sat_w3`) is the exact, non-robust shadow of that question.**
  - It bears on the "rank 2^w" conjecture: is the exact four-cycle rank of X_w equal to 2^w?
  - It does not bear on NoCrossing unless a robustness bridge is found, for example a 2-adic lifting argument that controls the carries in item 2.
  - Such a bridge is the precise open question on the lower-bound side.

## Addendum: the two regimes of C relative to A

- **C < A: exact congruence.** Σ_t 2^{e_t}contract_t lies in 2^{−Cw}ℤ. Its distance to X + 2^{Aw}ℤ is at most 2^{−Aw}, which is below that grid's spacing 2^{−Cw}, so the distance is 0. With M = (A+C)w this gives
  2^{Cw}X ≡ Σ_t (2^{e_t+Cw}t₁)·t₂·t₃·t₄  (mod 2^M),
  an exact four-cycle decomposition over ℤ/2^M.
  - **Flattening survives.** Count image sizes over ℤ/2^M; im(A + B) ⊆ im A + im B gives subadditivity.
    - The {12}|{34} flattening of 2^{Cw}X is 2^{Cw} times a permutation matrix. Its image has 2^{(M−Cw)4^w} elements.
    - A (u,v) term's flattening factors through (ℤ/2^M)^{4^v}, so its image has at most 2^{M·4^v} elements.
    - Hence **Σ_t 4^{v_t} ≥ (A/(A+C))·4^w**, and likewise Σ_t 4^{u_t} ≥ (A/(A+C))·4^w.
  - These are the exact bounds up to a constant factor. As before they are met by two terms, so an exact-regime NoCrossing would need the analogues of lemmas (ii)–(iii) over ℤ/2^M, not just flattenings. That is not attempted.
- **C ≥ A: genuinely approximate.** The 2^{−Cw} grid is finer than the error, so Σ only has to approximate X modulo 2^{Aw} to within 2^{−Aw}. Equivalently, Σ/2^{Aw} mod 1 approximates the tiny tensor X/2^{Aw} on the torus. This is the regime any proof of NoCrossing must handle, and the one OpenAI's diagonalization handles. **No method of ours reaches it yet.**
