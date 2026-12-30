# Centered scalar checks

Run `python -I -B CenteredChecks29.py` here with Python 3.9+ and assertions enabled. It reads the scalar routines in DigitChecks.py only. The independent route extracts bit chunks of |x| and evaluates the signed power sum directly with integer arithmetic. No polynomial fitting or floating-point thresholds are used.

[scalar_centered](OrbDigitCentered29.lean) uses d=2^a, k=d−1, R=2d−2, m=floor(s/d)+1 and B=2^m. [horner_dyadic](OrbDigitPolynomial29.lean#L54) applies since R+1=2d−1≤2^(a+1) and |x|≤2^s<B^d. Its height is H=B(2d)^k. The same polynomial works at all 4d−3 nodes from −R to R.

The run passed 2,430 inputs and 208,134 scalar-node pairs in 0.673 wall seconds. It covered a from 1 through 6, all signed integers allowed for s=0 through 6, then selected values and carries around multiples of d and large exponents. There were 188 signed endpoints, 52 with d dividing s, including zero exponents. All cases also passed the two separate refinements below. These are finite checks and written arguments, not a Lean replay.

## Save a bit without changing the radix

Since s≤md−1, the highest digit has magnitude at most B/2. The lower digits have magnitude less than B. Thus on |z|≤R the same polynomial satisfies

    |P(z)| ≤ (B/2) R^k + B k R^(k−1) ≤ (B/2)(R+2)^k = H/2.

The last inequality keeps just the first two nonnegative binomial terms. Equivalently induct on k using the geometric sum. This saves one full bit uniformly and requires no balanced carries. For the original same-sign digits the maximum on the symmetric grid occurs at +R.

Two bits uniformly are impossible at the same radix even for arbitrary integral coefficients. Take a=1, d=2, s=3, B=4 and x=7. For P(z)=7−4b+bz the larger endpoint magnitude is |7−4b|+2|b|, at least 5 for integer b. The target H/4 is 4. Slopes with |b|>2 already exceed 4, and the checker enumerates the rest.

## Change the radix only if the evaluation point can move

The strict d-digit rule with magnitudes below B cannot lower m by one uniformly. At q=floor(s/d), even the maximum magnitude from d digits at radix 2^q is 2^(qd)−1, below 2^s. This limitation is specific to the digits.

If d divides s, allow the exceptional top coefficient ±B₀ for B₀=2^(s/d). At x=±2^s take ±B₀ X^k, and use ordinary digits for |x|<2^s. This gives degree ≤k and height ≤B₀(2d)^k. For s=0, B₀=1, the only interior input is zero, handled by the zero polynomial. For nondivisible s, ceil(s/d)=m already. The smaller-radix test is separate from the fixed-radix height improvement. The two savings do not automatically combine.
