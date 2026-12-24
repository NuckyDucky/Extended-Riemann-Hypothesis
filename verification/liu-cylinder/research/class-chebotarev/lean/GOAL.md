# Goal

Prove `ClassBound K g β` for every g ∈ Gal(K/ℚ) from a zero-free half-plane for ζ_K.
Then feed these bounds to Theorem R (`LadderReverse.margin_of_class_bounds` in
`~\ERH-Link\margin-ladder-20261223\LadderReverse.lean`) to get
`MarginGuard K J (· ≠ 1)`.

Route: ζ_K = ∏ L(s, ρ) over the characters of the abelian pieces. The zero-free half-plane passes to each
nonprincipal L(s, ρ) (`GaloisCharacterZF.lean`). Polynomial growth in vertical strips (Phragmén–Lindelöf,
`HeckeGrowth.lean`) feeds a contour shift that gives θ_ρ(x) = O(x^β log² x) for each ρ ≠ 1. Character
orthogonality then gives `ClassBound K g β`.

This folder supplies the growth step and the transfer of the zero-free region to each character.
See `PORT.md` for what is verified.
