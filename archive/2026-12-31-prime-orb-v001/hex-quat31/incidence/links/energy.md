# Signed slot energy

**A single four-beam measurement per mark retains at least the full unnormalized Fejér lower bound.** A single three-coordinate physical projection can lose everything.

## Link

Use paths relative to work. In orb-lean31/Mixed31/Signed31.lean:272,413–463 take six slots in arithmetic order a,b,c,o,z,k. For real signed c and both branch squares 1, put x_e = Σ c(u+v)/2 sin(ℓθ), y_e = Σ c(u−v)/2 sin(ℓθ). Assume L≥2, each slot individually ordered with 0≤θ≤π/2, θ_j−θ_i≥(j−i)d for i≤j, θ_i+θ_j≥(i+j+1)d, d>0 and Ld≥4π (d can vary by slot). Then two_marks gives one 1≤ℓ<L with E=raw x+raw y ≥ 3L Σ c²/[8(L−1)]. Signed31A.log reports three standard axioms. For nonsign branches, joint instead uses Σ c²(u²+v²)/2, so a zero branch paired with a sign halves its weight.

Use axes from orb-three29/JointRotor.lean:44 to negate coordinate 4 (DB to BD). Then OrbJoint.parseval applied to axes x + i axes y gives exactly E. Equivalently apply OrbCommon29.energy6 twice. No identification of the older shell slope τ with the new branch signs is needed.

For either real stored vector v, OrbJoint.total and exchange at orb-three29/JointTwelve.lean:35–52 give
0 ≤ divPower v ≤ 4 raw v, hence raw v ≤ four v ≤ 3 raw v.
Both ends are sharp at (1,1,1,0,0,0) and its stored dual (0,0,0,1,−1,1) respectively. Thus four(axes x)+four(axes y) ≥ E. With the original divisor 4 and the dual beams dropped one retains E/4. Including both dual readings restores E exactly. Independent integer enumeration of all 729 ternary six-vectors using the four tri expressions verified both identities and bounds, with endpoint powers 3 and 9 at raw 3.

## Pooling

phase-common29/OrbGram29.lean:37 split6 gives 6E as squared pooled masses of both marks plus twice their triangle energies on opposite sums plus three times squared opposite differences. Thus normalized mass pooling keeps exactly the first term divided by six. Keeping opposite sums normalized by √2 loses exactly half the squared opposite differences. With one common θ=π/4 per occupied slot, d=π/2, L=8, u=v=1, weights +1 on a and −1 on o, both poolings vanish at every harmonic while E at ℓ=1 is 1. A single physical R of phase-common29/README.md:36–57 also vanishes for equal positive a,b,c alone at the same angle. R and R′ together recover 4E before division by four, summed across both marks. These are admissible abstract slot tests, not claims of equal prime phases. If pooled nodes can be reordered to satisfy the full spacing hypotheses globally, apply two_marks to one slot instead. Slotwise spacing alone cannot do that.

## Evidence

Pinned orb-lean31/FejerPair31/FejerPair31.lean:9–13,38, source cbc58eafd87d867ab6e371d90935f069822a8084cfcdded6025c511be667fc5a, revision 267d5de8674ef9a7576c3fce4899207c0ffef3ca1be740a0e0acf5981c456a1b, loaded 5317204. For arbitrary natural N,L and real sequences c,θ, twice the sum of S(p−q)² over p,q<L equals Σ c_i c_j [D(θ_i−θ_j)−D(θ_i+θ_j)], D(t)=Σ cos((p−q)t). No spacing premise. Full frozen graph 830b62130f9b8545a9a093b9f271e5dd97a85eebeb574f61135ed7915c7007d8 complete, 13821 reached, zero missing, standard three axioms, back-edge flag. Signed31.lean:213,323 has its own copy consumed by frame, no separate loaded consumer of the pinned declaration confirmed.

OrbJoint.parseval leanref-203b722078eb839fbd76c94ffd6e5bf062a6484f1664557b00000000004ccdb3 and OrbCommon29.split6 leanref-242f40fe96356f2b8793deb0b3d2a9d84a9ea5e648375ee700000000004e3b56 are independent older interfaces. The first discovery bridge phase-combine29/PhaseCombine29.lean:94–99 consumes OrdinaryIntervals via phase-series29/PhaseSeries29.lean:99 given SeriesBound to reach ArithmeticBound. This energy lower bound supplies no such upper estimate. Composition here is written only, without a new Lean replay.
