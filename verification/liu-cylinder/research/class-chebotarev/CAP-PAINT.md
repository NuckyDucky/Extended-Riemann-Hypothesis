# Working the one-J cap from both ends (2026-12-23)

The goal is the cap `GreenGrid.Pair K J` at J = 100000, which currently comes
from the tensor obstruction (`matrix_pair`). Your painted guards
(work/lean-night/local/quaternion, `GreenQuatGuard*`) already reduce it:

```
Small K J use  --guard-->  Guard K J use  --pair-->  Pair K J
Small: at cofinal powers b = q^k, m = b^J,
       bill g P q b m < (c³/16)·log m·(b/m)
bill = log q · price(sample g b m (c/2)) depth (−2 log b) (2 log b)
```

`mesh_bound` (proved) gives the other side: Excess ⇒ bill ≥ (c³/16)·log m·(b/m).

## Bottom-up: the paint price is a cylinder volume (Lean, `lean/PaintVolumes.lean`)

Passes on 4.37. Axioms are [propext, Classical.choice, Quot.sound]. No `sorry`.

| Theorem | Statement |
|---|---|
| `price_eq_pos` | paint price = P, the positive cylinder volume of the leaves |
| `net_eq` | signed net `read.1` = P − N |
| `fees_eq` | accumulated quaternion fees `read.2` = 𝒜 = min(P, N) |
| `price_net_fees` | price = max(P − N, 0) + 𝒜 |
| `bill_eq` | bill = log q · P(sample) |

From the compiled library, `primeWeight g p = mass g p · dLog p` with
dLog p = (p−1)·log p/p². So over ℚ (g = 1) the sample is a short-interval
Mertens sum:

  sample(u) = Σ_{X e^(u−h) < p ≤ X e^u} (p−1)·log p/p² − h.

## Top-down: what the cap demands

X = m²·b^100 = b^(2J+100), and the window is Y ∈ [X b^−2, X b^2]. Write
E(Y) = √Y·sample. Then P ≤ X^(−1/2)·b·4 log b·sup E⁺ (plus the mesh term),
and the target is (c³/16)·J log b·X^(−1/2)·b^51. So it suffices that

  **sup E⁺ ≲ (c³J/64)·b^50/log q**, that is, the positive excess of the
  short Mertens sum ≤ Y^(−1/2 + 25/(J+50)) on the window.

Two features of this target matter:

1. **One-sided.** Only the excess (P) is priced. The deficit side N
   enters only through 𝒜 = min(P, N) ≤ P.
2. **Opposite sign to the Xi deficit.** Xi's `RootBound` bounds the deficit
   y/2 − S(y) + S(y/2). The cap bounds the excess. Together they make the
   two-sided bound, and each route carries one side.

## The data (`numerics/cap_sample.py`, primes ≤ 2·10^8, h = 1/4)

| Y range | mean E | max E | min E | frac E>0 | P/N volume |
|---|---|---|---|---|---|
| 10^4–10^5 | −0.146 | +0.913 | −1.348 | 0.34 | 0.36 |
| 10^5–10^6 | −0.139 | +0.779 | −1.228 | 0.37 | 0.37 |
| 10^6–10^7 | −0.150 | +0.956 | −1.205 | 0.34 | 0.34 |
| 10^7–10^8 | −0.150 | +0.962 | −1.136 | 0.32 | 0.34 |
| 10^8–2·10^8 | −0.081 | +0.742 | −1.246 | 0.40 | 0.54 |

- √Y·sample stays inside ±1.4 throughout. It doesn't even reach log² Y
  (max E/log² Y falls from 0.009 to 0.002).
- **The excess side is the minority side.** It is positive about a third of
  the time, and the positive volume is about 1/3 of the negative volume.
  The mean is negative (−0.15). That bias is the prime-square term:
  primes only, without prime powers, shift E by about −2(e^(h/2)−1) ≈ −0.27,
  and part of that is offset.
- So in the data the net is negative, price = 𝒜 = P, and the cap is
  reading the *small* cylinder volume.

## Where the two ends meet

The bottom-up target is now a concrete one-sided statement about our own
cylinder, at one J:

> **Cap target (one J).** On the window Y ∈ [X b^−2, X b^2], the positive
> cylinder volume P of the short Mertens sample is at most
> X^(−1/2)·b^51·(c³J/64)/log q.

What the work already supplies toward it:

- `fees_eq`: P = max(net, 0) + 𝒜, so it is enough to control the net
  and 𝒜 separately.
- The net is one integral of the sample. GreenQuatGuardExchange/Flow
  (`exchange`, `bridge`) transpose it into a single ordinary prime sum over
  one interval (its header: "The final integral runs over one ordinary
  short-interval prime sum"). So the net is one long Mertens deviation, and
  in the data it is negative.
- The prime-square bias is an explicit negative drift of size
  ≈ 2(e^(h/2)−1)/√Y (classical; not yet in Lean). It pushes the net
  below zero, which is the direction the cap wants.

Next steps, steering by this:

1. Prove in Lean the exchange form of the net: net = (one interval prime
   sum) − (length)·h, using `GreenQuatGuardExchange.exchange`.
2. Split off the prime-square term explicitly. Primes vs Λ differ by
   Σ_{p²} log p/p², a definite negative shift of order Y^(−1/2).
3. Bound 𝒜 = min(P, N) using N. In the data N ≈ 3P, and 𝒜 ≤ P ≤ N.
   The Xi deficit chain (`XiBlocks`) already handles persistent deficit
   neighbourhoods, which are the N side.

## Step 1 done: exchange form of the net (Lean, `lean/PaintExchange.lean`)

Passes on 4.37, standard axioms, no `sorry` (one unused-variable lint).

| Theorem | Statement |
|---|---|
| `net_grid` | net of the paint at depth n = right-endpoint grid sum Σ_{i<2^n} δ·f(a+(i+1)δ), δ = (b−a)/2^n |
| `net_exchange` | for a painted sample: net = Σ_p w_p·(δ·#grid points in [z_p, z_p+h]) − (b−a)·c, *exactly* |
| `count_overlap` | δ·#grid points in [l,u] ≤ overlap([l,u],[a,b]) + δ |
| `integral_exchange` | ∫_a^b sample = Σ_p w_p·overlap_p − (b−a)·c (via `box_value`) |
| `net_le_integral` | **net ≤ ∫_a^b sample + δ·Σ_{z_p ∈ [a−h,b]} w_p** |
| `sample_net_le_integral` | the same for the cap's `sample` (mass(g⁻¹)·dLog weights) |
| `count_le`, `net_le` | a cruder form, net ≤ (h+δ)·W − (b−a)c. Its h-spill term is O(1), too big for the cap, so it is superseded |

Each prime is moved onto its own moving window. This is the discrete
counterpart of `GreenQuatGuardExchange.exchange`, now carried out on the
paint tree itself.

**Sizes against the cap.** The error term is the mesh δ times the window's prime weight,
about mesh·(4 log b + h)/[K:ℚ]. The mesh is min(c/4, (c³/64)(b/m)/log q), so
log q·δ·W ≈ (c³/16)·(b/m)·log b/[K:ℚ]. The cap's target is
(c³/16)·J·log b·(b/m). **The mesh error fits under the target with a factor of J
to spare.** So the net side of the cap is exactly the integral of the sample.

**Data (`numerics/net_integral.py`, b = 3, h = 1/4, primes ≤ 2·10^8).**
√Y₀·∫(window) sample is negative in **every** window tested:

| Y₀ range | mean | max | min |
|---|---|---|---|
| 10^5–10^6 | −0.786 | −0.710 | −0.876 |
| 10^6–10^7 | −0.764 | −0.673 | −0.862 |
| 10^7–2·10^7 | −0.747 | −0.678 | −0.840 |

So in the data max(net, 0) = 0, up to the mesh term.

## Where this leaves the cap

Combining `PaintVolumes` with `PaintExchange`:

  bill/log q = price = max(net,0) + 𝒜 ≤ max(∫ sample, 0) + mesh·W + 𝒜.

- The **net** part has turned into one integral of the sample, which is negative
  in the data with a margin of about 0.75/√Y. The prime-square drift accounts for
  much of that margin (predicted ≈ −1.4/√Y₀ over this window; partly
  offset).
- What remains is **𝒜 = min(P, N)**, the cancellation the quaternion fees
  record. Since 𝒜 ≤ P ≤ N, the next step goes in through the deficit volume N.
  That is the side Xi's `RootBound`/`XiBlocks` chain already controls.

Next steps:
2. Prime-square drift in Lean: write Σ_{p} as Σ_Λ minus the squares, which gives a definite
   negative term of order Y^(−1/2) in `integral_exchange`.
3. Bound 𝒜 through N: connect the cap's deficit volume to the
   Xi deficit y/2 − S(y) + S(y/2).
