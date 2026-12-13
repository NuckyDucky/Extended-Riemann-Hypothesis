import OrbitRescale
import OrbitDenseRound

/-!
# Rounded excess at the preserved prime center

The regularity statements are at the narrower scale t. Only the carrier
inclusions and the reading of the prime weight are transported to t^A.
The band interfaces are those of OpenAI math, Primes/Scale.
-/
namespace FieldTarget.OrbitRescale
open Real Filter
open scoped ComplexConjugate
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {A J t : ℕ}

theorem log_ratio (ha : 2 ≤ A) (hJ : 0 < J) (t : ℕ) :
    log ((t ^ exponent A J : ℕ):ℝ) =
      ((exponent A J:ℝ) / (A*J:ℕ)) * log (((t^A)^J:ℕ):ℝ) := by
  have h : 0 < ((A*J:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (show 0 < A by omega) hJ
  rw [← pow_mul, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    ← mul_assoc,div_mul_cancel₀ _ h.ne']

theorem excess (ha : 2 ≤ A) (J : ℕ) (ht : 1 ≤ t)
    (q : ℕ) (H core : Band) (d : ℕ) (w : Nat.Primes → ℝ) :
    BandExcess t (t ^ exponent A J) q H core d w ↔
      ∀ s ∈ H.carrier,
        log q / d + (((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1)) ≤
          core.weight (s / Xval (t^A) ((t^A)^J)) w := by
  unfold BandExcess
  rw [scale ha,ratio ha J ht]

variable {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ}
  {d : ℕ} {ρ : ℂ}

theorem rounded
    (hexp : Gaussian.Explicit w r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0)
    (ha : 2 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (hw : ∀ g p, 0 ≤ w g p) (hw' : ∀ g p, w g p ≤ log p.val / p.val)
    (J q : ℕ) (hq : 1 < q) :
    ∃ g c, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      let m' := t ^ exponent A J
      ∃ H L core, RegularH t m' c H ∧ RegularL t m' q L core ∧
        BandExcess t m' q H core d (w g) ∧
        H.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧
        L.carrier ⊆ Set.Icc (1/((t^A:ℕ):ℝ)) ((t^A:ℕ):ℝ) ∧
        ∀ s ∈ H.carrier,
          log q / d + (((t^A:ℕ):ℝ) / ((t^A)^J:ℕ)) / (t:ℝ)^(51*(A-1)) ≤
            core.weight (s / Xval (t^A) ((t^A)^J)) (w g) := by
  obtain ⟨g,c,hc,h⟩ := spread hexp hmain hconj hreal hρ₁ hpole ha hcut J q hq
  refine ⟨g,c,hc,?_⟩
  filter_upwards [h, OrbitDenseRound.rounded (q := q) hq (pos (J := J) ha),
    eventually_ge_atTop 1] with t hs hr ht
  obtain ⟨H,hH,hread,hsub,_⟩ := hs
  obtain ⟨L,core,hL,he⟩ := hr H d (w g) hH.subset (hw g) (hw' g) hread
  exact ⟨H,L,core,hH,hL,he,hsub,hL.subset.trans (window ha ht),
    (excess ha J ht q H core d (w g)).mp he⟩

end FieldTarget.OrbitRescale

#print axioms FieldTarget.OrbitRescale.log_ratio
#print axioms FieldTarget.OrbitRescale.excess
#print axioms FieldTarget.OrbitRescale.rounded
