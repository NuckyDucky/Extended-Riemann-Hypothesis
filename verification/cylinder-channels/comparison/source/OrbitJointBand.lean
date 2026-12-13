import OrbitOneMixPole
import OrbitTwo
import OrbitThird

/-!
# A physical response for every positive exponent

Use the fixed Gaussian variance exposed by OrbitGauss.variance.
For exponent one the entire shift band uses one probability mixture.
For exponent two the physical response uses the deeper of the two cores.
From exponent three the very same core is regular at both scales.
All three use the preserved prime center and the narrow margin t/M.

The Gaussian weight and band definitions are from OpenAI math,
Primes/Gaussian/Kernel and Primes/Scale, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

namespace FieldTarget.OrbitJoint

open Real Filter OrbitRescale
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

def GaussianRead (q t M d : ℕ) (v : ℝ) (H : Band) (w : Nat.Primes → ℝ) : Prop :=
  1 ≤ v ∧ ∀ s ∈ H.carrier, log q / d + 2*((t:ℝ)/M) ≤
    ∑' p : Nat.Primes, w p * (if |log p.val - log (Xval t M) + log s| ≤ log t / 2 then
      weight (log q) v (log p.val - log (Xval t M) + log s) else 0)

theorem GaussianRead.smoothed {q t M d : ℕ} {v : ℝ} {H : Band} {w : Nat.Primes → ℝ}
    (h : GaussianRead q t M d v H w) (hq : 1 < q) : Smoothed t M q H d w := by
  have hB := log_pos (by exact_mod_cast hq : 1 < (q:ℝ))
  exact ⟨weight (log q) v,weight_nonneg hB.le _,
    fun x y => sub_le_iff_le_add'.mp (abs_le.mp (weight_lipschitz h.1 (log q) x y)).2,
    weight_periodic_sum hB.le (zero_lt_one.trans_le h.1),h.2⟩

/-- For each admissible exponent the indicated response precedes the
choice of any shift in H. At exponent one every component consists
of one fundamental interval and one core interval. -/
def Response (B J q t d : ℕ) (H : Band) (w : Nat.Primes → ℝ) : Prop :=
  let M := t ^ exponent B J
  let b := t^B
  let m := b^J
  let T := log q / d + (t:ℝ)/M
  (J = 1 → ∃ (I : Finset ℤ) (a : ℤ → ℝ) (L C : ℤ → Band), (∑ i ∈ I, a i) = 1 ∧
    (∀ i ∈ I, 0 ≤ a i ∧ RegularL b m q (L i) (C i) ∧ (L i).card = 1 ∧ (C i).card = 1) ∧
    ∀ s ∈ H.carrier, T < ∑ i ∈ I, a i * (C i).weight (s / Xval b m) w) ∧
  (2 ≤ J → ∃ L C, RegularL b m q L C ∧
    ∀ s ∈ H.carrier, T ≤ C.weight (s / Xval b m) w)

theorem uniform {B J q : ℕ} (hB : 12 ≤ B) (hJ : 1 ≤ J) (hq : 1 < q) :
    ∀ᶠ t : ℕ in atTop, ∀ (H : Band) (v : ℝ) (d : ℕ) (w : Nat.Primes → ℝ),
      H.carrier ⊆ Set.Icc (1/(t:ℝ)) t →
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ log p.val / p.val) →
      GaussianRead q t (t ^ exponent B J) d v H w → Response B J q t d H w := by
  have hB' : 2 ≤ B := by omega
  rcases eq_or_lt_of_le hJ with e | hJ'
  · subst J
    filter_upwards [OrbitOneMix.scaled hq hB'] with t ht
    intro H v d w sub hw hw' h
    refine ⟨fun _ => ?_,fun h₂ => by omega⟩
    simpa only [pow_one] using ht H v d w sub h.1 hw hw' h.2
  rcases eq_or_lt_of_le (show 2 ≤ J from hJ') with e | hJ''
  · subst J
    filter_upwards [OrbitTwo.uniform hq hB] with t ht
    intro H v d w sub hw hw' h
    obtain ⟨L,_,C,_,reg,_,_,_,win⟩ := ht H d w sub hw hw' (h.smoothed hq)
    rw [BandExcess,scale hB' 2 t] at win
    exact ⟨fun he => by omega,fun _ => ⟨L,C,reg,win⟩⟩
  filter_upwards [OrbitThird.uniform hq hB hJ''] with t ht
  intro H v d w sub hw hw' h
  obtain ⟨L,C,_,reg,win⟩ := ht H d w sub hw hw' (h.smoothed hq)
  rw [BandExcess,scale hB' J t] at win
  exact ⟨fun he => by omega,fun _ => ⟨L,C,reg,win⟩⟩

end FieldTarget.OrbitJoint

#print axioms FieldTarget.OrbitJoint.GaussianRead
#print axioms FieldTarget.OrbitJoint.GaussianRead.smoothed
#print axioms FieldTarget.OrbitJoint.Response
#print axioms FieldTarget.OrbitJoint.uniform
