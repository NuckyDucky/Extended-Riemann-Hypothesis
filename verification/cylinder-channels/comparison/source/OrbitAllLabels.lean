import OrbitMultiples
import OrbitJointBand

/-!
# Simultaneous physical tests from a single Gaussian signal

All physical labels of one auxiliary exponent E share a center, one
nonempty dilation band and one auxiliary core. For each positive
physical label the corresponding physical response is also available
on that same dilation band. It is a mixture at one and a single band
from two on. The direction is fixed before the cofinal prefix lengths.
-/
namespace FieldTarget.OrbitJoint
open Filter OrbitRescale
open OrbitCenters (Reading)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q E d : ℕ} {c : ℝ} {w : Nat.Primes → ℝ}

private theorem responses (hq : 1 < q) (E : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ B J : ℕ, 12 ≤ B → 1 ≤ J → exponent B J = E →
      ∀ (H : Band) (v : ℝ) (d : ℕ) (w : Nat.Primes → ℝ),
      H.carrier ⊆ Set.Icc (1/(t:ℝ)) t →
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ Real.log p.val / p.val) →
      GaussianRead q t (t ^ E) d v H w → Response B J q t d H w := by
  let R := Finset.range (E+51)
  have h : ∀ᶠ t : ℕ in atTop, ∀ B ∈ R, ∀ J ∈ R, 12 ≤ B → 1 ≤ J →
      ∀ (H : Band) (v : ℝ) (d : ℕ) (w : Nat.Primes → ℝ),
      H.carrier ⊆ Set.Icc (1/(t:ℝ)) t →
      (∀ p, 0 ≤ w p) → (∀ p, w p ≤ Real.log p.val / p.val) →
      GaussianRead q t (t ^ exponent B J) d v H w → Response B J q t d H w := by
    refine (eventually_all_finset R).mpr fun B _ => (eventually_all_finset R).mpr fun J _ => ?_
    by_cases h : 12 ≤ B ∧ 1 ≤ J
    · filter_upwards [uniform h.1 h.2 hq] with t ht _ _
      exact ht
    · filter_upwards with t hb hj
      exact (h ⟨hb,hj⟩).elim
  filter_upwards [h] with t ht
  intro B J hb hj he
  have b := Nat.le_mul_of_pos_right B (show 0 < J+50 by omega)
  have j := Nat.le_mul_of_pos_left (J+50) (show 0 < B by omega)
  have he' := he
  unfold exponent at he'
  rw [← he]
  exact ht B (Finset.mem_range.mpr (by omega)) J (Finset.mem_range.mpr (by omega)) hb hj

def Joint (q E d : ℕ) (c : ℝ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∃ H L C,
    RegularH t (t^E) c H ∧ H.carrier.Nonempty ∧ RegularL t (t^E) q L C ∧
    BandExcess t (t^E) q H C d w ∧
    ∀ B J : ℕ, 12 ≤ B → exponent B J = E →
      Xval (t^B) ((t^B)^J) = Xval t (t^E) ∧ Reading q B J t d H C w ∧
      (0 < J → RegularH (t^B) ((t^B)^J) (c / E) H ∧ Response B J q t d H w)

theorem joint_of_gaussian (hq : 1 < q) (he : 1 ≤ E) (hc : 0 < c)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p, w p ≤ Real.log p.val / p.val)
    (h : ∀ᶠ t : ℕ in atTop, ∃ H, RegularH t (t^E) c H ∧
      ∃ v, GaussianRead q t (t^E) d v H w) : Joint q E d c w := by
  filter_upwards [h, OrbitAny.rounded q E hq, responses hq E, eventually_ge_atTop 2]
    with t h₀ round resp ht
  obtain ⟨H,hH,v,read⟩ := h₀
  obtain ⟨L,C,hL,hx⟩ := round H d w hH.subset hw hw' (read.smoothed hq)
  refine ⟨H,L,C,hH,OrbitRegular.carrier ht he hc hH,hL,hx,?_⟩
  intro B J hb hE
  have hb' : 2 ≤ B := by omega
  have ht' : 1 ≤ t := by omega
  refine ⟨?_,?_,fun hj => ⟨?_,resp B J hb hj hE H v d w hH.subset hw hw' read⟩⟩
  · rw [← scale hb' J, hE]
  · apply (excess hb' J ht' q H C d w).mp
    rwa [hE]
  · rw [← hE] at hH ⊢
    exact physicalH hb' hj ht' hc hH

variable {G : Type} [Fintype G] {W : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {ρ : ℂ}

theorem all_labels (schedule : ℕ → ℕ)
    (han : ∀ g, PrimeAnalytic (W g) (r g) d)
    (hreal : ∀ x : ℝ, 1/2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hl : 1/2 < ρ.re) (hu : ρ.re < 1) (hpole : ∃ g, r g ρ ≠ 0) :
    ∃ g, ∃ᶠ N : ℕ in atTop, ∃ A : ℕ, N+12 ≤ A ∧
      (∀ J : ℕ, J ≤ N → ∃ B : ℕ, 12 ≤ B ∧ exponent B J = exponent A (schedule A)) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ q : ℕ, 1 < q → Joint q (exponent A (schedule A)) d k (W g) := by
  apply frequently_exists.mp
  apply Eventually.frequently
  apply Eventually.of_forall
  intro N
  obtain ⟨A,ha,cut,cover⟩ := OrbitMultiples.scales hl schedule N
  have he := pos (J := schedule A) (show 2 ≤ A by omega)
  obtain ⟨g,k,hk,hg⟩ := OrbitGauss.variance han hreal he cut hu hpole
  refine ⟨g,A,ha,cover,k,hk,fun q hq => ?_⟩
  exact joint_of_gaussian hq he hk (han g).nonneg (han g).le (hg q hq)

end FieldTarget.OrbitJoint

#print axioms FieldTarget.OrbitJoint.joint_of_gaussian
#print axioms FieldTarget.OrbitJoint.all_labels
