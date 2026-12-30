import GreenGridQuadrature

/-! The recursive integral of the pair deficit also bounds the count.
All thresholds and sparse choices see the same positive tolerance. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

open GreenQuatGuard (price)
open scoped Topology

def inexpensive (s : Scale q P) (g : Gal(K/ℚ)) (R : Choices) (a L τ : ℝ) (n : ℕ) :=
  hits s.b P.c (P.c/2) a (fun y =>
    price (fun v => L - response s g R v) n y (y+P.c/2) ≤ τ)

theorem live_sub (s : Scale q P) (g : Gal(K/ℚ)) (R : Choices) (a L : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    live s g R a L n ⊆ inexpensive s g R a L τ n := by
  intro j hj
  obtain ⟨hi,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hi,(zero_of_sweep (response s g R) n
    (le_add_of_nonneg_right (half_pos P.c_pos).le) he).trans_le hτ⟩

variable {s : Scale q P} {g : Gal(K/ℚ)} {a z T : ℝ}

theorem area_count (hz : 0 < z) (hz' : z ≤ P.c/4) (ha : 0 ≤ a) (ha' : a < P.c/2)
    (hT : 0 < T)
    (stop : ∀ s' : Scale q (resize P z hz), s'.b = s.b → s'.m = s.m →
      ¬ ∀ t ∈ s'.H.carrier, base K q + T ≤ reading s' g t) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ R : Choices, (∀ u, sparse s (exp u) (R u)) → ∀ L : ℝ, T^2 ≤ L →
      ((inexpensive s g R a L τ n).card:ℝ) < z * log s.m := by
  have all := (eventually_all_finset (tiles s a)).mpr
    (fun j _ => area_certify (l := start s a j) s g hT (lt_add_of_pos_right _ (half_pos P.c_pos)))
  filter_upwards [all] with τ hτ
  filter_upwards [(eventually_all_finset (tiles s a)).mpr hτ] with n hn R hr L hL
  by_contra! h
  have sub : inexpensive s g R a L τ n ⊆ tiles s a := filter_subset _ _
  have high : ∀ j ∈ inexpensive s g R a L τ n, ∀ u ∈ Set.Icc (start s a j) (start s a j+P.c/2),
      base K q + T ≤ reading s g (exp u) :=
    fun j hj => hn j (sub hj) R hr L hL (mem_filter.mp hj).2
  obtain ⟨s',hb,hm,he⟩ := rebuild hz hz' ha ha' sub h high
  exact stop s' hb hm he

#print axioms live_sub
#print axioms area_count
end GreenGrid.Direct
