import GreenGridClose

/-! Work at the precise threshold of Scale.Excess. The tests use the
inverse direction just as in the two original guards. -/
noncomputable section
namespace GreenGrid.Direct
open Real Filter NumberField Finset FieldTarget FieldTarget.PrimePairs AxisSparse
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}

def apartPairs (A : Finset Nat.Primes) (R : ℕ) (w : Nat.Primes → ℝ) :=
  ∑ p ∈ A, w p * ∑ r ∈ A \ nearSet A R p, w r

theorem partition (A : Finset Nat.Primes) (R : ℕ) (w : Nat.Primes → ℝ) :
    apartPairs A R w + closePairs A R w = (∑ p ∈ A, w p)^2 := by
  rw [apartPairs,closePairs,← sum_add_distrib,sq,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_add,sum_sdiff (show nearSet A R p ⊆ A from filter_subset _ _)]

def base (K : Type) [Field K] [NumberField K] (q : ℕ) : ℝ :=
  log q / Module.finrank ℚ K
def edge (s : Scale q P) : ℝ := (s.b:ℝ)/s.m
def reading (s : Scale q P) (g : Gal(K/ℚ)) (t : ℝ) :=
  ∑ p ∈ active s t, primeWeight g⁻¹ p

def centered (s : Scale q P) (g : Gal(K/ℚ)) (t : ℝ) :=
  apartPairs (active s t) (s.b^92) (primeWeight g⁻¹) -
    2*base K q * reading s g t + (base K q)^2

variable {s : Scale q P} {t : ℝ} {g : Gal(K/ℚ)}

theorem edge_pos (s : Scale q P) : 0 < edge s :=
  div_pos (Nat.cast_pos.mpr s.b_pos) (Nat.cast_pos.mpr s.m_pos)

theorem mandatory (hs : late s) (hex : s.Excess g) (ht : t ∈ s.H.carrier) :
    47/48 * (edge s)^2 ≤ centered s g t := by
  have ht' : base K q + edge s ≤ reading s g t := hex t ht
  have hsq := pow_le_pow_left₀ (edge_pos s).le
    (show edge s ≤ reading s g t - base K q by linarith only [ht']) 2
  have h := partition (active s t) (s.b^92) (primeWeight g⁻¹)
  have hh : closePairs (active s t) (s.b^92) (primeWeight g⁻¹) ≤ (edge s)^2/48 :=
    close_bound _ hs ht
  unfold centered
  unfold reading at hsq ⊢
  linarith only [h,hsq,hh]

theorem after_deletion (hs : late s) (hex : s.Excess g) (ht : t ∈ s.H.carrier)
    {A : Finset Nat.Primes} (ha : A ⊆ active s t) (hcount : A.card ≤ 3*s.m*s.b^97) :
    base K q + 3/4 * edge s ≤ ∑ p ∈ active s t \ A, primeWeight g⁻¹ p := by
  have h : base K q + edge s ≤ ∑ p ∈ active s t, primeWeight g⁻¹ p := hex t ht
  have hr : (∑ p ∈ A, primeWeight g⁻¹ p) ≤ edge s/4 := removal _ hs ht ha hcount
  linarith only [h,hr,sum_sdiff ha (f := primeWeight g⁻¹)]

theorem wide (hs : late s) (hex : s.Excess g) (ht : t ∈ s.H.carrier) :
    reading s g t * (base K q + 3/4 * edge s) ≤
      apartPairs (active s t) (s.m*s.b^97) (primeWeight g⁻¹) := by
  rw [reading, sum_mul, apartPairs]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (after_deletion hs hex ht (filter_subset _ _) ?_) (primeWeight_nonneg _ _)
  have hb := s.b_pos
  have hm := s.m_pos
  simpa only [← mul_assoc] using count_near (active s t)
    (show 0 < s.m*s.b^97 by positivity) p

def Pass (s : Scale q P) (g : Gal(K/ℚ)) : Prop :=
  ∃ t ∈ s.H.carrier, reading s g t ≤ base K q ∨
    centered s g t < 47/48 * (edge s)^2 ∨
    apartPairs (active s t) (s.m*s.b^97) (primeWeight g⁻¹) <
      reading s g t * (base K q + 3/4 * edge s)

theorem no_excess (hs : late s) (h : Pass s g) : ¬ s.Excess g := by
  intro hex
  obtain ⟨t,ht,h⟩ := h
  rcases h with h|h|h
  · have h' : base K q + edge s ≤ reading s g t := hex t ht
    linarith only [h,h',edge_pos s]
  · exact h.not_ge (mandatory hs hex ht)
  · exact h.not_ge (wide hs hex ht)

def Test (K : Type) [Field K] [NumberField K] (J : ℕ) (use : Gal(K/ℚ) → Prop) : Prop :=
  ∀ P : ScaleParams, P.J = J → ∃ q : ℕ, 1 < q ∧
    Along q P (fun s => ∀ g : Gal(K/ℚ), use g → Pass s g)

theorem guard {J : ℕ} {use : Gal(K/ℚ) → Prop} (h : Test K J use) : Guard K J use := by
  intro P hP
  obtain ⟨q,hq,h⟩ := h P hP
  refine ⟨q,hq,(h.and_eventually (cofinal hq P)).mono ?_⟩
  exact fun k hk s hb g hg => no_excess (hk.2 s hb) (hk.1 s hb g hg)

theorem both {J : ℕ} (hr : Test ℚ J (fun g => g = 1)) (hf : Test K J (fun g => g ≠ 1)) :
    Pair K J := ⟨guard hr,guard hf⟩

#print axioms partition
#print axioms edge_pos
#print axioms mandatory
#print axioms after_deletion
#print axioms wide
#print axioms no_excess
#print axioms guard
#print axioms both
end GreenGrid.Direct
