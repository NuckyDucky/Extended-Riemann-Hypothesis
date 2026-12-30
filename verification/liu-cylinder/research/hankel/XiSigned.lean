import XiEndpoint

/-! A finite signed test for the critical grid, with the same n for
all selected subsets. The positive part is taken after integration. -/
noncomputable section
namespace XiTent
open XiTail Real Finset FieldTarget.CylinderThesis.TurnPulse

def reading (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  √((n:ℝ)*k) / k * ∫ y in (n:ℝ)*k..2*((n:ℝ)*k), XiDyadic.Δ a y / y^2

theorem positive_grid (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    gridSum (XiVariation.P a) (1/2) n =
      ∑ k ∈ Ico n (n^2), max (reading a n k) 0 := by
  refine sum_congr rfl fun k hk => ?_
  have hk' := (mem_Ico.mp hk).1
  have hn' : 0 < n := by omega
  have hk'' : 0 < k := by omega
  have h : 0 < (n:ℝ)*k := by positivity
  have he : exp (-(1/2)*log ((n:ℝ)*k)) = (√((n:ℝ)*k))⁻¹ := by
    rw [mul_comm,← rpow_def_of_pos h, rpow_neg h.le, sqrt_eq_rpow]
  rw [XiDyadic.identity a h,he,reading]
  generalize (∫ y in (n:ℝ)*k..2*((n:ℝ)*k), XiDyadic.Δ a y / y^2) = v
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos h.le hv),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv),zero_mul,zero_div]
  rw [max_eq_left (mul_nonneg h.le hv),max_eq_left (mul_nonneg (by positivity) hv)]
  have hs := Real.sqrt_pos.mpr h
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  field_simp
  ring_nf
  nlinarith [congrArg (fun t : ℝ => v*t) (Real.sq_sqrt h.le)]

theorem subsets (s : Finset ℕ) (f : ℕ → ℝ) (C : ℝ) :
    (∑ k ∈ s, max (f k) 0) ≤ C ↔ ∀ A : Finset ℕ, A ⊆ s → ∑ k ∈ A, f k ≤ C := by
  constructor
  · intro h A ha
    exact (sum_le_sum (s:=A) (fun k _ => le_max_left (f k) 0)).trans
      ((sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => le_max_right _ _)).trans h)
  intro h
  have e : ∑ k ∈ s, max (f k) 0 = ∑ k ∈ s.filter (fun k => 0 ≤ f k), f k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split
    · exact max_eq_left (by assumption)
    · exact max_eq_right (by linarith)
  exact e.le.trans (h _ (filter_subset _ _))

def SignedTest (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ max N 2, ∀ A : Finset ℕ, A ⊆ Ico n (n^2) →
    ∑ k ∈ A, reading a n k ≤ (n:ℝ)^ε

theorem signed_iff (a : ℕ → ℝ) : SignedTest a ↔ Critical (XiVariation.P a) := by
  unfold SignedTest Critical
  refine forall_congr' fun ε => forall_congr' fun he => forall_congr' fun N =>
    exists_congr fun n => and_congr_right fun hn => ?_
  rw [positive_grid a (by omega : 2 ≤ n),subsets]

variable (K : Type) [Field K] [NumberField K]
theorem signed_ERH (h : ∀ (L : Type) [Field L] [NumberField L],
    SignedTest (XiReduced.a L 0)) : _root_.ExtendedRiemannHypothesis.Statement :=
  grid_ERH fun L _ _ => ⟨0,(signed_iff _).mp (h L)⟩


/-- A fixed excluded set of small rational primes disappears from each
whole grid as soon as the smallest sample is at least twice the cutoff. -/
theorem cutoff (B n : ℕ) (hn : 2*B ≤ n^2) (t : ℝ) :
    gridSum (deficit K B) t n = gridSum (deficit K 0) t n := by
  refine sum_congr rfl fun k hk => ?_
  suffices eq : deficit K B ((n:ℝ)*k) = deficit K 0 ((n:ℝ)*k) by rw [eq]
  unfold deficit XiVariation.P
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (mem_Icc.mp hm).1
  by_cases hb : B < m
  · simp [XiReduced.a,hb,hm0]
  have h : 2*m ≤ n*k := calc
    2*m ≤ 2*B := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n^2 := hn
    _ ≤ n*k := by rw [sq]; exact Nat.mul_le_mul_left _ (mem_Ico.mp hk).1
  have hh : 2 ≤ (n:ℝ)*k/m := (le_div_iff₀ (by exact_mod_cast hm0 : 0 < (m:ℝ))).mpr
    (by exact_mod_cast h)
  have hz : tent (1/2) ((n:ℝ)*k/m) = 0 := by
    unfold tent
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [hz,mul_zero,mul_zero]

def dyad (f : ℝ → ℝ) (x : ℝ) := f (x/2) - 3/2*f x + 1/2*f (2*x)

/-- A jump by eight is a positive sum of translates of one difference. -/
theorem jump_eight (f : ℝ → ℝ) (x : ℝ) :
    f (x/8)-9/8*f x+1/8*f (8*x) =
      dyad f (x/4) + 3/2*dyad f (x/2) + 7/4*dyad f x +
      3/4*dyad f (2*x) + 1/4*dyad f (4*x) := by
  unfold dyad
  ring_nf

theorem repeated_difference :
    dyad (dyad (tent (1/2))) 1 = 13/8 ∧ dyad (dyad (tent (1/2))) 2 = -3/2 := by
  norm_num [dyad,tent,max_def,min_def]

#print axioms cutoff
#print axioms jump_eight
#print axioms repeated_difference
#print axioms positive_grid
#print axioms subsets
#print axioms signed_iff
#print axioms signed_ERH
end XiTent
end
