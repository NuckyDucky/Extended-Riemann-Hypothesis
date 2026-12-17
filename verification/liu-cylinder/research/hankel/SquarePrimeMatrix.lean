import SquarePrimeTail

/-! The whole arithmetic comparison can be tested at a prescribed finite
cutoff with a prescribed diagonal allowance. No choices of centres, strides,
field constants, or lists of primes occur in the statement. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.PrimeExpansion
open Filter Topology NumberField Finset Matrix
open ArtinPrimitiveRootsConjecture EndpointReview

variable (K : Type) [Field K] [NumberField K]

def testAt (n : ℕ) : Prop :=
  ∀ p : ℕ → ℝ, part K (2*n) (n+1) p ≤ archValue K (n+1) p + (99/100)^n * energy (n+1) p

theorem eventual_test (h : DedekindZetaRH K) : ∀ᶠ n : ℕ in atTop, testAt K n := by
  have hc := (field_iff_prime K).mp h
  filter_upwards [eventual_tail K] with n hn
  intro p
  linarith only [(abs_le.mp (hn p)).1,hc (n+1) p]

theorem energy_keep {N M : ℕ} (h : N ≤ M) (p : ℕ → ℝ) :
    energy M (keep N p) = energy N p := by
  unfold energy
  rw [← sum_subset (range_mono h) (f:=fun i => (keep N p i / 2^i)^2)
    (fun i _ hi => by simp [keep,show ¬ i < N by simpa using hi])]
  exact sum_congr rfl fun i hi => by rw [show keep N p i = p i from ite_eq_left (mem_range.mp hi)]

theorem test_lower {n : ℕ} (ht : testAt K n)
    (he : ∀ p : ℕ → ℝ, |total K (n+1) p - part K (2*n) (n+1) p| ≤
      (99/100)^n * energy (n+1) p)
    (p : ℕ → ℝ) :
    -2 * ((99/100)^n * energy (n+1) p) ≤ PoleShift.fresh K (n+1) p := by
  rw [prime_balance]
  linarith only [ht p,(abs_le.mp (he p)).2]

theorem field_of_tests (h : ∃ᶠ n : ℕ in atTop, testAt K n) : DedekindZetaRH K := by
  rw [field_iff_fresh]
  intro N p
  rw [fresh_value]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).mul_const (energy N p)).const_mul (-2)
  rw [zero_mul,mul_zero] at ht
  apply le_of_tendsto_of_frequently ht
  apply ((h.and_eventually (eventual_tail K)).and_eventually (eventually_ge_atTop N)).mono
  rintro n ⟨⟨hn,he⟩,hN⟩
  have hh : N ≤ n+1 := hN.trans (Nat.le_succ _)
  have hv := test_lower K hn he (keep N p)
  rw [energy_keep hh,PoleShift.fresh,extend _ hh,extend _ hh,extend _ hh] at hv
  exact hv

theorem field_iff_tests : DedekindZetaRH K ↔ ∃ᶠ n : ℕ in atTop, testAt K n :=
  ⟨fun h => (eventual_test K h).frequently, field_of_tests K⟩

def entry (n m : ℕ) : ℝ :=
  stencil (archCoeff K) m -
    ∑ v ∈ throughRate K (2*n), Newton.mass K 2 v * primeKernel m (Newton.rate K v)

theorem finite_form (n : ℕ) (p : ℕ → ℝ) :
    reading (n+1) p (entry K n) = archValue K (n+1) p - part K (2*n) (n+1) p := by
  simp only [entry,archValue,part,primeValue,reading,mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm (s:=throughRate K (2*n))]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=throughRate K (2*n))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  ring

def comparisonMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (Matrix.of fun i j => (2:ℝ)^(i.val+j.val) * entry K n (i.val+j.val)) +
    (99/100:ℝ)^n • 1

def column (n : ℕ) (p : ℕ → ℝ) (i : Fin (n+1)) := p i.val / 2^i.val

theorem matrix_reading (n : ℕ) (p : ℕ → ℝ) :
    column n p ⬝ᵥ (comparisonMatrix K n *ᵥ column n p) =
      archValue K (n+1) p - part K (2*n) (n+1) p + (99/100)^n * energy (n+1) p := by
  rw [comparisonMatrix,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    ← finite_form]
  congr 1
  · simp only [Matrix.mulVec,dotProduct,column,Matrix.of_apply,reading,
      ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pow_add]
    field_simp
  · simp only [dotProduct,column,energy,← Fin.sum_univ_eq_sum_range,sq,smul_eq_mul]

theorem test_iff_matrix (n : ℕ) : testAt K n ↔ (comparisonMatrix K n).PosSemidef := by
  constructor
  · intro h
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,?_⟩
    · ext i j
      simp [comparisonMatrix,Matrix.one_apply,eq_comm,add_comm]
    intro x
    let p := fun i : ℕ => if hi : i < n+1 then x ⟨i,hi⟩ * 2^i else 0
    have he : column n p = x := by
      funext i
      simp only [column,p,dite_eq_left i.isLt]
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [star_trivial,← he,matrix_reading]
    linarith only [h p]
  · intro h p
    have hp := h.dotProduct_mulVec_nonneg (column n p)
    rw [star_trivial,matrix_reading] at hp
    linarith only [hp]

theorem field_iff_matrix : DedekindZetaRH K ↔
    ∃ᶠ n : ℕ in atTop, (comparisonMatrix K n).PosSemidef := by
  simp_rw [← test_iff_matrix]
  exact field_iff_tests K

theorem statement_iff_matrix : ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L],
      ∃ᶠ n : ℕ in atTop, (comparisonMatrix L n).PosSemidef :=
  ⟨fun h L _ _ => (field_iff_matrix L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_matrix L).mpr (h L))⟩

#print axioms statement_iff_matrix
#print axioms eventual_test

end FieldTarget.NewtonReview.SquareTest.PrimeExpansion
end
