import IntegerCylinder

/-! One index, three tests, one field. Integer vectors have n+1 entries
in the finite interval [-n,n]. The geometric test fixes a box and
strength before varying the truncation. -/
noncomputable section
namespace FieldTarget.CylinderThesis

open Filter Topology NumberField ArtinPrimitiveRootsConjecture Finset MeasureTheory
open NewtonReview.SquareTest NewtonReview.SquareTest.PrimeExpansion
open PaintBlock.Motion.Turn

abbrev Row (n : ℕ) := Fin (n+1) → ↥(Finset.Icc (-(n:ℤ)) (n:ℤ))

def coefficients {n : ℕ} (z : Row n) (i : ℕ) : ℤ :=
  if hi : i < n+1 then (z ⟨i,hi⟩).val else 0

theorem coefficient_bound {n : ℕ} (z : Row n) (i : ℕ) :
    |liftInt (coefficients z) i| ≤ (n:ℝ) := by
  by_cases hi : i < n+1
  · have hh := Finset.mem_Icc.mp (z ⟨i,hi⟩).property
    simp only [liftInt,coefficients,dite_eq_left hi,abs_le]
    exact_mod_cast hh
  · simp [liftInt,coefficients,hi]

theorem energy_bound {n : ℕ} (z : Row n) :
    energy (n+1) (liftInt (coefficients z)) ≤ ((n:ℝ)+1) * (n:ℝ)^2 := by
  apply le_trans (b:= ∑ _i ∈ range (n+1), (n:ℝ)^2)
  · apply sum_le_sum
    intro i _
    have hh : |liftInt (coefficients z) i / 2^i| ≤ (n:ℝ) := by
      rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^i)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
        (coefficient_bound z i)
    exact sq_le_sq.mpr (hh.trans (le_abs_self _))
  · simp

theorem eventually_admitted :
    ∀ᶠ n : ℕ in atTop, ∀ z : Row n, Admitted (coefficients z) n := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num))
  rw [zero_add] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn z
  unfold Admitted
  refine (mul_le_mul_of_nonneg_left (energy_bound z) (by positivity :
    (0:ℝ) ≤ (99/100)^n)).trans ?_
  linarith only [hn]

theorem eventually_contains {N : ℕ} {z : ℕ → ℤ} (hz : ∀ i ≥ N, z i = 0) :
    ∀ᶠ n : ℕ in atTop, ∃ q : Row n, coefficients q = z := by
  let H := ∑ i ∈ range N, (z i).natAbs
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop H] with n hn hH
  have hb (i : Fin (n+1)) : z i.val ∈ Finset.Icc (-(n:ℤ)) (n:ℤ) := by
    rw [Finset.mem_Icc]
    by_cases hi : i.val < N
    · have hh : (z i.val).natAbs ≤ H :=
        single_le_sum (f:=fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      omega
    · rw [hz _ (le_of_not_gt hi)]
      omega
  refine ⟨fun i => ⟨z i.val,hb i⟩,?_⟩
  ext i
  by_cases hi : i < n+1
  · simp [coefficients,hi]
  · simp [coefficients,hi,hz i (by omega)]

variable (K : Type) [Field K] [NumberField K]

def Pass (n : ℕ) : Prop := ∀ q : Row n, -1 ≤ Gap K (coefficients q) n

theorem eventually_pass (h : DedekindZetaRH K) : ∀ᶠ n : ℕ in atTop, Pass K n := by
  filter_upwards [eventual_integer_test K h,eventually_admitted] with n ht ha q
  exact ht _ (ha q)

theorem field_iff_pass : DedekindZetaRH K ↔ ∃ᶠ n : ℕ in atTop, Pass K n := by
  refine ⟨fun h => (eventually_pass K h).frequently,fun h => ?_⟩
  by_contra hn
  obtain ⟨_,z,hz,hg⟩ := fixed_failure K hn (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨n,ht,⟨q,hq⟩,_,hd⟩ := (h.and_eventually ((eventually_contains hz).and hg)).exists
  have hp := ht q
  rw [hq] at hp
  exact hd.not_ge hp

theorem pass_iff_region : (∃ᶠ n : ℕ in atTop, Pass K n) ↔ Region K :=
  (field_iff_pass K).symm.trans (field_iff_region K)

theorem pass_iff_gram (B : ℕ → ℕ) :
    (∃ᶠ n : ℕ in atTop, Pass K n) ↔ ∃ᶠ n : ℕ in atTop, GramAt K B n :=
  (field_iff_pass K).symm.trans (field_iff_rows K B)

theorem pass_iff_leading : (∃ᶠ n : ℕ in atTop, Pass K n) ↔ ∀ n, 0 < delta K n :=
  (field_iff_pass K).symm.trans (field_iff_leading K)

/-- On a fixed box the same late indices work for all strengths above
one threshold. Each Gram list retains its own stride and prime cutoff. -/
theorem common_success (h : DedekindZetaRH K) (B : ℕ → ℕ) (b : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j : ℕ in atTop,
      Pass K j ∧ GramAt K B j ∧ ∀ C > A, recovering K b C j = ∅ := by
  obtain ⟨A,ha,he⟩ := empty_of_field K h b
  refine ⟨A,ha,?_⟩
  filter_upwards [eventually_pass K h,he] with j hp hj
  exact ⟨hp,rows_of_field K h B j,hj⟩

/-- The integer witness is chosen before any sufficiently large box,
before the strength, and before the truncation. -/
theorem common_failure (h : ¬ DedekindZetaRH K) (B : ℕ → ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ N : ℕ, ∃ z : ℕ → ℤ, (∀ i ≥ N, z i = 0) ∧
      ∃ b₀ : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ b ≥ b₀, ∀ C > A, ∀ᶠ j : ℕ in atTop,
        (∃ q : Row j, coefficients q = z) ∧ Gap K z j < -M ∧ ¬Pass K j ∧
          ¬GramAt K B j ∧ ENNReal.ofReal (Real.pi/(16*C^2)) < volume (recovering K b C j) := by
  obtain ⟨N,z,hz,hg⟩ := fixed_failure K h (zero_le_one.trans hM)
  obtain ⟨b₀,A,ha,hb⟩ := forced_of_failure K h
  refine ⟨N,z,hz,b₀,A,ha,?_⟩
  intro b h₀ C hc
  have hp := not_frequently.mp (mt (field_iff_pass K).mpr h)
  have hr := not_frequently.mp (mt (field_iff_rows K B).mpr h)
  filter_upwards [eventually_contains hz,hg,hp,hr,hb b h₀ C hc] with j hj hd ht hx hv
  exact ⟨hj,hd.2,ht,hx,hv⟩

theorem statement_iff_pass : _root_.ExtendedRiemannHypothesis.Statement ↔
    ∀ (L : Type) [Field L] [NumberField L], ∃ᶠ n : ℕ in atTop, Pass L n :=
  ⟨fun h L _ _ => (field_iff_pass L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_pass L).mpr (h L))⟩

end FieldTarget.CylinderThesis
end

#print axioms FieldTarget.CylinderThesis.common_success
#print axioms FieldTarget.CylinderThesis.common_failure
#print axioms FieldTarget.CylinderThesis.statement_iff_pass
#print axioms FieldTarget.CylinderThesis.pass_iff_region
#print axioms FieldTarget.CylinderThesis.pass_iff_gram
#print axioms FieldTarget.CylinderThesis.pass_iff_leading
