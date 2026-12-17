import SquareDiagonalCarry

/-! The second carry endpoint for the field coefficients. Factor a polynomial
vanishing at 1/2 and take the discriminant at shift zero. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest.EndpointReview
open ArtinPrimitiveRootsConjecture Finset Polynomial
open scoped ComplexConjugate

/-- A real-coefficient polynomial that kills the pole factors by X - 1/2. -/
theorem divide_read (N : ℕ) (p : ℕ → ℝ) (hp : read N p (1/2) = 0) :
    ∃ (M : ℕ) (r : ℕ → ℝ), ∀ z : ℂ,
      read N p z = (z - 1/2) * read M r z := by
  let P : ℂ[X] := ∑ i ∈ range N, C (p i : ℂ) * X ^ i
  have he (z : ℂ) : P.eval z = read N p z := by simp [P,eval_finsetSum,read]
  have hr : P.IsRoot (1/2) := by rw [Polynomial.IsRoot,he,hp]
  obtain ⟨R,hR⟩ := (dvd_iff_isRoot).mpr hr
  have h (z : ℂ) : read N p z = (z - 1/2) * R.eval z := by
    rw [← he,hR,eval_mul,eval_sub,eval_X,eval_C]
  refine ⟨R.natDegree+1,fun i => 2*((1/2:ℂ)*R.coeff i).re,fun z => ?_⟩
  have h' := congrArg (conj : ℂ → ℂ) (h (conj z))
  simp only [read_conj, starRingEnd_self_apply,map_mul,map_sub,map_div₀,map_one,map_ofNat] at h'
  rw [real_coeff R (1/2),map_mul,map_div₀,map_one,map_ofNat]
  linear_combination (h z)/2 + h'/2

variable (K : Type) [Field K] [NumberField K]

def Second : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ),
    4 * Q (9/4) (arithmetic K) N p 1 - 4 * Q (9/4) (arithmetic K) N p 2 ≤
      Q (9/4) (arithmetic K) N p 0

def Erased : Prop :=
  ∀ (N : ℕ) (p : ℕ → ℝ), read N p (1/2) = 0 →
    0 ≤ Q (9/4) (atTwo K) N p 0

theorem erased_of_second (h : Second K) : Erased K := by
  intro N p hp
  obtain ⟨M,r,hr⟩ := divide_read N p hp
  obtain ⟨u,hu,he⟩ := linear_reading K M r (-1/2)
  have e (z : ℂ) : read N p z = read (1+M) u z := by
    rw [hr,hu]
    push_cast
    ring
  have hq : Q (9/4) (atTwo K) N p 0 = Q (9/4) (atTwo K) (1+M) u 0 := by
    apply (Q_series K N p 0).unique
    refine (Q_series K (1+M) u 0).congr_fun fun i => ?_
    simp only [e]
  rw [hq,he]
  have hb := h M r
  rw [adjustment,adjustment,adjustment] at hb
  linarith only [hb]

theorem erased_six (h : Erased K) (N : ℕ) (p : ℕ → ℝ) (hp : read N p (1/2) = 0) :
    0 ≤ minor (9/4) (arithmetic K) N p 0 := by
  rw [minor_agree K N p hp]
  have hh (x : ℝ) : 0 ≤ Q (9/4) (atTwo K) N p 0 * (x*x) +
      (2 * Q (9/4) (atTwo K) N p 1) * x + Q (9/4) (atTwo K) N p 2 := by
    obtain ⟨u,hu,he⟩ := linear_reading K N p x
    rw [← he]
    exact h _ _ (by rw [hu,hp,mul_zero])
  have hd := discrim_le_zero hh
  simp only [discrim] at hd
  rw [minor]
  linarith only [hd]

theorem field_iff_second : DedekindZetaRH K ↔ Second K := by
  constructor
  · exact fun h => Carry.other_cap K (cap_of_field K h)
  · intro h
    exact (field_iff_pole K).mpr fun N p hp => ⟨0, erased_six K (erased_of_second K h) N p hp⟩

theorem statement_iff_second :
    ExtendedRiemannHypothesis.Statement ↔ ∀ (L : Type) [Field L] [NumberField L], Second L :=
  ⟨fun h L _ _ => (field_iff_second L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_second L).mpr (h L))⟩

open PrimeHorn.InnerPaint.Opening Carry

theorem fresh_value (N : ℕ) (p : ℕ → ℝ) :
    form (coeffForm (9/4) (arithmetic K) N 0) (freshStep p) =
      Q (9/4) (arithmetic K) N p 0 - 4 * Q (9/4) (arithmetic K) N p 1 +
        4 * Q (9/4) (arithmetic K) N p 2 := by
  rw [freshStep, compress, pencil_eq]
  simp [Carry.base,Carry.mark]
  ring

theorem second_iff_fresh : Second K ↔
    ∀ N p, 0 ≤ form (coeffForm (9/4) (arithmetic K) N 0) (freshStep p) := by
  unfold Second
  refine forall_congr' fun N => forall_congr' fun p => ?_
  rw [fresh_value]
  constructor <;> intro h <;> linarith only [h]

theorem field_iff_fresh : DedekindZetaRH K ↔
    ∀ N p, 0 ≤ form (coeffForm (9/4) (arithmetic K) N 0) (freshStep p) :=
  (field_iff_second K).trans (second_iff_fresh K)

theorem second_endpoint_only : DedekindZetaRH K ↔
    ∀ (N : ℕ) (p : ℕ → ℝ),
      let H := coeffForm (9/4) (arithmetic K) N 0
      form H (ordinary p + freshStep p) ≤ Q (9/4) (arithmetic K) N p 0 + form H (freshStep p) := by
  rw [field_iff_second]
  unfold Second
  refine forall_congr' fun N => forall_congr' fun p => ?_
  dsimp only
  rw [← (cap_inputs (9/4) (arithmetic K) N p).2, sub_le_iff_le_add]

theorem all_iff_fresh :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (p : ℕ → ℝ),
        0 ≤ form (coeffForm (9/4) (arithmetic L) N 0) (freshStep p) :=
  ⟨fun h L _ _ => (field_iff_fresh L).mp ((PaintBlock.entire_iff_field L).mp (h L)),
   fun h L _ _ => (PaintBlock.entire_iff_field L).mpr ((field_iff_fresh L).mpr (h L))⟩

#print axioms all_iff_fresh
#print axioms second_endpoint_only
#print axioms statement_iff_second
#print axioms erased_six
end FieldTarget.NewtonReview.SquareTest.EndpointReview
end
