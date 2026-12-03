import SexticQuaternionTriples
import SexticPrefixVolume

namespace PrimeHorn.Triples
noncomputable section
open Finset FieldTarget
open SuperZetaResearch.LiuComparison
open private standardTrace_values from PrimeHornFrobeniusCountBound
open scoped Classical

/-- The scalar sum counts all three-cycles once and all greens twice with
negative sign. The other integers give zero. -/
theorem group_count (P : PlaceChoices) (s : Finset ℕ) :
    (∑ p ∈ s, signedPrimeCoefficient P p) =
      ((s.filter (fun p => signedPrimeCoefficient P p = 1)).card:ℝ) -
      2*((s.filter (fun p => signedPrimeCoefficient P p = -2)).card:ℝ) := by
  have weight (p : ℕ) :
      signedPrimeCoefficient P p =
        (if signedPrimeCoefficient P p=1 then (1:ℝ) else 0) -
        2*(if signedPrimeCoefficient P p= -2 then (1:ℝ) else 0) := by
    by_cases h : p.Prime ∧ p ≠ 23
    · rcases standardTrace_values (readStep (paintedPath (sexticStep P) p)
        (paintedPath (sexticStep P) (p+1))) with e | e | e <;>
        norm_num [signedPrimeCoefficient,h,decodedPrimeTrace,e]
    · norm_num [signedPrimeCoefficient,h]
  calc _ = ∑ p ∈ s, ((if signedPrimeCoefficient P p=1 then (1:ℝ) else 0) -
            2*(if signedPrimeCoefficient P p= -2 then (1:ℝ) else 0)) :=
            sum_congr rfl (fun p _ => weight p)
       _ = _ := by simp only [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- For a group of n active primes, the count is n minus three times
the number of greens. Swaps can be present in the preceding group_count. -/
theorem active_group_weight (P : PlaceChoices) (s : Finset ℕ)
    (active : ∀ p ∈ s, signedPrimeCoefficient P p ≠ 0) :
    (∑ p ∈ s, signedPrimeCoefficient P p) =
      (s.card:ℝ)-3*((s.filter (fun p => signedPrimeCoefficient P p= -2)).card:ℝ) := by
  have term (p : ℕ) (hp : p ∈ s) : signedPrimeCoefficient P p =
      1-3*(if signedPrimeCoefficient P p= -2 then (1:ℝ) else 0) := by
    have ha := active p hp
    by_cases h : p.Prime ∧ p ≠ 23
    · have classes : signedPrimeCoefficient P p = 1 ∨ signedPrimeCoefficient P p = -2 ∨
          signedPrimeCoefficient P p = 0 := by
        rcases standardTrace_values (readStep (paintedPath (sexticStep P) p)
          (paintedPath (sexticStep P) (p+1))) with e | e | e <;>
          norm_num [signedPrimeCoefficient,h,decodedPrimeTrace,e]
      rcases classes with e | e | e
      · norm_num [e]
      · norm_num [e]
      · exact (ha e).elim
    · simp [signedPrimeCoefficient,h] at ha
  calc _ = ∑ p ∈ s, (1-3*(if signedPrimeCoefficient P p= -2 then (1:ℝ) else 0)) :=
           sum_congr rfl term
       _ = _ := by simp only [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Count the selected primes strictly before k. -/
def groupPrefix (P : PlaceChoices) (s : Finset ℕ) (k : ℕ) :=
  ∑ p ∈ s.filter (fun p => p < k), signedPrimeCoefficient P p

theorem groupPrefix_step (P : PlaceChoices) (s : Finset ℕ) (k : ℕ) :
    groupPrefix P s (k+1)-groupPrefix P s k =
      if k ∈ s then signedPrimeCoefficient P k else 0 := by
  classical
  simp only [groupPrefix,sum_filter,← sum_sub_distrib]
  have one (p : ℕ) :
      (if p < k+1 then signedPrimeCoefficient P p else 0) -
      (if p < k then signedPrimeCoefficient P p else 0) =
      if k = p then signedPrimeCoefficient P k else 0 := by
    by_cases h : k=p
    · subst p; simp
    · simp [show (p < k+1) ↔ p < k by omega, h]
  simp_rw [one]
  simp

theorem remaining_actual_weight (P : PlaceChoices) (s : Finset ℕ) (p : ℕ) :
    discriminant23PrimeLogWeight p - logStep (groupPrefix P s) p =
      if p ∈ s then 0 else discriminant23PrimeLogWeight p := by
  rw [logStep,groupPrefix_step]
  by_cases h : p ∈ s <;> simp [h,signedPrimeCoefficient_mul_log]

/-- The partial sum after r positions of a word, in the order supplied. -/
def prefixCount (weight : ℕ → ℝ) (r : ℕ) := ∑ j ∈ range r, weight j

/-- Abel summation for any finite group, at its actual consecutive prime gaps. -/
theorem ordered_gap_identity (w z : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), w j*z j) =
      prefixCount w (n+1)*z n - ∑ j ∈ range n, prefixCount w (j+1)*(z (j+1)-z j) := by
  induction n with
  | zero => simp [prefixCount]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (f := fun j => prefixCount w (j+1)*(z (j+1)-z j))]
    rw [show prefixCount w (n+1+1) = prefixCount w (n+1)+w (n+1) by exact sum_range_succ ..]
    ring

theorem balanced_log_gaps (P : PlaceChoices) (p : ℕ → ℕ) (n : ℕ) (hp : ∀ j ≤ n, 0 < p j)
    (bal : prefixCount (fun j => signedPrimeCoefficient P (p j)) (n+1)=0) :
    (∑ j ∈ range (n+1), discriminant23PrimeLogWeight (p j)) =
      -(∑ j ∈ range n, prefixCount (fun k => signedPrimeCoefficient P (p k)) (j+1) *
          Real.log ((p (j+1):ℝ)/(p j:ℝ))) := by
  simp_rw [← signedPrimeCoefficient_mul_log P]
  rw [ordered_gap_identity _ (fun j => Real.log (p j:ℝ)) n,bal,zero_mul,zero_sub]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [Real.log_div (Nat.cast_ne_zero.mpr (hp (j+1) (by omega)).ne')
    (Nat.cast_ne_zero.mpr (hp j h.le).ne')]

/-- When the count returns to zero, the largest intermediate excursion
multiplies the log ratio of the last and first primes. -/
theorem balanced_log_bound (P : PlaceChoices) (p : ℕ → ℕ) (n : ℕ)
    (hp : ∀ j ≤ n, 0 < p j) (order : ∀ j < n, p j ≤ p (j+1))
    (bal : prefixCount (fun j => signedPrimeCoefficient P (p j)) (n+1)=0)
    (H : ℝ) (height : ∀ j < n, |prefixCount (fun k => signedPrimeCoefficient P (p k)) (j+1)| ≤ H) :
    |∑ j ∈ range (n+1), discriminant23PrimeLogWeight (p j)| ≤
      H*Real.log ((p n:ℝ)/(p 0:ℝ)) := by
  let z (j : ℕ) := Real.log (p j:ℝ)
  let w (j : ℕ) := signedPrimeCoefficient P (p j)
  have tel (k : ℕ) : ∑ j ∈ range k, (z (j+1)-z j) = z k-z 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  simp_rw [← signedPrimeCoefficient_mul_log P]
  change |∑ j ∈ range (n+1), w j*z j| ≤ _
  rw [ordered_gap_identity, show prefixCount w (n+1)=0 from bal,zero_mul,zero_sub,abs_neg,
    Real.log_div (Nat.cast_ne_zero.mpr (hp n le_rfl).ne') (Nat.cast_ne_zero.mpr (hp 0 (by omega)).ne')]
  change _ ≤ H*(z n-z 0)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← tel n, mul_sum]
  apply sum_le_sum
  intro j hj
  have jl := mem_range.mp hj
  have pos : 0 ≤ z (j+1)-z j := sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (hp j jl.le))
    (Nat.cast_le.mpr (order j jl)))
  rw [abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (height j jl) pos

/-- The spread between the highest and lowest count is independent of the
choice of count origin. It controls precisely the perturbation of the whole
smaller volume when the selected primes are removed. -/
theorem group_volume_oscillation (P : PlaceChoices) (s : Finset ℕ) (lo hi : ℝ)
    (band : ∀ n, lo ≤ groupPrefix P s n ∧ groupPrefix P s n ≤ hi)
    (δ U : ℝ) (hd : 0 ≤ δ) (hU : 0 ≤ U) :
    |remainingVolume (groupPrefix P s) δ U-sexticSmallerDiskVolume δ U| ≤
      4*(hi-lo)*(U+2)*Real.exp (-(1/2:ℝ)*U) := by
  let F := groupPrefix P s
  let center := (hi+lo)/2
  have absBound (n : ℕ) : |F n-center| ≤ (hi-lo)/2 := by
    dsimp [F,center]; exact abs_le.mpr ⟨by linarith [(band n).1],by linarith [(band n).2]⟩
  have pos : 0 ≤ (hi-lo)/2 := (abs_nonneg _).trans (absBound 0)
  have h := remaining_window_bound (fun n => F n-center) pos absBound δ U hd hU
  have same : logStep (fun n => F n-center) = logStep F := by
    funext n; dsimp [logStep]; ring
  unfold remainingVolume at h ⊢
  rw [same] at h
  exact h.trans_eq (by ring)

end
end PrimeHorn.Triples
#print axioms PrimeHorn.Triples.group_count
#print axioms PrimeHorn.Triples.active_group_weight
#print axioms PrimeHorn.Triples.remaining_actual_weight
#print axioms PrimeHorn.Triples.balanced_log_gaps
#print axioms PrimeHorn.Triples.balanced_log_bound
#print axioms PrimeHorn.Triples.group_volume_oscillation
