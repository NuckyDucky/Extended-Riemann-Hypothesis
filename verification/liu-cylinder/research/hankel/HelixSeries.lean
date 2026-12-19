import HelixBase
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The Dirichlet series of complete lattice patterns. Each added prime
direction contributes one ordinary Riemann zeta factor. -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset
open scoped LSeries.notation

def counts (d n : ℕ) : ℂ := if n = 0 then 0 else (total d n : ℂ)
def pulse (n : ℕ) : ℂ := if n = 3 then 1 else 0
def seedCounts (n : ℕ) : ℂ := if n = 0 then 1 else (baseCount n : ℂ)

theorem convolution_one (f : ℕ → ℂ) (n : ℕ) :
    (f ⍟ 1) n = ∑ k ∈ n.divisors, f k := by
  rw [LSeries.convolution_def]
  simpa using (Nat.sum_divisorsAntidiagonal (fun a _ => f a) (n:=n))

theorem counts_zero : counts 0 = seedCounts ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [counts,hn]
  rw [counts,ite_eq_right hn,start_sum (Nat.pos_of_ne_zero hn)]
  push_cast
  exact sum_congr rfl fun k hk => (ite_eq_right (Nat.pos_of_mem_divisors hk).ne').symm

theorem counts_step (d : ℕ) : counts (d+1) = counts d ⍟ 1 := by
  funext n
  rw [convolution_one]
  by_cases hn : n = 0
  · simp [counts,hn]
  rw [counts,ite_eq_right hn,divisor_step d (Nat.pos_of_ne_zero hn)]
  push_cast
  exact sum_congr rfl fun k hk => (ite_eq_right (Nat.pos_of_mem_divisors hk).ne').symm

theorem seed_counts : seedCounts = (1 - (pulse ⍟ 1)) + pulse := by
  funext n
  simp only [Pi.add_apply,Pi.sub_apply,Pi.one_apply,convolution_one]
  have he : (∑ k ∈ n.divisors, pulse k) = if 3 ∈ n.divisors then (1:ℂ) else 0 := by
    simp [pulse]
  simp only [he,Nat.mem_divisors]
  by_cases h : n = 0
  · simp [h,seedCounts,pulse]
  by_cases hn : n = 3
  · subst n
    simp [seedCounts,pulse,baseCount,keep]
  by_cases hd : 3 ∣ n <;> simp [seedCounts,pulse,baseCount,keep,h,hn,hd]

theorem pulse_sum (s : ℂ) : LSeriesHasSum pulse s (1/(3:ℂ)^s) := by
  have h (n : ℕ) (hn : n ≠ 3) : LSeries.term pulse s n = 0 := by
    simp [LSeries.term_def,pulse,hn]
  unfold LSeriesHasSum
  simpa [pulse] using hasSum_single 3 h

def colorFactor (s : ℂ) : ℂ := riemannZeta s - 1/(3:ℂ)^s * riemannZeta s + 1/(3:ℂ)^s

def seriesFormula (d : ℕ) (s : ℂ) : ℂ := colorFactor s * riemannZeta s ^ (d+1)

/-- Absolute convergence and the formula for the counts on Re(s) > 1. -/
theorem population_sum (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (counts d) s (seriesFormula d s) := by
  have hz := LSeriesHasSum_one hs
  induction d with
  | zero =>
    rw [counts_zero,seed_counts,seriesFormula,pow_one]
    exact ((hz.sub ((pulse_sum s).convolution hz)).add (pulse_sum s)).convolution hz
  | succ d ih =>
    rw [counts_step,seriesFormula,pow_succ,← mul_assoc]
    exact ih.convolution hz

/-- The coefficients here count actual infinite patterns. -/
theorem grid_series {ps : List ℕ} (hi : independent ps) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => ((grids ps n).ncard : ℂ)) s (seriesFormula ps.length s) := by
  refine (LSeriesHasSum_congr _ _ ?_).mpr (population_sum ps.length hs)
  intro n hn
  rw [counts,ite_eq_right hn,grids_count hi (Nat.pos_of_ne_zero hn)]

theorem extra_direction (d : ℕ) (s : ℂ) :
    seriesFormula (d+1) s = seriesFormula d s * riemannZeta s := by
  rw [seriesFormula,seriesFormula,pow_succ,← mul_assoc]

#print axioms counts_step
#print axioms population_sum
#print axioms grid_series
#print axioms extra_direction
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
