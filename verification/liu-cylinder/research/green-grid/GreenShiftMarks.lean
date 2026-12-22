import GreenShift
import GreenGeometric

/-! Real shifts weight the increments. A separate finite shift matrix
stores those weighted terms in chronological order along its first row. -/
noncomputable section
namespace GreenShiftMarks
open GreenShift RecursivePaint Finset FieldTarget SuperZetaResearch.LiuComparison

def v (u t : ℝ) (j : ℕ) := exactTraceReading (u+j*t)

def increment (u t : ℝ) (j : ℕ) : ℝ :=
  let a := u+j*t
  rho t * Real.exp (-a/2) *
    ((∑ p ∈ active (a+t) \ active a, discriminant23PrimeLogWeight p) -
      ∑ p ∈ active a \ active (a+t), discriminant23PrimeLogWeight p)

theorem step (u t : ℝ) (j : ℕ) :
    v u t (j+1) = rho t * v u t j + increment u t j := by
  unfold v increment
  dsimp only
  rw [show u + (↑(j+1 : ℕ) : ℝ)*t = (u+j*t)+t by push_cast; ring,
    shift (u+j*t) t, change (u+j*t) t]

def weighted (u t : ℝ) (N j : ℕ) := rho t ^ (N-1-j) * increment u t j

theorem unroll (u t : ℝ) (N : ℕ) :
    exactTraceReading (u+N*t) = rho t ^ N * exactTraceReading u +
      ∑ j ∈ range N, weighted u t N j := by
  simpa only [v, weighted, Nat.cast_zero, zero_mul, add_zero] using
    GreenGeometric.unroll (v u t) (increment u t) (step u t) N

abbrev degree (d : ℕ) (_ : Unit) := d
abbrev Store (d : ℕ) := Paint (degree d) ℝ
def w (d : ℕ) : Store d := mark (degree d) ()

theorem order (d k : ℕ) : w d ^ k = 0 ↔ d+2 ≤ k :=
  exact_order (degree d) () k

theorem nonzero (d : ℕ) : w d ≠ 0 := by
  simpa only [pow_one] using mt (order d 1).mp (by omega)

def record (u t : ℝ) (d : ℕ) : Store d :=
  ∑ j ∈ range (d+2), weighted u t (d+2) j • (w d)^j

def entry {d : ℕ} (M : Store d) (j : ℕ) : ℝ :=
  if hj : j < d+2 then M 0 (fun _ => ⟨j,hj⟩) else 0

theorem read_entry (u t : ℝ) (d j : ℕ) (hj : j < d+2) :
    entry (record u t d) j = weighted u t (d+2) j := by
  rw [entry, dite_eq_left hj, record, Matrix.sum_apply]
  simp [Matrix.smul_apply, w, mark_power, term, degree, hj]

def decode {d : ℕ} (M : Store d) := ∑ j ∈ range (d+2), entry M j

theorem residual (u t : ℝ) (d : ℕ) :
    |exactTraceReading (u + ((d+2 : ℕ) : ℝ)*t) - decode (record u t d)| =
      rho t ^ (d+2) * |exactTraceReading u| := by
  have h : decode (record u t d) = ∑ j ∈ range (d+2), weighted u t (d+2) j :=
    sum_congr rfl fun j hj => read_entry u t d j (mem_range.mp hj)
  rw [h, unroll, add_sub_cancel_right, abs_mul, abs_of_pos (pow_pos (rho_pos t) _)]

/-- The same truncation order works for every bounded starting reading. -/
theorem uniform {t ε : ℝ} (M : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ d : ℕ, w d ≠ 0 ∧ (∀ k : ℕ, w d ^ k = 0 ↔ d+2 ≤ k) ∧
      ∀ u : ℝ, |exactTraceReading u| ≤ M →
        |exactTraceReading (u + ((d+2 : ℕ) : ℝ)*t) - decode (record u t d)| ≤ ε := by
  obtain ⟨N,hN,h⟩ := GreenGeometric.cutoff M (rho_pos t).le (rho_lt_one ht) hε
  refine ⟨N-2, nonzero _, order _, fun u hu => ?_⟩
  rw [residual, Nat.sub_add_cancel hN]
  exact (mul_le_mul_of_nonneg_left hu (pow_pos (rho_pos t) N).le).trans h

theorem at_start (u : ℝ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ d : ℕ, w d ≠ 0 ∧ (∀ k : ℕ, w d ^ k = 0 ↔ d+2 ≤ k) ∧
      |exactTraceReading (u + ((d+2 : ℕ) : ℝ)*t) - decode (record u t d)| ≤ ε := by
  obtain ⟨d,hw,ho,h⟩ := uniform |exactTraceReading u| ht hε
  exact ⟨d,hw,ho,h u le_rfl⟩

#print axioms step
#print axioms unroll
#print axioms order
#print axioms nonzero
#print axioms read_entry
#print axioms residual
#print axioms uniform
#print axioms at_start
end GreenShiftMarks
