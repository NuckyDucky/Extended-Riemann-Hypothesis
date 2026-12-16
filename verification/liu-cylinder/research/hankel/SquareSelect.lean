import SquareFinite
/-! A common phase for the real tests on one conjugate pair. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric
def mark (z c : ℂ) := c + if conj z = z then conj c else 0
def packet (a d : ℝ) (z c : ℂ) (m : ℕ) := weight a z * ((d:ℂ)*z)^m * c^2
def mass (s : Finset ℂ) (a : ℝ) (z : ℂ) (w : ℂ → ℕ) :=
  ∑ x ∈ s, if node a x = z ∨ conj (node a x) = z then (w x:ℝ) else 0

theorem mass_pos {s : Finset ℂ} (a : ℝ) {w : ℂ → ℕ} (h : ∀ x ∈ s, 0 < w x)
    {x : ℂ} (hx : x ∈ s) : 0 < mass s a (node a x) w := by
  unfold mass
  refine sum_pos' (fun i _ => by split <;> positivity) ⟨x,hx,?_⟩
  simpa using h x hx

theorem packet_conj (a d : ℝ) (z c : ℂ) (m : ℕ) :
    (packet a d (conj z) (conj c) m).re = (packet a d z c m).re := by
  have he : packet a d (conj z) (conj c) m = conj (packet a d z c m) := by
    simp [packet,weight]
  rw [he,Complex.conj_re]

theorem isolated (s : Finset ℂ) (w : ℂ → ℕ) (a d : ℝ) (z c : ℂ) (m N : ℕ) (v : ℕ → ℝ)
    (hv : ∀ y ∈ s.image (node a), read N v y =
      (if y = z then c else 0) + (if conj y = z then conj c else 0)) :
    (∑ x ∈ s, (w x:ℂ) * weight a (node a x) * ((d:ℂ) * node a x)^m *
      read N v (node a x)^2).re = mass s a z w * (packet a d z (mark z c) m).re := by
  rw [Complex.re_sum,mass,Finset.sum_mul]
  refine sum_congr rfl fun x hx => ?_
  generalize hy : node a x = y
  have hp := hv y (mem_image.mpr ⟨x,hx,hy⟩)
  rw [hp,mul_assoc,mul_assoc]
  by_cases he : y = z
  · rw [he]
    simp [mark,packet,mul_assoc]
  by_cases hq : conj y = z
  · have hh : conj z ≠ z := by
      rw [← hq,starRingEnd_self_apply]
      exact fun e => he (e.trans hq)
    have hyz : y = conj z := by rw [← hq,starRingEnd_self_apply]
    rw [ite_eq_right he,ite_eq_left hq,zero_add,ite_eq_left (Or.inr hq),
      show mark z c = c by simp [mark,hh],← packet_conj a d z c m]
    rw [hyz]
    simp [packet,mul_assoc]
  · simp [he,hq]

theorem phase {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ → ℕ) :
    ∃ (u : ℂ) (f : ℕ → ℕ), ‖u‖ = 1 ∧ (conj z = z → u = 1) ∧
      StrictMono f ∧ Tendsto (fun j => z ^ (2*n (f j))) atTop (𝓝 u) := by
  let g := fun j => z ^ (2*n j)
  have hn (j : ℕ) : ‖g j‖ = 1 := by simp [g,norm_pow,hz]
  obtain ⟨u,_,f,hf,ht⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (x:=g) (fun j => by simp [mem_closedBall,hn])
  refine ⟨u,f,?_,?_,hf,ht⟩
  · exact tendsto_nhds_unique ht.norm (by simp [hn])
  intro he
  have h2 : z^2 = 1 := by
    rw [pow_two]
    have h := Complex.conj_mul' z
    simpa [he,hz] using h
  exact tendsto_nhds_unique ht (by simp [Function.comp_def,g,pow_mul,h2])

end FieldTarget.NewtonReview.SquareTest
end

#print axioms FieldTarget.NewtonReview.SquareTest.isolated
#print axioms FieldTarget.NewtonReview.SquareTest.phase
