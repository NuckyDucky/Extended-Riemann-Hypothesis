import OrderedMassCore
namespace OrderedMass
open Finset
noncomputable section
theorem weighted_endpoint_bound (n : ℕ) (a b c d w : ℕ → ℝ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ range n, w i * ((b i-a i)+(d i-c i)-2*mass (a i) (b i) (c i) (d i))) ≤
    ∑ i ∈ range n, w i * (|a i-c i|+|b i-d i|) := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (endpoint_bound (hab i) (hcd i)) (hw i)
def endpointPaint (a b c d : ℝ) : Quaternion ℝ := ⟨a,b,c,d⟩
theorem endpoint_paint_read (a b c d : ℝ) :
    let q := endpointPaint a b c d
    (q.re,q.imI,q.imJ,q.imK) = (a,b,c,d) := rfl
theorem endpoint_paint_bound {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    let q := endpointPaint a b c d
    (b-a)+(d-c)-2*mass a b c d ≤ |q.re-q.imJ|+|q.imI-q.imK| :=
  endpoint_bound hab hcd
end
end OrderedMass
#print axioms OrderedMass.weighted_endpoint_bound
#print axioms OrderedMass.endpoint_paint_read
#print axioms OrderedMass.endpoint_paint_bound
