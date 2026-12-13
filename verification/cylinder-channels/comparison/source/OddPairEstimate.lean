import OddTaylor

/-!
# A bound that uses the conjugate pair before taking absolute values
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius
open scoped ComplexConjugate
noncomputable section

def integerResidual (n : ℕ) (s : ℂ) :=
  node n^(-s) + conj (node n)^(-s) - 2 * grid n^(-s)

def firstBound (A a B : ℝ) := B * (A^(-2*a-1/2) * Real.exp (Real.pi*B))

private theorem linear_bound {A a B : ℝ} {w s : ℂ}
    (hA : 1 ≤ A) (hw : A ≤ w.re) (ha : 0 < a)
    (hl : 2*a-1/2 ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖linearPower s w‖ ≤ firstBound A a B := by
  rw [linearPower, norm_mul,norm_neg]
  apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
  exact power_growth hA hw (by simp; linarith) (by linarith)
    (by simpa using (Complex.abs_im_le_norm s).trans hb)

private theorem quadratic_bound {A a B : ℝ} {w s : ℂ}
    (hA : 1 ≤ A) (hw : A ≤ w.re) (ha : 0 < a)
    (hl : 2*a-1/2 ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖squarePower s w‖ ≤ firstBound A a B * (B+1) / A := by
  have hB := (norm_nonneg s).trans hb
  have h : ‖-s-1‖ ≤ B+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_one]
    linarith
  have hp : 0 < A := by linarith
  rw [squarePower,norm_mul,norm_mul,norm_neg]
  calc
    _ ≤ B*((B+1)*(A^(-2*a-1/2-1)*Real.exp (Real.pi*B))) := by
      apply mul_le_mul hb _ (by positivity) hB
      apply mul_le_mul h _ (norm_nonneg _) (by positivity)
      exact power_growth hA hw (by simp; linarith) (by linarith)
        (by simpa using (Complex.abs_im_le_norm s).trans hb)
    _ = _ := by rw [Real.rpow_sub_one hp.ne',firstBound]; ring

private theorem combine {s z c : ℂ} {D M L E : ℝ}
    (h₁ : ‖z^(-s)-c^(-s)-linearPower s c*(z-c)‖ ≤ M*D^2)
    (h₂ : ‖(conj z)^(-s)-c^(-s)-linearPower s c*(conj z-c)‖ ≤ M*D^2)
    (h₃ : ‖linearPower s c‖ ≤ L)
    (h₄ : ‖(z-c)+(conj z-c)‖ ≤ E) :
    ‖z^(-s)+(conj z)^(-s)-2*c^(-s)‖ ≤ 2*(M*D^2) + L*E := by
  have he := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hm := mul_le_mul h₃ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₃)
  rw [← norm_mul] at hm
  rw [two_mul (M*D^2)]
  convert (norm_add_le _ _).trans (add_le_add he hm) using 2
  ring_nf

theorem grid_bound {s : ℂ} {n : ℕ} (hn : 3 ≤ n)
    {a B : ℝ} (ha : 0 < a) (hl : 2*a-1/2 ≤ s.re) (hb : ‖s‖ ≤ B) :
    ‖integerResidual n s‖ ≤
      firstBound (((n:ℝ)+1)^2/2) a B * (6400*(B+1)+14) * (levelHeight n)^2 := by
  let N := (n:ℝ)+1
  let A := N^2/2
  let M := firstBound A a B*(B+1)/A
  have hN : 0 < N := by unfold N; positivity
  have hA : 1 ≤ A := by
    have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold A N
    nlinarith
  have hB := (norm_nonneg s).trans hb
  have hM : 0 ≤ M := by unfold M firstBound; positivity
  have hs (w : ℂ) (hw : A ≤ w.re) : ‖squarePower s w‖ ≤ M :=
    quadratic_bound hA hw ha hl hb
  have ht := taylor_power (zero_lt_one.trans_le hA) (grid_real n)
    (lower_real n hn).1 (gap_size n) hM hs
  have hu := taylor_power (zero_lt_one.trans_le hA) (grid_real n)
    (z:=conj (node n)) (lower_real n hn).1 ((gap_conj n).trans_le (gap_size n)) hM hs
  apply (combine ht hu (linear_bound hA (grid_real n) ha hl hb) (gap_sum n)).trans
  change 2*(M * (40*N*levelHeight n)^2) + firstBound A a B * (14*(levelHeight n)^2) ≤
    firstBound A a B * _ * _
  apply le_of_eq
  unfold M A
  field_simp
  ring

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.grid_bound
