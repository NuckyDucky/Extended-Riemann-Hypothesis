import SquareActual
/-! A real triangle of polynomial squares. The common shift may have either parity.
A negative real node is harmless for the strip, since its squared zero lies to
the right of the observation point. -/
noncomputable section
namespace FieldTarget.NewtonReview.SquareTest
open Finset Filter Topology
open scoped ComplexConjugate

open Metric
def Triangles (a : ℝ) (b : ℕ → ℂ) : Prop :=
  ∀ (N : ℕ) (p q : ℕ → ℝ) (M : ℕ), ∃ m ≥ M,
    0 ≤ (block a b N p m).re ∧ 0 ≤ (block a b N q m).re ∧
    0 ≤ (block a b N (p+q) m).re

theorem triangles_of_late {a : ℝ} {b : ℕ → ℂ} (h : Late a b) : Triangles a b := by
  intro N p q M
  obtain ⟨m,hm,hv⟩ := h N M
  exact ⟨2*m,by omega,hv p,hv q,hv (p+q)⟩

theorem phase_any {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ → ℕ) :
    ∃ (u : ℂ) (f : ℕ → ℕ), ‖u‖ = 1 ∧ (z = 1 → u = 1) ∧
      StrictMono f ∧ Tendsto (fun j => z ^ n (f j)) atTop (𝓝 u) := by
  let g := fun j => z ^ n j
  have hn (j : ℕ) : ‖g j‖ = 1 := by simp [g,norm_pow,hz]
  obtain ⟨u,_,f,hf,ht⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (x:=g) (fun j => by simp [mem_closedBall,hn])
  refine ⟨u,f,?_,?_,hf,ht⟩
  · exact tendsto_nhds_unique ht.norm (by simp [hn])
  intro he
  exact tendsto_nhds_unique ht (by simp [Function.comp_def,g,he])

def isolates (T : Finset ℂ) (z : ℂ) (N : ℕ) (v : ℕ → ℝ) (c : ℂ) : Prop :=
  ∀ y ∈ T, read N v y =
    (if y = z then c else 0) + (if conj y = z then conj c else 0)

theorem add_isolates {T : Finset ℂ} {z : ℂ} {N : ℕ} {p q : ℕ → ℝ} {c e : ℂ}
    (hp : isolates T z N p c) (hq : isolates T z N q e) :
    isolates T z N (p+q) (c+e) := by
  intro y hy
  have hread : read N (p+q) y = read N p y + read N q y := by
    simp [read,add_mul,Finset.sum_add_distrib]
  rw [hread,hp y hy,hq y hy,map_add]
  split_ifs <;> ring

/-- One vector at one common subsequence tests one real projection. -/
theorem projection {a d : ℝ} {b : ℕ → ℂ} {s : Finset ℂ} {w : ℂ → ℕ}
    (hd : 0 < d) (hw : ∀ x ∈ s, 0 < w x)
    (ht : Tendsto (fun m => (d:ℂ)^(m+1) * (b m - terms a s w m)) atTop (𝓝 0))
    {x : ℂ} (hx : x ∈ s) {u : ℂ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hph : Tendsto (fun j => ((d:ℂ) * node a x)^m j) atTop (𝓝 u))
    {N : ℕ} {v : ℕ → ℝ} {c : ℂ} (hv : isolates (s.image (node a)) (node a x) N v c)
    (hwin : ∀ j, 0 ≤ (block a b N v (m j)).re) :
    0 ≤ (weight a (node a x) * u * mark (node a x) c ^ 2).re := by
  let z := node a x
  have err := (Complex.continuous_re.tendsto _).comp ((row_error hd ht N v).comp hm)
  have good := ((Complex.continuous_re.tendsto _).comp ((hph.const_mul (weight a z)).mul_const (mark z c ^ 2))).const_mul
    (mass s a z w)
  have goal : Tendsto (fun j => ((d:ℂ)^(m j) * block a b N v (m j)).re) atTop
      (𝓝 (mass s a z w * (weight a z * u * mark z c ^ 2).re)) := by
    have hb := err.add good
    rw [Complex.zero_re,zero_add] at hb
    apply hb.congr' (.of_forall fun j => ?_)
    simp only [Function.comp_def,Complex.sub_re]
    rw [isolated s w a d z c (m j) N v hv]
    exact sub_add_cancel _ _
  have hh : 0 ≤ mass s a z w * (weight a z * u * mark z c ^ 2).re := by
    apply ge_of_tendsto goal
    filter_upwards with j
    rw [← Complex.ofReal_pow,Complex.re_ofReal_mul]
    exact mul_nonneg (pow_nonneg hd.le _) (hwin j)
  exact nonneg_of_mul_nonneg_right hh (mass_pos a hw hx)


def probe : ℂ := -(1/2) + Complex.I

theorem triangle_zero {w : ℂ} (h1 : 0 ≤ (w * (1:ℂ)^2).re)
    (h2 : 0 ≤ (w * probe^2).re) (h3 : 0 ≤ (w * (1+probe)^2).re) : w = 0 := by
  norm_num [probe,pow_two,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] at h1 h2 h3
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> linarith

theorem positive_phase {a d : ℝ} {x : ℂ} (ha : x.re < a) (hd : d = ‖(a:ℂ)-x‖)
    (he : conj (node a x) = node a x) : (d:ℂ)*node a x = 1 := by
  simp only [node,map_inv₀,map_sub,Complex.conj_ofReal,inv_inj,sub_right_inj] at he
  have hi : x.im = 0 := by
    have hh := congrArg Complex.im he
    rw [Complex.conj_im] at hh
    linarith
  have e : (a:ℂ) - x = ((a-x.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [hi]
  rw [hd,node,e,Complex.norm_of_nonneg (sub_pos.mpr ha).le]
  exact mul_inv_cancel₀ (by exact_mod_cast (sub_pos.mpr ha).ne')

end FieldTarget.NewtonReview.SquareTest
end


#print axioms FieldTarget.NewtonReview.SquareTest.projection
#print axioms FieldTarget.NewtonReview.SquareTest.triangle_zero
