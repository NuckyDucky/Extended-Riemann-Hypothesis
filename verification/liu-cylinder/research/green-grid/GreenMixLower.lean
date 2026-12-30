import GreenMixGain
import GreenMixWindow

/-! One delay and one phase work for every member of a fixed finite family.
The probabilities may be chosen after the window is known. -/
noncomputable section
namespace GreenMix
open Complex Filter Deduction Set
open scoped Topology

variable {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ) (Φ : ι → ℂ → ℂ) (Z : ι → Set ℂ)
  {z c : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) (hc : c ≠ 0)
  (h : ∀ j ∈ S, PoleData (g j) (Φ j) (Z j) ∧ z ∈ Z j ∧
    ∃ m : ℝ, 0 < m ∧ Part (Φ j) z ((m:ℂ)*c))

include hz hz' hc h in
theorem lower (σ : ℝ) (hs : 2 < σ) (θ : ℝ) (_ht : 0 < θ) (ht' : θ < z.re) :
    ∃ (A : ℂ → ℂ) (γ : ℝ) (η : ℂ), Delay A ∧ ‖η‖ ≤ 1 ∧
      ∀ j ∈ S, ∀ M : ℝ, ∀ᶠ n : ℕ in atTop,
        M < (σ-θ)^n * read (fun s => A s * Φ j s) σ γ η n := by
  classical
  let T := ⋃ j ∈ S, Z j ∩ band σ z
  have ht : T.Finite := S.finite_toSet.biUnion (fun j hj => band_finite (h j hj).1 σ hz)
  have hp : ∀ p ∈ T, p.im ≠ 0 ∧ z.re < p.re := by
    intro p hmem
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hmem
    exact hj.2.2
  obtain ⟨A,hA,hn,kill⟩ := cancel_set T ht hp
  let v := A z * c
  have hv : v ≠ 0 := mul_ne_zero hn hc
  let η : ℂ := if z.im = 0 then 0 else (‖v‖:ℂ) / v
  refine ⟨A,z.im,η,hA,?_,?_⟩
  · unfold η
    split
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hv)]
  · intro j hj
    obtain ⟨hp,hjz,m,hm,hp'⟩ := h j hj
    refine dominant hp hs hz hz' ht' hjz hp' hA
      (fun p hmem => kill p (mem_iUnion₂.mpr ⟨j,hj,hmem⟩)) (fun hi => by simp [η,hi]) ?_
    intro hne
    have he : η * (A z * ((m:ℂ)*c)) = ((m * ‖v‖ : ℝ):ℂ) := by
      rw [show η = (‖v‖:ℂ) / v by simp [η,hne],mul_left_comm (A z),← show v = A z*c from rfl,
        mul_left_comm _ (m:ℂ),div_mul_cancel₀ _ hv,ofReal_mul]
    rw [he,ofReal_re]
    exact mul_pos hm (norm_pos_iff.mpr hv)

include hz hz' hc h in
theorem common {R k : ℝ} (hr : 1 < R) (hk : 0 < k) (hkr : k < R*z.re) :
    ∀ᶠ a : ℝ in atTop, ∀ l : ι → ℝ, (∀ j ∈ S, 0 ≤ l j) → (∑ j ∈ S, l j) = 1 →
      Real.exp (k*a) < area (fun x => ∑ j ∈ S, l j * g j x) a (R*a) := by
  have hg : ∀ j ∈ S, Signal (g j) (Φ j) := by
    intro j hj
    have hp := (h j hj).1
    exact ⟨hp.meas,hp.growth,hp.laplace⟩
  exact obstruction S g Φ hg hz hz' hr hk hkr (lower S g Φ Z hz hz' hc h)

#print axioms lower
#print axioms common
end GreenMix
