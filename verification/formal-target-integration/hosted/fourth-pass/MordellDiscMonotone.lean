import FormalTargets.SharpMordellConjecture

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Module
open scoped LaurentSeries
open SharpMordellConjecture.Arithmetic.MilnorWood
open SharpMordellConjecture.Arithmetic.SmoothCurve
namespace FourthPassHosted

theorem divisorHeightBound_mono {F : Type} [Field F]
    {A : Subalgebra F F⸨X⸩} {I : Ideal A} {g : ℕ} {a b : ℝ}
    (hab : a ≤ b) (h : DivisorHeightLe g I a) :
    DivisorHeightLe g I b := by
  rcases h with ⟨E,hE,hN,hA,χ,μ,ν,hχ,hI,hInf,hf,hfin,hbound⟩
  letI : Field E := hE
  letI : NumberField E := hN
  letI : Algebra F E := hA
  refine ⟨E,hE,hN,hA,χ,μ,ν,hχ,hI,hInf,hf,hfin,hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)

theorem discBound_mono {F : Type} [Field F] [NumberField F]
    (P : Pair F) {a b : ℝ} (hab : a ≤ b) (h : P.DiscLe a) :
    P.DiscLe b := by
  constructor
  · intro E _ _ _ u f n α hp hfactor
    exact (h.1 E u f n α hp hfactor).trans
      (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
  · intro j I hg hj hI
    exact divisorHeightBound_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))
      (h.2 j I hg hj hI)

theorem discMordellBound_mono (G G' : ℕ → ℕ) (hGG : ∀ s, G s ≤ G' s)
    (h : DiscMordell G) : DiscMordell G' := by
  intro s F _ _ P hs hsize
  have hc : (G s : ℝ) ≤ G' s := by exact_mod_cast hGG s
  exact discBound_mono P (add_le_add le_rfl hc) (h s F P hs hsize)

#print axioms divisorHeightBound_mono
#print axioms discBound_mono
#print axioms discMordellBound_mono
end FourthPassHosted
