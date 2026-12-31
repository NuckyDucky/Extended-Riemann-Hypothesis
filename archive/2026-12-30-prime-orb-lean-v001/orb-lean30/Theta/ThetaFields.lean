import Discriminant23ClassLogDerivative
import DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace OrbThetaTrial
open Real Set Filter MeasureTheory
noncomputable section

noncomputable def alpha := 2 * π / √23

def q₀ (x y : ℤ) := x*x+x*y+6*y*y
def q₁ (x y : ℤ) := 2*x*x+x*y+3*y*y

def lattice (Q : ℤ → ℤ → ℤ) (q : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, if p = (0,0) then 0 else q ^ (Q p.1 p.2).toNat

def latticeWeight (Q : ℤ → ℤ → ℤ) (s : ℂ) (y : ℝ) :=
  ((y:ℂ)^(s-1)+(y:ℂ)^(-s)) * (lattice Q (exp (-alpha*y)):ℂ)

def oldFold (Q : ℤ → ℤ → ℤ) (s : ℂ) :=
  ∫ y in Ioi 1, latticeWeight Q s y

def oldGamma (w : ℂ) := (23:ℂ)^(w/2) * Complex.Gammaℂ w
def oldTotal (w : ℂ) := oldFold q₀ w + 2*oldFold q₁ w
def oldCharacter (w : ℂ) := oldFold q₀ w - oldFold q₁ w

def quarter := {z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im}

structure HalfPlane (F D K : ℂ → ℂ) : Prop where
  aF : AnalyticOnNhd ℂ F quarter
  aD : AnalyticOnNhd ℂ D quarter
  aK : AnalyticOnNhd ℂ K quarter
  base : ∀ w : ℂ, 1 < w.re → oldGamma w * F w = oldTotal w - 3 / (w*(1-w))
  character : ∀ w : ℂ, 1 < w.re → oldGamma w * D w = oldCharacter w
  sextic : ∀ w : ℂ, 1 < w.re → K w = F w * D w^2
theorem of_series {F D K zF zK C₁ C₂ : ℂ → ℂ}
    (aF : DifferentiableOn ℂ F ({1}ᶜ : Set ℂ))
    (aK : DifferentiableOn ℂ K ({1}ᶜ : Set ℂ))
    (aD : Differentiable ℂ D)
    (hF : ∀ w : ℂ, 1 < w.re → F w = zF w)
    (hK : ∀ w : ℂ, 1 < w.re → K w = zK w)
    (h₁ : ∀ w : ℂ, 1 < w.re → D w = C₁ w)
    (h₂ : ∀ w : ℂ, 1 < w.re → D w = C₂ w)
    (hbase : ∀ w : ℂ, 1 < w.re → oldGamma w * zF w = oldTotal w - 3 / (w*(1-w)))
    (hchar : ∀ w : ℂ, 1 < w.re → oldGamma w * C₁ w = oldCharacter w)
    (hprod : ∀ w : ℂ, 1 < w.re → zK w = zF w * C₁ w * C₂ w) :
    HalfPlane F D K := by
  have hm (w : ℂ) (hw : w ∈ quarter) : ({1}ᶜ : Set ℂ) ∈ nhds w := by
    refine isOpen_compl_singleton.mem_nhds ?_
    change w ≠ 1
    have hi : 0 < w.im := hw.2
    intro he
    rw [he,Complex.one_im] at hi
    exact lt_irrefl _ hi
  refine ⟨fun w hw => aF.analyticAt (hm w hw),fun w _ => aD.analyticAt w,
    fun w hw => aK.analyticAt (hm w hw),?_,?_,?_⟩
  · intro w hw
    rw [hF w hw,hbase w hw]
  · intro w hw
    rw [h₁ w hw,hchar w hw]
  · intro w hw
    rw [hK w hw,hprod w hw,hF w hw,← h₁ w hw,← h₂ w hw,pow_two,mul_assoc]

end
end OrbThetaTrial
/- Historical arithmetic bridge. The normalization of the completed base
is reconstructed from the public continued identity and the pair Mellin
transform, as in DedekindDiscriminant23CompletedProduct. -/
namespace OrbThetaTrialField
open Set Filter Topology MeasureTheory
open scoped NumberField nonZeroDivisors
open NumberField NumberField.InfinitePlace FieldTarget
open DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.AbelianQuotient.Theta
open DedekindZetaZeroFree.Hecke
open OrbThetaTrial
noncomputable section
set_option maxHeartbeats 900000

local notation "F23" => (discriminant23QuadraticSubfield : Type)
local notation "L23" => Discriminant23GaloisField
local notation "c₂" => discriminant23NormTwoClass

theorem gammaF (w : ℂ) : zetaGammaFactor F23 w = oldGamma w := by
  let : IsTotallyComplex F23 := discriminant23_quadratic_totallyComplex
  have hReal := IsTotallyComplex.nrRealPlaces_eq_zero F23
  have hComplex : nrComplexPlaces F23 = 1 := by
    have h := discriminant23_quadratic_place_count
    rwa [card_eq_nrRealPlaces_add_nrComplexPlaces,hReal,zero_add] at h
  unfold zetaGammaFactor oldGamma
  rw [hReal,hComplex,discriminant23_quadratic_discriminant]
  norm_num

theorem principal : discriminant23PrincipalForm = q₀ := by
  funext x y
  unfold discriminant23PrincipalForm q₀
  ring

theorem other : discriminant23OtherForm = q₁ := by
  funext x y
  unfold discriminant23OtherForm q₁
  ring

theorem baseFold (w : ℂ) :
    (idealClassThetaPair F23 1).Λ₀ w = oldFold q₀ w := by
  rw [discriminant23_classLambdaZero_eq_fold,oldFold]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [discriminant23ClassKernel,ite_true,principal]
  rfl

theorem classFold (w : ℂ) :
    (idealClassThetaPair F23 c₂).Λ₀ w = oldFold q₁ w := by
  rw [discriminant23_classLambdaZero_eq_fold,oldFold]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [discriminant23ClassKernel,ite_eq_right discriminant23_normTwoClass_ne_one,other]
  rfl

theorem base_right (w : ℂ) (hw : 1 < w.re) :
    oldGamma w * dedekindZeta F23 w = oldTotal w - 3 / (w*(1-w)) := by
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have he : 1-w ≠ 0 := sub_ne_zero.mpr h1.symm
  let P := mixedThetaPair F23
  have hM : P.Λ w = zetaGammaFactor F23 w * dedekindZeta F23 w :=
    (P.hasMellin hw).2.symm.trans (hasMellin_mixedThetaPair F23 hw).2
  have hP : P.Λ w = P.Λ₀ w - P.f₀/(w*(1-w)) := by
    have hk : P.k = 1 := rfl
    have hε : P.ε = 1 := rfl
    have hg : P.g₀ = P.f₀ := mixedThetaPair_global_g₀_eq_f₀ F23
    rw [WeakFEPair.Λ,hk,hε,hg,Complex.ofReal_one,smul_eq_mul,smul_eq_mul]
    field_simp [h0,he]
    ring
  have hB : w*(1-w)*P.Λ₀ w - P.f₀ = w*(1-w)*oldTotal w - 3 := by
    have h := discriminant23_continued_completed_base w
    rw [discriminant23TotalFold,baseFold,classFold] at h
    exact h
  rw [← gammaF,← hM,hP]
  apply mul_left_cancel₀ (mul_ne_zero h0 he)
  rw [mul_sub (w*(1-w)),mul_sub (w*(1-w)),mul_div_cancel₀ _ (mul_ne_zero h0 he),mul_div_cancel₀ _ (mul_ne_zero h0 he)]
  exact hB

theorem char_right (w : ℂ) (hw : 1 < w.re) :
    oldGamma w * discriminant23ClassSeries 1 w = oldCharacter w := by
  rw [← gammaF,discriminant23_completed_character_eq_fold (Or.inl rfl) hw,
    discriminant23CharacterFold,baseFold,classFold,oldCharacter]

#print axioms principal
#print axioms other
#print axioms gammaF
#print axioms baseFold
#print axioms classFold
#print axioms base_right
#print axioms char_right

/-- On the half-plane of convergence the chosen analytic continuation is
equal to the original Dedekind series. -/
def continued (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  Classical.choose (zetaContinuation K)

theorem continued_spec (K : Type) [Field K] [NumberField K] :
    DifferentiableOn ℂ (continued K) ({1}ᶜ : Set ℂ) ∧
    ∀ w : ℂ, 1 < w.re → continued K w = dedekindZeta K w :=
  Classical.choose_spec (zetaContinuation K)

theorem fields : HalfPlane (continued F23) discriminant23ClassFactor (continued L23) :=
  of_series (C₁:=discriminant23ClassSeries 1) (C₂:=discriminant23ClassSeries 2)
    (continued_spec F23).1 (continued_spec L23).1 discriminant23_classFactor_entire
    (continued_spec F23).2 (continued_spec L23).2
    (fun _ hw => discriminant23_classFactor_eq_classSeries (Or.inl rfl) hw)
    (fun _ hw => discriminant23_classFactor_eq_classSeries (Or.inr rfl) hw)
    base_right char_right (fun _ hw => discriminant23_dedekindZeta_eq_classSeries hw)

#print axioms continued_spec
#print axioms fields
end
end OrbThetaTrialField
