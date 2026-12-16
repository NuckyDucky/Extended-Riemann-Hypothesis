import LiuLayer
import Mathlib.NumberTheory.Real.Irrational

/-!
Irrational split weighting from Liu, Theorem 12.3, on our existing cylinder
scales. The normalization makes the pole exactly 1/2, even for the rational
field. We keep the rational weight at a ramified prime. We do not invoke
Liu's analytic estimates or the matrix obstruction.
-/
noncomputable section
namespace FieldTarget.LiuOneWeight

open PrimePairs PrimePairs.RelativeSelector NumberField
open ArtinPrimitiveRootsConjecture MinimalCompositum PrimeHorn
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

def θ : ℝ := Real.sqrt 2 / 4

theorem irrational : Irrational θ := by
  simpa [θ] using irrational_sqrt_two.div_natCast (m := 4) (by decide)

theorem range : 0 < θ ∧ θ ≤ 1/2 := by
  unfold θ
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def scale : ℝ := 2 * (1 - θ / Module.finrank ℚ K)

omit [IsGalois ℚ K] in
theorem scale_ge : 1 ≤ scale K := by
  have h : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  unfold scale
  linarith [div_le_self range.1.le h,range.2]

omit [IsGalois ℚ K] in
theorem scale_pos : 0 < scale K := lt_of_lt_of_le zero_lt_one (scale_ge K)

def weight (p : Nat.Primes) : ℝ :=
  (primeWeight (1 : Gal(ℚ/ℚ)) p - θ * primeWeight (1 : Gal(K/ℚ)) p) / scale K

theorem rational_weight (p : Nat.Primes) : primeWeight (1 : Gal(ℚ/ℚ)) p = dLog p := by
  have hs : Splits ℚ p := fun v _ => v.place.rat_deg
  rw [primeWeight,mass_one,ite_eq_left hs,one_mul]

theorem split_formula (p : Nat.Primes) :
    weight K p = (1 - θ * (if Splits K p then 1 else 0)) * dLog p / scale K := by
  rw [weight,rational_weight,primeWeight,mass_one]
  ring

def residue (f F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((θ : ℂ) * orderPerDegree K f z - orderPerDegree ℚ F z) / (scale K : ℂ)

variable {K} {f F : ℂ → ℂ}

theorem analytic (hf : IsContinuation K f) (hF : IsContinuation ℚ F) :
    PrimeAnalytic (weight K) (residue K f F) 2 := by
  have a := OrbitAnalyticTurn.identity hf
  have b := OrbitAnalyticTurn.identity hF
  have hn : (scale K : ℂ) ≠ 0 := by exact_mod_cast (scale_pos K).ne'
  constructor
  · have h := (b.hasResidues.add (a.hasResidues.mul (-(θ : ℂ)))).mul (scale K : ℂ)⁻¹
    have he : (fun z => (scale K : ℂ)⁻¹ *
        (-orderPerDegree ℚ F z + -(θ : ℂ) * -orderPerDegree K f z)) = residue K f F := by
      funext z
      unfold residue
      ring
    rw [he] at h
    apply h.congr_cofinite
    exact Filter.Eventually.of_forall fun p => by
      simp only [weight,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
  · intro z hz
    have h₁ := a.boundary z hz
    have h₂ := b.boundary z hz
    change -orderPerDegree K f z = _ at h₁
    change -orderPerDegree ℚ F z = _ at h₂
    rw [residue,div_eq_iff hn]
    by_cases e : z = 1
    · rw [ite_eq_left e] at h₁ h₂ ⊢
      rw [neg_eq_iff_eq_neg.mp h₁,neg_eq_iff_eq_neg.mp h₂]
      simp only [scale,Module.finrank_self, Nat.cast_one, Nat.cast_ofNat,
        Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.ofReal_ofNat,Complex.ofReal_natCast]
      ring
    · rw [ite_eq_right e] at h₁ h₂ ⊢
      rw [neg_eq_zero.mp h₁,neg_eq_zero.mp h₂]
      ring
  · intro p
    rw [split_formula]
    refine div_nonneg (mul_nonneg (sub_nonneg.mpr ?_) (dLog_pos p).le) (scale_pos K).le
    split <;> linarith [range.2]
  · intro p
    rw [weight,div_le_iff₀ (scale_pos K)]
    exact (sub_le_self _ (mul_nonneg range.1.le (primeWeight_nonneg _ _))).trans
      ((b.le p).trans (le_mul_of_one_le_right ((b.nonneg p).trans (b.le p)) (scale_ge K)))

omit [IsGalois ℚ K] in
/-- A zero in the top field cannot be hidden by any integral order below. -/
theorem detect {z : ℂ} (hf : IsContinuation K f) (hz : f z = 0) (F : ℂ → ℂ) :
    residue K f F z ≠ 0 := by
  apply div_ne_zero _ (by exact_mod_cast (scale_pos K).ne' : (scale K : ℂ) ≠ 0)
  intro he
  have hx := sub_eq_zero.mp he
  have hne := order_detects hf hz
  let m := (meromorphicOrderAt (meromorphicZeta f) z).untop₀
  let n := (meromorphicOrderAt (meromorphicZeta F) z).untop₀
  have hu : (θ : ℂ) = ((n:ℂ) * (Module.finrank ℚ K : ℂ)) / (m : ℂ) := by
    rw [← eq_div_iff hne] at hx
    rw [hx, orderPerDegree,orderPerDegree,Module.finrank_self,Nat.cast_one,div_one,div_div_eq_mul_div]
  apply irrational.ne_rational (n * (Module.finrank ℚ K : ℤ)) m
  apply Complex.ofReal_injective
  push_cast
  exact hu

/-- The only conditional estimate for a fixed field. -/
def Test (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  LiuLayer.SmoothCap (weight L) 2

omit [IsGalois ℚ K] in
theorem sign (hf : IsContinuation K f) (hF : IsContinuation ℚ F)
    (x : ℝ) (hx : 1/2 < x) (hy : x < 1) : 0 ≤ (residue K f F x).re := by
  have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hy.ne
  have h : meromorphicZeta F x ≠ 0 := by
    rw [hF.meromorphicZeta_eq_riemannZeta hn]
    exact CylinderDyadic.real_nonzero (by linarith : 0 < x) hy
  have he : orderPerDegree ℚ F x = 0 := by
    simp [orderPerDegree,WithTop.untop₀_eq_zero,hF.order_ne_top,
      (hF.meromorphicNFAt _).meromorphicOrderAt_eq_zero_iff,h]
  rw [residue,he,sub_zero,Complex.div_ofReal_re,Complex.re_ofReal_mul]
  exact div_nonneg (mul_nonneg range.1.le (order_nonneg hf hy)) (scale_pos K).le

theorem field (test : Test K) : DedekindZetaRH K := by
  apply RelativeERH.from_right
  intro f hf z hl hu hz
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  exact detect hf hz F (LiuLayer.vanish (analytic hf hF) (sign hf hF) test hl hu)

def AllTests : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], Test L

theorem strip (tests : AllTests) (F : Type) [Field F] [NumberField F] : DedekindZetaRH F := by
  apply allRH_of_twelfth_root_sextic_overfield_RH _ F
  intro L _ _ _ _ _
  exact field (tests L)

theorem conclusion (tests : AllTests) : _root_.ExtendedRiemannHypothesis.Statement := by
  intro F _ _
  obtain ⟨f,hf,_⟩ := existsContinuation F
  refine ⟨f,hf.entire,hf.eqOn,fun z hp hz => ?_⟩
  rcases lt_or_ge z.re 1 with hu|hu
  · have hne : z ≠ 1 := by rintro rfl; simp at hu
    exact strip tests F _ (continuation_dedekind hf) z hp hu
      ((meromorphicZeta_zero_iff hne).mpr hz)
  · exact (AxisLayer.right hf hu hz).elim

end FieldTarget.LiuOneWeight

#print axioms FieldTarget.LiuOneWeight.split_formula
#print axioms FieldTarget.LiuOneWeight.analytic
#print axioms FieldTarget.LiuOneWeight.detect
#print axioms FieldTarget.LiuOneWeight.field
#print axioms FieldTarget.LiuOneWeight.conclusion
