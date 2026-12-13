import GaussianFiniteWindow
import GaussianOrderedPrefix
import GaussianSharpMangoldt

/-! Signed tail control: the existing absolute majorant is used only to
establish summability; the actual upper-tail estimate uses b(n) ≤ 1.
Thus it does not pay for large negative coefficients or the field degree. -/
namespace ERH.ExternalResearch
open Complex Finset
open scoped BigOperators
noncomputable section

def signedGaussianTailRate (N : ℕ) (t0 : ℝ) : ℝ :=
  ((N+1:ℕ):ℝ)*t0^2

def signedGaussianTailBudget (N : ℕ) (t0 : ℝ) : ℝ :=
  let a := signedGaussianTailRate N t0
  Real.exp (-a*((N+1:ℕ):ℝ))/(1-Real.exp (-a))

theorem signedGaussianTailRate_pos (N : ℕ) {t0 : ℝ} (ht0 : 0<t0) :
    0<signedGaussianTailRate N t0 := by
  unfold signedGaussianTailRate
  positivity

theorem signedGaussianTailBudget_nonneg (N : ℕ) {t0 : ℝ} (ht0 : 0<t0) :
    0 ≤ signedGaussianTailBudget N t0 := by
  unfold signedGaussianTailBudget
  exact div_nonneg (Real.exp_pos _).le
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (signedGaussianTailRate_pos N ht0)))).le

theorem signed_gaussian_tail_atom {b : ℕ → ℝ} {t0 t : ℝ}
    (hb : ∀ n, b n≤1) (ht0 : 0<t0) (ht : t0≤t) (N k : ℕ) :
    b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2) ≤
      Real.exp (-signedGaussianTailRate N t0*((N+1:ℕ):ℝ))*
      (Real.exp (-signedGaussianTailRate N t0))^k := by
  let a := signedGaussianTailRate N t0
  let n := k+(N+1)
  have hn : (0:ℝ)≤n := Nat.cast_nonneg n
  have hnR : ((N+1:ℕ):ℝ)≤n := by
    exact_mod_cast (Nat.le_add_left (N+1) k)
  have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have hscale : ((n:ℝ)*t0)^2≤((n:ℝ)*t)^2 := by
    apply pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hn) 2
  have hnscale : ((N+1:ℕ):ℝ)*(n:ℝ)*t0^2≤((n:ℝ)*t0)^2 := by
    have hh := mul_le_mul_of_nonneg_right hnR (mul_nonneg hn (sq_nonneg t0))
    nlinarith only [hh]
  have hrate : a*(n:ℝ)≤Real.pi*((n:ℝ)*t)^2 := by
    have hh := mul_le_mul_of_nonneg_right hπ (sq_nonneg ((n:ℝ)*t))
    dsimp [a,signedGaussianTailRate]
    nlinarith only [hh,hscale,hnscale]
  change b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)≤_
  calc
    _ ≤ Real.exp (-Real.pi*((n:ℝ)*t)^2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
    _ ≤ Real.exp (-a*(n:ℝ)) :=
      Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hrate)
    _ = _ := by
      have he : -a*(n:ℝ)= -a*((N+1:ℕ):ℝ)+(k:ℝ)*(-a) := by
        dsimp [n]
        push_cast
        ring
      rw [he,Real.exp_add,Real.exp_nat_mul]

theorem signed_gaussian_tail_upper {b : ℕ → ℝ} {B t0 t : ℝ}
    (hb : ∀ n, |b n|≤B*(n:ℝ)) (hb' : ∀ n, b n≤1)
    (ht0 : 0<t0) (ht : t0≤t) (N : ℕ) :
    (∑' k : ℕ, b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2)) ≤
      signedGaussianTailBudget N t0 := by
  obtain ⟨hs,_⟩ := gaussian_tail_bound hb ht0 ht N
  let a := signedGaussianTailRate N t0
  let q := Real.exp (-a)
  let M := Real.exp (-a*((N+1:ℕ):ℝ))
  have hq : 0≤q := (Real.exp_pos _).le
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (signedGaussianTailRate_pos N ht0))
  have hg : Summable (fun k : ℕ => M*q^k) := (summable_geometric_of_lt_one hq hq1).mul_left M
  calc
    _ ≤ ∑' k : ℕ, M*q^k :=
      hs.tsum_le_tsum (fun k => signed_gaussian_tail_atom hb' ht0 ht N k) hg
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
      rfl

theorem rawGaussian_signed_finite_upper {b : ℕ → ℝ} {B t0 t : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ)) (hb' : ∀ n, b n≤1)
    (ht0 : 0<t0) (ht : t0≤t) (N : ℕ) :
    (rawGaussian (fun n => (b n:ℂ)) t).re≤
      finiteGaussian b t N+signedGaussianTailBudget N t0 := by
  let F := fun n : ℕ => b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)
  have hzero : F 0=0 := by simp [F,hb0]
  obtain ⟨hs,_⟩ := gaussian_tail_bound hb ht0 ht N
  have hsF : Summable F := (summable_nat_add_iff (N+1)).mp hs
  have hsplit := hsF.sum_add_tsum_nat_add (N+1)
  have hread : (rawGaussian (fun n => (b n:ℂ)) t).re=∑' n,F n := by
    have he : rawGaussian (fun n => (b n:ℂ)) t =
        ((∑' n : ℕ+, F n:ℝ):ℂ) := by
      simp [rawGaussian,gaussianMonomial,F,Complex.ofReal_tsum,Complex.ofReal_mul]
    rw [he,Complex.ofReal_re,tsum_pnat_eq_tsum_of_eq_zero hzero]
  rw [hread,←hsplit]
  change finiteGaussian b t N + (∑' k,F (k+(N+1)))≤_
  exact add_le_add (le_refl _) (signed_gaussian_tail_upper hb hb' ht0 ht N)

theorem logGaussian_signed_finite_window {b : ℕ → ℝ} {B U V u : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ)) (hb' : ∀ n, b n≤1)
    (hu : U≤u) (hv : u≤V) (N : ℕ) :
    logGaussian b u≤
      Real.exp (-u/2)*finiteGaussian b (Real.exp (-u)) N+
      Real.exp (-U/2)*signedGaussianTailBudget N (Real.exp (-V)) := by
  have ht : Real.exp (-V)≤Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hv)
  have he := rawGaussian_signed_finite_upper hb0 hb hb' (Real.exp_pos (-V)) ht N
  have hT := signedGaussianTailBudget_nonneg N (Real.exp_pos (-V))
  have hscale : Real.exp (-u/2)≤Real.exp (-U/2) := Real.exp_le_exp.mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_right he (Real.exp_pos (-u/2)).le
  have h2 := mul_le_mul_of_nonneg_right hscale hT
  unfold logGaussian
  nlinarith only [h1,h2]

end
end ERH.ExternalResearch

namespace FieldTarget
open NumberField ERH.ExternalResearch
open scoped BigOperators
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- The actual all-field reading, with a degree-independent signed tail. -/
theorem allFieldGaussian_signed_window {U V u : ℝ}
    (hu : U≤u) (hv : u≤V) (N : ℕ) :
    logGaussian (allFieldGaussianCoeff K) u≤
      Real.exp (-u/2)*finiteGaussian (allFieldGaussianCoeff K) (Real.exp (-u)) N+
      Real.exp (-U/2)*signedGaussianTailBudget N (Real.exp (-V)) := by
  apply logGaussian_signed_finite_window (B := (Module.finrank ℚ K:ℝ)+1)
    (allFieldGaussianCoeff_zero K) _ (allFieldGaussianCoeff_le_one K) hu hv N
  intro n
  simpa only [Complex.norm_real,Real.norm_eq_abs] using allFieldGaussianCoeff_bound K n

/-- Consume a signed prefix envelope directly, with no absolute-value
replacement of the finite arithmetic reading. -/
theorem allFieldGaussian_signed_window_of_prefix {U V u : ℝ}
    (hu : U≤u) (hv : u≤V) (N : ℕ) (A : ℕ → ℝ)
    (hA : ∀ n≤N, signedPrefix (allFieldGaussianCoeff K) n≤A n) :
    logGaussian (allFieldGaussianCoeff K) u≤
      Real.exp (-u/2)*(A N*gaussianIndexWeight (Real.exp (-u)) N+
        ∑ n ∈ Finset.range N, A n*(gaussianIndexWeight (Real.exp (-u)) n-
          gaussianIndexWeight (Real.exp (-u)) (n+1)))+
      Real.exp (-U/2)*signedGaussianTailBudget N (Real.exp (-V)) := by
  have h := gaussian_finite_prefix_le (Real.exp_pos (-u)).le N hA
  have h' : finiteGaussian (allFieldGaussianCoeff K) (Real.exp (-u)) N≤
      A N*gaussianIndexWeight (Real.exp (-u)) N+
        ∑ n ∈ Finset.range N, A n*(gaussianIndexWeight (Real.exp (-u)) n-
          gaussianIndexWeight (Real.exp (-u)) (n+1)) := by
    simpa only [finiteGaussian,gaussianIndexWeight] using h
  exact (allFieldGaussian_signed_window K hu hv N).trans
    (add_le_add (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le) (le_refl _))

end
end FieldTarget

#print axioms ERH.ExternalResearch.signedGaussianTailRate_pos
#print axioms ERH.ExternalResearch.signedGaussianTailBudget_nonneg
#print axioms ERH.ExternalResearch.signed_gaussian_tail_atom
#print axioms ERH.ExternalResearch.signed_gaussian_tail_upper
#print axioms ERH.ExternalResearch.rawGaussian_signed_finite_upper
#print axioms ERH.ExternalResearch.logGaussian_signed_finite_window
#print axioms FieldTarget.allFieldGaussian_signed_window
#print axioms FieldTarget.allFieldGaussian_signed_window_of_prefix
