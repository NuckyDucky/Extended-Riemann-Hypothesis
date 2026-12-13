import GaussianCutoff

namespace ERH.ExternalResearch
open Complex MeasureTheory Set Finset Filter
open scoped BigOperators
noncomputable section

def finiteGaussian (b : ℕ → ℝ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range (N+1), b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)

/-- a = (N+1)*t0^2/2. It depends only on the cutoff and the smallest
inverse scale in the chosen window. -/
def gaussianTailRate (N : ℕ) (t0 : ℝ) : ℝ :=
  ((N+1:ℕ):ℝ)*t0^2/2

def gaussianTailBudget (B : ℝ) (N : ℕ) (t0 : ℝ) : ℝ :=
  let a := gaussianTailRate N t0
  (B/a)*Real.exp (-a*((N+1:ℕ):ℝ))/(1-Real.exp (-a))

theorem gaussianTailRate_pos (N : ℕ) {t0 : ℝ} (ht0 : 0<t0) :
    0<gaussianTailRate N t0 := by
  unfold gaussianTailRate
  positivity

theorem gaussianTailBudget_nonneg {B t0 : ℝ} (hB : 0≤B) (ht0 : 0<t0) (N : ℕ) :
    0≤gaussianTailBudget B N t0 := by
  have ha := gaussianTailRate_pos N ht0
  have hq : Real.exp (-gaussianTailRate N t0)<1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  unfold gaussianTailBudget
  exact div_nonneg (mul_nonneg (div_nonneg hB ha.le) (Real.exp_pos _).le)
    (sub_pos.mpr hq).le

theorem gaussian_tail_atom_bound {b : ℕ → ℝ} {B t0 t : ℝ}
    (hb : ∀ n, |b n|≤B*(n:ℝ)) (ht0 : 0<t0) (ht : t0≤t)
    (N k : ℕ) :
    |b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2)| ≤
      ((B/gaussianTailRate N t0)*Real.exp (-gaussianTailRate N t0*((N+1:ℕ):ℝ)))*
        (Real.exp (-gaussianTailRate N t0))^k := by
  let a := gaussianTailRate N t0
  let n := k+(N+1)
  have ha : 0<a := gaussianTailRate_pos N ht0
  have hn : (0:ℝ)≤n := Nat.cast_nonneg n
  have hnR : ((N+1:ℕ):ℝ)≤n := by
    exact_mod_cast (Nat.le_add_left (N+1) k)
  have ht' : 0<t := ht0.trans_le ht
  have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  have hscale : ((n:ℝ)*t0)^2 ≤ ((n:ℝ)*t)^2 := by
    apply pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht hn) 2
  have hnscale : ((N+1:ℕ):ℝ)*(n:ℝ)*t0^2 ≤ ((n:ℝ)*t0)^2 := by
    have hh := mul_le_mul_of_nonneg_right hnR (mul_nonneg hn (sq_nonneg t0))
    nlinarith only [hh]
  have htwice : 2*a*(n:ℝ)≤Real.pi*((n:ℝ)*t)^2 := by
    have h := mul_le_mul_of_nonneg_right hπ (sq_nonneg ((n:ℝ)*t))
    dsimp [a,gaussianTailRate]
    nlinarith only [h,hscale,hnscale]
  have hnexp : (n:ℝ)≤Real.exp (a*(n:ℝ))/a := by
    apply (le_div_iff₀ ha).mpr
    linarith [Real.add_one_le_exp (a*(n:ℝ))]
  have hB : 0≤B := by
    have h := hb 1
    norm_num at h
    exact (abs_nonneg _).trans h
  change |b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)|≤_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ B*(n:ℝ)*Real.exp (-Real.pi*((n:ℝ)*t)^2) :=
      mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
    _ ≤ B*(n:ℝ)*Real.exp (-(2*a*(n:ℝ))) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg htwice)) (by positivity)
    _ ≤ B*(Real.exp (a*(n:ℝ))/a)*Real.exp (-(2*a*(n:ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnexp hB) (Real.exp_pos _).le
    _ = (B/a)*Real.exp (-a*(n:ℝ)) := by
      rw [show B*(Real.exp (a*(n:ℝ))/a)*Real.exp (-(2*a*(n:ℝ))) =
        (B/a)*(Real.exp (a*(n:ℝ))*Real.exp (-(2*a*(n:ℝ)))) by ring,←Real.exp_add]
      congr 2
      ring
    _ = _ := by
      have he : -a*(n:ℝ)= -a*((N+1:ℕ):ℝ)+(k:ℝ)*(-a) := by
        dsimp [n]
        push_cast
        ring
      rw [he,Real.exp_add,Real.exp_nat_mul]
      ring

theorem gaussian_tail_bound {b : ℕ → ℝ} {B t0 t : ℝ}
    (hb : ∀ n, |b n|≤B*(n:ℝ)) (ht0 : 0<t0) (ht : t0≤t) (N : ℕ) :
    Summable (fun k : ℕ => b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2)) ∧
      |∑' k : ℕ, b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2)| ≤
        gaussianTailBudget B N t0 := by
  let a := gaussianTailRate N t0
  let q := Real.exp (-a)
  let M := (B/a)*Real.exp (-a*((N+1:ℕ):ℝ))
  let F := fun k : ℕ => b (k+(N+1))*Real.exp (-Real.pi*(((k+(N+1):ℕ):ℝ)*t)^2)
  have hq : 0≤q := (Real.exp_pos _).le
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (gaussianTailRate_pos N ht0))
  have hg : Summable (fun k : ℕ => M*q^k) := (summable_geometric_of_lt_one hq hq1).mul_left M
  have hterm : ∀ k, ‖F k‖≤M*q^k := fun k => by
    simpa only [Real.norm_eq_abs,F,M,q,a] using gaussian_tail_atom_bound hb ht0 ht N k
  have hs : Summable F := Summable.of_norm_bounded hg hterm
  refine ⟨hs,?_⟩
  change |∑' k,F k|≤_
  rw [←Real.norm_eq_abs]
  calc
    _ ≤ ∑' k,‖F k‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k,M*q^k := hs.norm.tsum_le_tsum hterm hg
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
      simp only [gaussianTailBudget,M,q,a,div_eq_mul_inv]

/-- The exact full reading differs from a finite prefix by a degree-controlled
tail. There is no assumption on the signs or distribution of omitted primes. -/
theorem rawGaussian_finite_error {b : ℕ → ℝ} {B t0 t : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ))
    (ht0 : 0<t0) (ht : t0≤t) (N : ℕ) :
    |(rawGaussian (fun n => (b n:ℂ)) t).re-finiteGaussian b t N|≤gaussianTailBudget B N t0 := by
  let F := fun n : ℕ => b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)
  have hzero : F 0=0 := by simp [F,hb0]
  obtain ⟨hs,hbound⟩ := gaussian_tail_bound hb ht0 ht N
  have hsF : Summable F := (summable_nat_add_iff (N+1)).mp hs
  have hsplit := hsF.sum_add_tsum_nat_add (N+1)
  have hread : (rawGaussian (fun n => (b n:ℂ)) t).re=∑' n,F n := by
    have he : rawGaussian (fun n => (b n:ℂ)) t =
        ((∑' n : ℕ+, F n:ℝ):ℂ) := by
      simp [rawGaussian,gaussianMonomial,F,Complex.ofReal_tsum,Complex.ofReal_mul]
    rw [he,Complex.ofReal_re,tsum_pnat_eq_tsum_of_eq_zero hzero]
  rw [hread,←hsplit]
  change |finiteGaussian b t N + (∑' k,F (k+(N+1)))-finiteGaussian b t N|≤_
  rw [add_sub_cancel_left]
  exact hbound

theorem logGaussian_finite_window_bound {b : ℕ → ℝ} {B U V u : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ)) (hB : 0≤B)
    (hu : U≤u) (hv : u≤V) (N : ℕ) :
    logGaussian b u ≤
      Real.exp (-u/2)*finiteGaussian b (Real.exp (-u)) N+
      Real.exp (-U/2)*gaussianTailBudget B N (Real.exp (-V)) := by
  have ht : Real.exp (-V)≤Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hv)
  have he := rawGaussian_finite_error hb0 hb (Real.exp_pos (-V)) ht N
  have he' := (le_abs_self _).trans he
  have hT := gaussianTailBudget_nonneg hB (Real.exp_pos (-V)) N
  have hscale : Real.exp (-u/2)≤Real.exp (-U/2) := Real.exp_le_exp.mpr (by linarith)
  have h1 := mul_le_mul_of_nonneg_right he' (Real.exp_pos (-u/2)).le
  have h2 := mul_le_mul_of_nonneg_right hscale hT
  unfold logGaussian
  nlinarith only [h1,h2]

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.gaussianTailRate_pos
#print axioms ERH.ExternalResearch.gaussianTailBudget_nonneg
#print axioms ERH.ExternalResearch.gaussian_tail_atom_bound
#print axioms ERH.ExternalResearch.gaussian_tail_bound
#print axioms ERH.ExternalResearch.rawGaussian_finite_error
#print axioms ERH.ExternalResearch.logGaussian_finite_window_bound
