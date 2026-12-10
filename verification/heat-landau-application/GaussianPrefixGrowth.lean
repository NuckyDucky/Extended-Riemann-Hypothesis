import GaussianOrderedPrefix
import GaussianFiniteWindow
import Discriminant23GaussianAreaTransfer

namespace ERH.ExternalResearch
open Finset Filter Complex MeasureTheory Set
open scoped BigOperators
noncomputable section

def SquareRootPrefixUpper (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C≥(0:ℝ),
    ∀ n : ℕ, signedPrefix b n≤C*(n:ℝ)^(1/2+ε)

def SquareRootDyadicUpper (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ε<1/2 → ∃ C≥(0:ℝ),
    ∀ n : ℕ, signedPrefix b n-signedPrefix b (n/2)≤C*(n:ℝ)^(1/2+ε)

theorem dyadic_to_prefix_upper {b : ℕ → ℝ} (hb0 : b 0=0)
    (h : SquareRootDyadicUpper b) : SquareRootPrefixUpper b := by
  intro ε hε hε'
  obtain ⟨C,hC,hW⟩ := h ε hε hε'
  let a : ℝ := 1/2+ε
  let q : ℝ := (1/2:ℝ)^a
  have ha : 0<a := by dsimp [a]; linarith
  have hq : q<1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let D := C/(1-q)
  have hD : 0≤D := div_nonneg hC (sub_nonneg.mpr hq.le)
  have hD_eq : D*(1-q)=C := div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  refine ⟨D,hD,?_⟩
  change ∀ n : ℕ, signedPrefix b n≤D*(n:ℝ)^a
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      simp [signedPrefix,hb0,Real.zero_rpow ha.ne']
    · have hlt : n/2<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hhalf : ((n/2:ℕ):ℝ)≤(n:ℝ)/2 := by
        have hh : (n/2)*2≤n := Nat.div_mul_le_self n 2
        have hr : ((n/2:ℕ):ℝ)*2≤n := by exact_mod_cast hh
        linarith
      have hp : ((n/2:ℕ):ℝ)^a≤(n:ℝ)^a*q := by
        calc
          _ ≤ ((n:ℝ)/2)^a := Real.rpow_le_rpow (by positivity) hhalf ha.le
          _ = _ := by
            rw [show (n:ℝ)/2=(n:ℝ)*(1/2) by ring,Real.mul_rpow (by positivity) (by norm_num)]
      have hR := mul_le_mul_of_nonneg_left hp hD
      have hI := ih (n/2) hlt
      have hS := hW n
      change signedPrefix b n-signedPrefix b (n/2) ≤ C*(n:ℝ)^a at hS
      nlinarith only [hI,hR,hS,congrArg (fun x : ℝ => x*(n:ℝ)^a) hD_eq]

def powerEnvelope (C a : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else C*(n:ℝ)^(a-1)

theorem powerEnvelope_zero (C a : ℝ) : powerEnvelope C a 0=0 := by
  simp [powerEnvelope]

theorem powerEnvelope_prefix {C a : ℝ} (hC : 0≤C) (ha : 0<a) (ha1 : a≤1) (N : ℕ) :
    C*(N:ℝ)^a≤ signedPrefix (powerEnvelope C a) N := by
  by_cases hN : N=0
  · subst N
    simp [signedPrefix,powerEnvelope,Real.zero_rpow ha.ne']
  have hNpos : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  unfold signedPrefix
  rw [Finset.sum_range_succ']
  simp only [powerEnvelope_zero,add_zero,zero_add]
  calc
    _ = (N:ℝ)*(C*(N:ℝ)^(a-1)) := by
      rw [Real.rpow_sub_one hNpos.ne']
      field_simp
    _ = ∑ _n ∈ range N, C*(N:ℝ)^(a-1) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      have hh : ((n+1:ℕ):ℝ)≤N := Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hn))
      rw [powerEnvelope,ite_eq_right (Nat.succ_ne_zero n)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hh (by linarith)) hC

theorem powerEnvelope_linear {C a : ℝ} (hC : 0≤C) (ha1 : a≤1) (n : ℕ) :
    |powerEnvelope C a n|≤C*(n:ℝ) := by
  by_cases hn : n=0
  · simp [powerEnvelope,hn]
  have h1 : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [powerEnvelope,ite_eq_right hn,abs_of_nonneg (by positivity)]
  have h := Real.rpow_le_rpow_of_exponent_le h1 (show a-1≤0 by linarith)
  rw [Real.rpow_zero] at h
  exact (mul_le_mul_of_nonneg_left h hC).trans (mul_le_mul_of_nonneg_left h1 hC)

theorem powerEnvelope_lseries {C a θ : ℝ} (hC : 0≤C) (hθ : a<θ) :
    LSeriesSummable (fun n => (powerEnvelope C a n:ℂ)) (θ:ℂ) := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := a) (by simpa using hθ)
  refine ⟨C,fun n hn => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,powerEnvelope,ite_eq_right hn,abs_of_nonneg (by positivity)]

private theorem raw_reading_sum {b : ℕ → ℝ} (hb0 : b 0=0) (t : ℝ) :
    (rawGaussian (fun n => (b n:ℂ)) t).re =
      ∑' n : ℕ, b n*gaussianIndexWeight t n := by
  let F := fun n : ℕ => b n*Real.exp (-Real.pi*((n:ℝ)*t)^2)
  have hzero : F 0=0 := by simp [F,hb0]
  have he : rawGaussian (fun n => (b n:ℂ)) t =
      ((∑' n : ℕ+, F n:ℝ):ℂ) := by
    simp [rawGaussian,gaussianMonomial,F,Complex.ofReal_tsum,Complex.ofReal_mul]
  rw [he,Complex.ofReal_re,tsum_pnat_eq_tsum_of_eq_zero hzero]
  rfl

theorem prefix_dominance_gaussian {b c : ℕ → ℝ} {B C : ℝ}
    (hb0 : b 0=0) (hc0 : c 0=0)
    (hb : ∀ n, |b n|≤B*(n:ℝ)) (hc : ∀ n, |c n|≤C*(n:ℝ))
    (hP : ∀ n, signedPrefix b n≤ signedPrefix c n) (u : ℝ) :
    logGaussian b u≤logGaussian c u := by
  let t := Real.exp (-u)
  have ht : 0<t := Real.exp_pos _
  let f := fun n : ℕ => b n*gaussianIndexWeight t n
  let g := fun n : ℕ => c n*gaussianIndexWeight t n
  have hf : Summable f := (summable_nat_add_iff 1).mp
    ((gaussian_tail_bound hb ht le_rfl 0).1)
  have hg : Summable g := (summable_nat_add_iff 1).mp
    ((gaussian_tail_bound hc ht le_rfl 0).1)
  have hsum (N : ℕ) : (∑ n ∈ range N,f n)≤∑ n ∈ range N,g n := by
    cases N with
    | zero => simp
    | succ N =>
      have h := gaussian_finite_prefix_le (b := b) (A := signedPrefix c)
        (t := t) ht.le N (fun n _ => hP n)
      rw [← gaussian_finite_prefix_identity c t N] at h
      exact h
  have h := le_of_tendsto_of_tendsto hf.hasSum.tendsto_sum_nat
    hg.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hsum)
  unfold logGaussian
  rw [raw_reading_sum hb0,raw_reading_sum hc0]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

def SubexponentialUpper (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C≥(0:ℝ), ∀ u≥(0:ℝ), logGaussian b u≤C*Real.exp (ε*u)

theorem gaussian_subexp_of_prefix_upper {b : ℕ → ℝ} {B : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ)) (hP : SquareRootPrefixUpper b) :
    SubexponentialUpper b := by
  intro ε hε
  let e := min (ε/3) (1/8:ℝ)
  have he : 0<e := lt_min (by linarith) (by norm_num)
  have he' : e<1/2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C,hC,h⟩ := hP e he he'
  let a : ℝ := 1/2+e
  let θ : ℝ := 1/2+2*e
  let c := powerEnvelope C a
  have ha : 0<a := by dsimp [a]; linarith
  have ha1 : a≤1 := by dsimp [a]; linarith
  have hθ0 : 0≤θ := by dsimp [θ]; linarith
  have hθ2 : θ≤2 := by dsimp [θ]; linarith
  have hθ : a<θ := by dsimp [a,θ]; linarith
  have hs := powerEnvelope_lseries hC hθ
  refine ⟨gaussianLSeriesMass (fun n => (c n:ℂ)) θ,
    gaussianLSeriesMass_nonneg _ _,fun u hu => ?_⟩
  have hd := prefix_dominance_gaussian hb0 (powerEnvelope_zero C a) hb
    (powerEnvelope_linear hC ha1) (fun n => (h n).trans (powerEnvelope_prefix hC ha ha1 n)) u
  have hM := logGaussian_absMass hθ0 hθ2 hs u
  have hr : (θ-1/2)*u≤ε*u := by
    apply mul_le_mul_of_nonneg_right _ hu
    dsimp [θ,e]
    linarith [min_le_left (ε/3) (1/8:ℝ)]
  exact hd.trans ((le_abs_self _).trans (hM.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (gaussianLSeriesMass_nonneg _ _))))

theorem gaussian_area_of_subexp_upper {b : ℕ → ℝ}
    (hb : LSeriesSummable (fun n => (b n:ℂ)) 2)
    (h : SubexponentialUpper b) : GaussianAreaBudget b := by
  have he : ∀ ε : ℝ, 0<ε → ∃ C≥(0:ℝ), ∀ u≥(0:ℝ),
      max (logGaussian b u) 0 ≤ max ((fun _ : ℝ => 0) u) 0+C*Real.exp (ε*u) := by
    intro ε hε
    obtain ⟨C,hC,hU⟩ := h ε hε
    refine ⟨C,hC,fun u hu => ?_⟩
    simp only [max_self,zero_add]
    exact max_le (hU u hu) (by positivity)
  have hg (a d : ℝ) : IntegrableOn (fun _ : ℝ => max (0:ℝ) 0) (Icc a d) :=
    continuous_const.integrableOn_Icc
  have hzero : ∀ κ : ℝ, 0<κ → κ<1/2 → ∃ δ>0, ∀ t : ℝ,
      ∃ U≥t, 0≤U ∧ (∫ u in Icc U ((1+δ)*U), max ((fun _ : ℝ => 0) u) 0)≤Real.exp (κ*U) := by
    intro κ _ _
    refine ⟨1,by norm_num,fun t => ⟨max t 0,le_max_left _ _,le_max_right _ _,?_⟩⟩
    simp
    positivity
  have hA := CylinderSmoothing.cofinal_area_transfer (logGaussian b) (fun _ => 0)
    (logGaussian_positive_integrable hb) hg he hzero
  intro κ hk hk'
  obtain ⟨δ,hδ,hU⟩ := hA κ hk hk'
  refine ⟨δ,hδ,fun t => ?_⟩
  obtain ⟨U,hUt,_,hW⟩ := hU t
  exact ⟨U,hUt,by simpa [DyadicPrimeWindow.windowPositiveArea] using hW⟩

theorem gaussian_area_of_dyadic_upper {b : ℕ → ℝ} {B : ℝ}
    (hb0 : b 0=0) (hb : ∀ n, |b n|≤B*(n:ℝ))
    (hs : LSeriesSummable (fun n => (b n:ℂ)) 2) (h : SquareRootDyadicUpper b) :
    GaussianAreaBudget b :=
  gaussian_area_of_subexp_upper hs
    (gaussian_subexp_of_prefix_upper hb0 hb (dyadic_to_prefix_upper hb0 h))

end
end ERH.ExternalResearch

#print axioms ERH.ExternalResearch.dyadic_to_prefix_upper
#print axioms ERH.ExternalResearch.powerEnvelope_zero
#print axioms ERH.ExternalResearch.powerEnvelope_prefix
#print axioms ERH.ExternalResearch.powerEnvelope_linear
#print axioms ERH.ExternalResearch.powerEnvelope_lseries
#print axioms ERH.ExternalResearch.prefix_dominance_gaussian
#print axioms ERH.ExternalResearch.gaussian_subexp_of_prefix_upper
#print axioms ERH.ExternalResearch.gaussian_area_of_subexp_upper
#print axioms ERH.ExternalResearch.gaussian_area_of_dyadic_upper
