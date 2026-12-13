import OddRootOnly

/-!
# Recovering the real Dottie root from ordered nonreal data

The estimator and its error use only positive level numbers and the two
coordinates of each supplied point. The hypothesis on those points
specifies their order and fixes the scale of the input data.
-/
namespace SuperZeta.RelativeSeries
open UnitSpectrum RootBounds QuartetRadius Real Finset Filter Topology
noncomputable section

private theorem log_over {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun N : ℕ => log (c*(N:ℝ))^k / (N:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => c*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h := (tendsto_pow_log_div_mul_add_atTop c⁻¹ 0 k (by positivity)).comp ht
  refine h.congr (fun N => ?_)
  simp only [Function.comp_apply,add_zero,inv_mul_cancel_left₀ hc.ne']

theorem mass_limit :
    Tendsto bandMass atTop (𝓝 (2*log 2/π)) := by
  refine dyadic_mass.congr (fun N => ?_)
  rw [bandMass,sum_Ico_eq_sub _ (by omega),rawPrefix,rawPrefix]
  ring

theorem rootTail_zero : Tendsto rootTail atTop (𝓝 0) := by
  have h₀ := log_over (by norm_num : (0:ℝ) < 21) 0
  have h₁ := log_over (by norm_num : (0:ℝ) < 21) 1
  have h₂ := log_over (by norm_num : (0:ℝ) < 21) 2
  have h₃ := log_over (by norm_num : (0:ℝ) < 42) 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := (((h₂.add (h₁.const_mul 2)).add (h₀.const_mul 2)).div_const 9).add
    ((h₃.div_const 18).div mass_limit (by positivity))
  simp only [mul_zero,add_zero,zero_div] at h
  refine h.congr (fun N => ?_)
  simp only [Pi.div_apply,rootTail,logHeight]
  ring

theorem fromRoots_limit : Tendsto fromRoots atTop (𝓝 dottie) := by
  have h : Tendsto (fun N => log (fromRoots N/dottie)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rootTail_zero
      ((eventually_ge_atTop 4).mono (fun _ hN => (fromRoots_log hN).1))
      ((eventually_ge_atTop 4).mono (fun _ hN => (fromRoots_log hN).2))
  have he := (Real.continuous_exp.continuousAt.tendsto.comp h).mul_const dottie
  rw [exp_zero,one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with N hN
  have hd := dottie_spec.1.1
  have hp := hd.trans_le (fromRoots_bounds hN).2
  simp only [Function.comp_apply,exp_log (div_pos hp hd),div_mul_cancel₀ _ hd.ne']

def sampleMass (X T : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico N (2*N), 2 * (X n / ((X n)^2 + (T n)^2))

def fromData (X T : ℕ → ℝ) (N : ℕ) : ℝ :=
  let q := sampleMass X T N / bandWeight N
  ∏ n ∈ range N, (((n:ℝ)+1)/q)^2 / ((X n)^2 + (T n)^2)

def dataError (X T : ℕ → ℝ) (N : ℕ) : ℝ :=
  (logHeight N^2 + 2*logHeight N + 2)/(9*(N:ℝ)) +
    log (42*(N:ℝ))^2 / (18*(N:ℝ)*sampleMass X T N)

def OrderedData (X T : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < T n ∧ level (T n) = 2*π*((n:ℝ)+1) ∧ X n = x (T n)

theorem actual_data : OrderedData (x ∘ levelHeight) levelHeight :=
  fun n => ⟨(levelHeight_spec n).1,(levelHeight_spec n).2,rfl⟩

theorem data_unique {X T : ℕ → ℝ} (h : OrderedData X T) :
    T = levelHeight ∧ X = x ∘ levelHeight := by
  have he : T = levelHeight := by
    ext n
    apply (existsUnique_level (n+1) (Nat.succ_pos n)).unique
    · simpa only [Nat.cast_add,Nat.cast_one] using And.intro (h n).1 (h n).2.1
    · simpa only [Nat.cast_add,Nat.cast_one] using levelHeight_spec n
  exact ⟨he,by rw [← he]; exact funext fun n => (h n).2.2⟩

def RootRecovery : Prop :=
  ∀ X T : ℕ → ℝ, OrderedData X T →
    Tendsto (fromData X T) atTop (𝓝 dottie) ∧
    Tendsto (dataError X T) atTop (𝓝 0) ∧
    ∀ N : ℕ, 4 ≤ N → fromData X T N / exp (dataError X T N) ≤ dottie ∧
      dottie ≤ fromData X T N

theorem root_recovery : RootRecovery := by
  intro X T h
  obtain ⟨rfl,rfl⟩ := data_unique h
  exact ⟨fromRoots_limit,rootTail_zero,fun _ hN => fromRoots_bounds hN⟩

end
end SuperZeta.RelativeSeries
#print axioms SuperZeta.RelativeSeries.mass_limit
#print axioms SuperZeta.RelativeSeries.rootTail_zero
#print axioms SuperZeta.RelativeSeries.fromRoots_limit
#print axioms SuperZeta.RelativeSeries.actual_data
#print axioms SuperZeta.RelativeSeries.data_unique
#print axioms SuperZeta.RelativeSeries.root_recovery
