import OddUnordered

/-!
# Recovery along prefixes of any complete enumeration

A finite prefix may stop in the middle of a conjugate pair. The
conclusion holds for every complete enumeration with one fixed
multiplier. The convergence rate can depend on the enumeration.
-/
namespace SuperZeta.Moments
open UnitSpectrum Filter Topology Finset
noncomputable section

def oneSum (w : ℕ → ℂ) (N : ℕ) : ℂ := ∑ j ∈ range N, (w j)⁻¹
def twoSum (w : ℕ → ℂ) (N : ℕ) : ℂ := ∑ j ∈ range N, (w j)⁻¹^2

theorem decode_continuous : Continuous decode := by
  have hp (r : ℝ) : 0 < 3 + Real.sqrt (3/2 * (5-r)) := by positivity
  have hd (r : ℝ) : 0 < 2 - (3 + Real.sqrt (3/2 * (5-r)))⁻¹ := by
    have h := (inv_lt_comm₀ (hp r) (by norm_num : (0:ℝ) < 2)).mpr
      (show 2⁻¹ < 3 + Real.sqrt (3/2 * (5-r)) by linarith [Real.sqrt_nonneg (3/2 * (5-r))])
    exact sub_pos.mpr h
  unfold decode
  exact Continuous.inv₀ (by fun_prop (disch:=intro r; exact (hp r).ne'))
    (fun r => (Real.sqrt_pos.2 (hd r)).ne')

theorem shuffled_limit {w : ℕ → ℂ} {c : ℂ} (h : Observations w c) :
    Tendsto (fun N => readRoot (oneSum w N) (twoSum w N)) atTop (𝓝 dottie) ∧
    Tendsto (fun N => readScale (oneSum w N) (twoSum w N)) atTop (𝓝 c) := by
  have ha : Tendsto (oneSum w) atTop (𝓝 ((first:ℂ)/c)) :=
    (measured h).1.tendsto_sum_nat
  have hb : Tendsto (twoSum w) atTop (𝓝 ((second:ℂ)/c^2)) :=
    (measured h).2.tendsto_sum_nat
  have hn := div_ne_zero (Complex.ofReal_ne_zero.mpr first_range.1.ne') h.1
  have ht := decode_continuous.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp (hb.div (ha.pow 2) (pow_ne_zero 2 hn)))
  change Tendsto (fun N => readRoot (oneSum w N) (twoSum w N)) atTop
    (𝓝 (readRoot (first/c) (second/c^2))) at ht
  have hd : (readRoot (first/c) (second/c^2):ℂ) ≠ 0 := by
    rw [(read_exact h.1).1]
    exact Complex.ofReal_ne_zero.mpr dottie_spec.1.1.ne'
  constructor
  · rw [(read_exact h.1).1] at ht
    exact ht
  · have hm := (((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).pow 2).inv₀
      (pow_ne_zero 2 hd)).const_sub (2:ℂ)
    have hu := hm.div ha hn
    change Tendsto (fun N => readScale (oneSum w N) (twoSum w N)) atTop
      (𝓝 (readScale (first/c) (second/c^2))) at hu
    rw [(read_exact h.1).2] at hu
    exact hu

theorem unique_scale {w : ℕ → ℂ} {c d : ℂ}
    (hc : Observations w c) (hd : Observations w d) : c = d :=
  (unordered_recovery hc).2.symm.trans (unordered_recovery hd).2

end
end SuperZeta.Moments
#print axioms SuperZeta.Moments.decode_continuous
#print axioms SuperZeta.Moments.shuffled_limit
#print axioms SuperZeta.Moments.unique_scale
