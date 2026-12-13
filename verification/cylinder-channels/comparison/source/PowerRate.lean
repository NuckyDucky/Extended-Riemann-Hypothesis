import PowerInput

/-! The radical of each powered difference has the full exponential rate
of the larger base. The limit fixes both bases before the exponent varies. -/

namespace FieldTarget.PowerRadical
open OAI.NumberTheory.ABC Filter PrimeHorn PrimePairs
open scoped Topology

theorem radical_positive (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_rate_le {A B k : ℕ} (hne : A ≠ B^2) (hk : 0 < k) :
    Real.log (radical (difference A B k)) / (k:ℝ) ≤ Real.log (max A (B^2) : ℕ) := by
  have hxy : A^k ≠ B^(2*k) := by
    rw [pow_mul]
    exact fun h => hne (Nat.pow_left_injective hk.ne' h)
  have hd : 0 < difference A B k := by unfold difference; omega
  have he : max (A^k) (B^(2*k)) = (max A (B^2))^k := by
    rw [pow_mul]
    exact (monotone_nat_of_le_succ (fun n => Nat.pow_le_pow_left (Nat.le_succ n) k)).map_max.symm
  have hle : radical (difference A B k) ≤ (max A (B^2))^k :=
    (radical_le hd).trans ((Nat.sub_le _ _).trans_eq he)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (radical_positive _)) (Nat.cast_le.mpr hle)
  rw [Nat.cast_pow, Real.log_pow, mul_comm] at hlog
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mpr hlog

theorem powered_rate {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hc : A.Coprime B) (hne : A ≠ B^2) :
    Tendsto (fun k : ℕ => Real.log (radical (difference A B k)) / (k:ℝ))
      atTop (𝓝 (Real.log (max A (B^2) : ℕ))) := by
  let M := max A (B^2)
  let L := Real.log (M : ℝ)
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (hA.trans_le (le_max_left _ _))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    change l < L at hl
    have hcont : ContinuousAt (fun e : ℝ => (1+e)*l) 0 := by fun_prop
    have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), (1+e)*l < L :=
      (hcont.eventually (eventually_lt_nhds (by simpa using hl :
        (fun e : ℝ => (1+e)*l) 0 < L))).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
    obtain ⟨ε,hε,he⟩ := (hpos.and hsmall).exists
    obtain ⟨K,hK,hbound⟩ := powered_bound abc_input ε hε
    let C := Real.log K + (1+ε)*Real.log ((A:ℝ)*B)
    have hgap : 0 < L-(1+ε)*l := sub_pos.mpr he
    filter_upwards [eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (C / (L-(1+ε)*l)))] with k hk hlarge
    have hcut : C < (k:ℝ)*(L-(1+ε)*l) := (div_lt_iff₀ hgap).mp hlarge
    let r := radical (difference A B k)
    have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (radical_positive _)
    have hb : (M:ℝ)^k ≤ K * ((A:ℝ)*B*r)^(1+ε) := hbound A B k hA hB hc hk hne
    have hlog := Real.log_le_log (by positivity) hb
    rw [Real.log_pow, Real.log_mul hK.ne' (by positivity), Real.log_rpow (by positivity),
      Real.log_mul (by positivity) hr.ne'] at hlog
    change l < Real.log (r:ℝ) / (k:ℝ)
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mpr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+ε by positivity)
    dsimp only [C,L] at hcut
    linarith only [hlog,hcut]
  · intro u hu
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    exact (radical_rate_le hne hk).trans_lt hu

/-- The only equal-base case for positive coprime inputs is the empty
product pair. The project's radical of zero is the empty product 1. -/
theorem powered_rate_coprime {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hc : A.Coprime B) :
    Tendsto (fun k : ℕ => Real.log (radical (difference A B k)) / (k:ℝ))
      atTop (𝓝 (Real.log (max A (B^2) : ℕ))) := by
  by_cases hne : A = B^2
  · subst A
    have hd : B ∣ B^2 := dvd_pow_self B (by decide : 2 ≠ 0)
    have he : B = 1 := by
      change Nat.gcd (B^2) B = 1 at hc
      rwa [Nat.gcd_eq_right hd] at hc
    subst B
    simp [difference, radical]
  exact powered_rate hA hB hc hne

theorem cylinder_rate (m : ℕ) :
    Tendsto (fun k : ℕ =>
      Real.log (radical (difference (turnProduct m) (splitProduct m) k)) / (k:ℝ))
      atTop (𝓝 (Real.log (max (turnProduct m) ((splitProduct m)^2) : ℕ))) := by
  obtain ⟨ha,hb,hc⟩ := cylinder_products m
  exact powered_rate_coprime ha hb hc

theorem log_ratio_abs {A B : ℕ} (ha : 0 < A) (hb : 0 < B) :
    |Real.log ((A:ℝ) / (B:ℝ)^2)| =
      2 * Real.log (max A (B^2) : ℕ) - Real.log ((A:ℝ)*(B:ℝ)^2) := by
  have hA : 0 < (A:ℝ) := Nat.cast_pos.mpr ha
  have hB : 0 < (B:ℝ)^2 := by positivity
  rw [Real.log_div hA.ne' hB.ne', Real.log_mul hA.ne' hB.ne']
  rcases le_total A (B^2) with h|h
  · have hl := Real.log_le_log hA (by exact_mod_cast h : (A:ℝ) ≤ (B:ℝ)^2)
    rw [max_eq_right h, Nat.cast_pow, abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · have hl := Real.log_le_log hB (by exact_mod_cast h : (B:ℝ)^2 ≤ A)
    rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr hl)]
    ring

/-- Recover the absolute score in a fixed shell from the radical rate
and the product of the bases. The sign is not encoded by the maximum. -/
theorem cylinder_abs_score_rate (P : PlaceChoices) (m : ℕ) :
    Tendsto (fun k : ℕ =>
      8 * (2 * (Real.log (radical (difference (turnProduct m) (splitProduct m) k)) / (k:ℝ)) -
        Real.log ((turnProduct m:ℝ)*(splitProduct m:ℝ)^2)))
      atTop (𝓝 |score (restrictedMark P) m|) := by
  obtain ⟨ha,hb,_⟩ := cylinder_products m
  have he := congrArg (fun x : ℝ => |x|) (score_log_ratio P m)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<8), log_ratio_abs ha hb] at he
  rw [show |score (restrictedMark P) m| = 8 *
      (2 * Real.log (max (turnProduct m) ((splitProduct m)^2) : ℕ) -
       Real.log ((turnProduct m:ℝ)*(splitProduct m:ℝ)^2)) by linarith only [he]]
  exact (((cylinder_rate m).const_mul (2:ℝ)).sub_const _).const_mul 8

end FieldTarget.PowerRadical

#print axioms FieldTarget.PowerRadical.radical_positive
#print axioms FieldTarget.PowerRadical.radical_rate_le
#print axioms FieldTarget.PowerRadical.powered_rate
#print axioms FieldTarget.PowerRadical.powered_rate_coprime
#print axioms FieldTarget.PowerRadical.cylinder_rate
#print axioms FieldTarget.PowerRadical.log_ratio_abs
#print axioms FieldTarget.PowerRadical.cylinder_abs_score_rate
