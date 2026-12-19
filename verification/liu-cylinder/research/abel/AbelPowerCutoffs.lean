import AbelCubeMesh
import Mathlib.Tactic.IntervalCases

/-!
# Direct cubic and quartic cutoffs for the compact field test

I interpolate the prime window in the reciprocal cutoff. Only primes crossing
a corner of their weight can contribute to the error of this interpolation.
-/
noncomputable section
namespace FieldTarget.Abel
open ArtinPrimitiveRootsConjecture ArithmeticFunction Filter Asymptotics Finset
open private prime_extend from AbelSquareMesh
open private closed_zero crossing no_crossing crossing_card sum_by_size find_power from AbelCubeMesh

variable (K : Type*) [Field K] [NumberField K]

private lemma reciprocal_weights {a x b : ℝ} (ha : 0 < a) (hl : a ≤ x)
    (hu : x ≤ b) (hab : a < b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ s*a⁻¹+t*b⁻¹=x⁻¹ := by
  have hd := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  simp only [one_div] at hd
  refine ⟨(x⁻¹-b⁻¹)/(a⁻¹-b⁻¹), (a⁻¹-x⁻¹)/(a⁻¹-b⁻¹),
    div_nonneg (sub_nonneg.mpr (inv_anti₀ (ha.trans_le hl) hu)) hd.le,
    div_nonneg (sub_nonneg.mpr (inv_anti₀ ha hl)) hd.le, ?_, ?_⟩
  · rw [← add_div]
    exact (div_eq_one_iff_eq hd.ne').mpr (by ring)
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_iff hd.ne').mpr (by ring)

private lemma affine_segment {a b : ℝ} {p : ℕ} (hp : 1 ≤ p) (ha : 0 < a)
    (h₁ : (p:ℝ) ≤ a ∨ b < p) (h₂ : 2*(p:ℝ) ≤ a ∨ b < 2*p)
    (h₄ : 4*(p:ℝ) ≤ a ∨ b < 4*p) :
    ∃ c d : ℝ, ∀ y : ℝ, a ≤ y → y ≤ b → closedTent y p = c+d*y⁻¹ := by
  rcases h₁ with hp'|hp'
  · rcases h₂ with h'|h'
    · rcases h₄ with h''|h''
      · refine ⟨0,0,fun y hl hu => ?_⟩
        rw [closedTent_eq (ha.trans_le hl) hp (hp'.trans hl), tent,
          ite_eq_right (by linarith : ¬ y/2 < (p:ℝ)), ite_eq_right (by linarith : ¬ y/4 < (p:ℝ))]
        ring
      · refine ⟨-(1/(2*p)),2,fun y hl hu => ?_⟩
        rw [closedTent_eq (ha.trans_le hl) hp (hp'.trans hl), tent,
          ite_eq_right (by linarith : ¬ y/2 < (p:ℝ)), ite_eq_left (by linarith : y/4 < (p:ℝ))]
        ring
    · refine ⟨(p:ℝ)⁻¹,-1,fun y hl hu => ?_⟩
      rw [closedTent_eq (ha.trans_le hl) hp (hp'.trans hl), tent,
        ite_eq_left (by linarith : y/2 < (p:ℝ))]
      ring
  · refine ⟨0,0,fun y hl hu => ?_⟩
    rw [closed_zero (ha.trans_le hl) (hu.trans_lt hp')]
    ring

private def residual (a x b s t : ℝ) (p : ℕ) :=
  closedTent x p - (s*closedTent a p+t*closedTent b p)

private lemma residual_eq_zero {A B : ℕ} {x s t : ℝ} (ha : 0 < (A:ℝ))
    (hl : (A:ℝ) ≤ x) (hu : x ≤ (B:ℝ)) (hw : s+t=1)
    (hr : s*(A:ℝ)⁻¹+t*(B:ℝ)⁻¹=x⁻¹)
    {P : Finset ℕ} {p : ℕ} (hp : 1 ≤ p) (hpp : p ∈ P)
    (h : p ∉ crossing P A B) : residual A x B s t p = 0 := by
  obtain ⟨h₁,h₂,h₄⟩ := no_crossing hpp h
  obtain ⟨c,d,he⟩ := affine_segment hp ha h₁ h₂ h₄
  rw [residual, he x hl hu, he A le_rfl (hl.trans hu), he B (hl.trans hu) le_rfl, ← hr]
  linear_combination -c*hw

private lemma residual_le {a x b s t : ℝ} (ha : 0 < a) (hl : a ≤ x) (hu : x ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t=1) (p : ℕ) :
    |residual a x b s t p| ≤ 2*(b-a)/a^2 := by
  have hx := ha.trans_le hl
  have hb := hx.trans_le hu
  have he : residual a x b s t p =
      s*(closedTent x p-closedTent a p)+t*(closedTent x p-closedTent b p) := by
    unfold residual
    linear_combination -(closedTent x p)*hw
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, abs_sub_comm (closedTent x p)]
  calc
    _ ≤ s*(2*(a⁻¹-b⁻¹))+t*(2*(a⁻¹-b⁻¹)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left ((closedTent_gap ha hl p).trans ?_) hs)
        (mul_le_mul_of_nonneg_left ((closedTent_gap hx hu p).trans ?_) ht)
      · linarith [inv_anti₀ hx hu]
      · linarith [inv_anti₀ ha hl]
    _ = 2*(b-a)/(a*b) := by rw [← add_mul, hw]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (hl.trans hu) ha.le)

/-- A two-sided error estimate for the reciprocal chord of the centered prime tent. -/
theorem prime_chord {A B : ℕ} {x : ℝ} (ha : 1 ≤ A) (hab : A < B)
    (hl : (A:ℝ) ≤ x) (hu : x ≤ (B:ℝ)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ s*(A:ℝ)⁻¹+t*(B:ℝ)⁻¹=x⁻¹ ∧
      |primeShell K x - (s*primeShell K A+t*primeShell K B)| ≤
        6*(Module.finrank ℚ K:ℝ)*Real.log B*(((B:ℝ)-A)/A)^2 := by
  have ha' : (0:ℝ) < A := by exact_mod_cast (show 0 < A from ha)
  have hab' : (A:ℝ) < B := by exact_mod_cast hab
  obtain ⟨s,t,hs,ht,hw,hr⟩ := reciprocal_weights ha' hl hu hab'
  refine ⟨s,t,hs,ht,hw,hr,?_⟩
  let P := (Icc 1 B).filter Nat.Prime
  let g (p : ℕ) := numberFieldMangoldt K p * residual A x B s t p
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast ha.trans hab.le)
  have hgap := sub_nonneg.mpr hab'.le
  have he : primeShell K x - (s*primeShell K A+t*primeShell K B) = ∑ p ∈ P, g p := by
    rw [prime_extend K (ha'.trans_le hl) hu, prime_extend K ha' hab'.le,
      prime_extend K (ha'.trans hab') le_rfl, Nat.floor_natCast]
    unfold P g residual
    simp only [mul_sub, mul_add, mul_left_comm (numberFieldMangoldt K _) s,
      mul_left_comm (numberFieldMangoldt K _) t, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linear_combination (Real.log 2/2) * hw
  have hz : ∑ p ∈ P \ crossing P A B, g p = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    have h₀ := (mem_Icc.mp (mem_filter.mp h₁).1).1
    unfold g
    rw [residual_eq_zero ha' hl hu hw hr h₀ h₁ h₂, mul_zero]
  rw [he, ← sum_inter_add_sum_sdiff P (crossing P A B), hz, add_zero]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsize : ((P ∩ crossing P A B).card:ℝ) ≤ 3*((B:ℝ)-A) := by
    have h := (card_le_card (inter_subset_right (s₁ := P))).trans (crossing_card P A B)
    have h' : ((P ∩ crossing P A B).card:ℝ) ≤ ↑(3*(B-A):ℕ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_sub hab.le, Nat.cast_ofNat] at h'
  refine (sum_by_size _ _ (B := d*Real.log B*(2*((B:ℝ)-A)/(A:ℝ)^2))
    (by positivity) hsize ?_).trans_eq ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_inter.mp hp).1
    obtain ⟨hp₀,hpB⟩ := mem_Icc.mp h₁
    unfold g
    rw [abs_mul, abs_of_nonneg (coeff_bounds K p).1]
    refine mul_le_mul ((coeff_majorant K p).trans ?_) (residual_le ha' hl hu hs ht hw p)
      (abs_nonneg _) (by positivity)
    rw [vonMangoldt_apply_prime h₂]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (show 0 < p from hp₀)) (by exact_mod_cast hpB)) hd
  · unfold d
    ring

private lemma power_spacing {q : ℕ} (hq : 1 ≤ q) (hu : q ≤ 4)
    {j : ℝ} (hj : 1 ≤ j) :
    (j+1)^q ≤ 16*j^q ∧ ((j+1)^q-j^q)/j^q ≤ 15/j := by
  have hj₀ := zero_lt_one.trans_le hj
  constructor
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : j+1 ≤ 2*j) q).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu).trans (by norm_num)
  · rw [div_le_div_iff₀ (by positivity) hj₀]
    have h₁ : j ≤ j^2 := by nlinarith
    have h₂ : j^2 ≤ j^3 := pow_le_pow_right₀ hj (by decide)
    have h₃ : j^3 ≤ j^4 := pow_le_pow_right₀ hj (by decide)
    interval_cases q <;> linarith

private lemma gap_scaled {q j : ℕ} (hq : 1 ≤ q) (h4 : q ≤ 4) (hj : 1 ≤ j)
    {x : ℝ} (hu : x ≤ ↑((j+1)^q : ℕ)) :
    (((↑((j+1)^q:ℕ):ℝ)-↑(j^q:ℕ))/↑(j^q:ℕ))^2 * Real.sqrt x ≤ 900 := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ := zero_lt_one.trans_le hj'
  push_cast at hu ⊢
  obtain ⟨ha,hb⟩ := power_spacing hq h4 hj'
  have h₀ : (j:ℝ)^q ≤ ((j:ℝ)+1)^q := pow_le_pow_left₀ hj₀.le (by linarith) q
  have h₁ : Real.sqrt x ≤ 4*(j:ℝ)^2 := by
    have he : x ≤ (4*(j:ℝ)^2)^2 := by
      exact (hu.trans ha).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj' h4)
        (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  have hn := div_nonneg (sub_nonneg.mpr h₀) (by positivity : 0 ≤ (j:ℝ)^q)
  refine (mul_le_mul (pow_le_pow_left₀ hn hb 2) h₁ (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq ?_
  field_simp
  norm_num

private lemma scaled_rpow {x : ℝ} (hx : 0 < x) (a : ℝ) :
    x^((1/2 + a)-1)*Real.sqrt x = x^a := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (1/2 + a)-1+1/2 = a by ring]

private lemma power_interval {A B : ℕ} {x a C : ℝ}
    (ha : 0 < a) (hc : a ≤ 1/2) (hC : 0 ≤ C)
    (hA : 1 ≤ A) (hab : A < B) (hl : (A:ℝ) ≤ x) (hu : x ≤ (B:ℝ))
    (hwide : (B:ℝ) ≤ 16*A)
    (hg : (((B:ℝ)-A)/A)^2 * Real.sqrt x ≤ 900)
    (hlog : Real.log x ≤ x^a)
    (h₀ : |primeShell K A| ≤ C * (A:ℝ)^((1/2+a)-1))
    (h₁ : |primeShell K B| ≤ C * (B:ℝ)^((1/2+a)-1)) :
    |primeShell K x| ≤
      (4*C + 5400*(Module.finrank ℚ K:ℝ)*(Real.log 16+1)) * x^((1/2+a)-1) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hx₁ := hA'.trans hl
  have hx := zero_lt_one.trans_le hx₁
  have hb := hx.trans_le hu
  have hₐ := zero_lt_one.trans_le hA'
  have hₓ := Real.sqrt_pos.2 hx
  have h₂ := Real.one_le_rpow hx₁ ha.le
  have h₃ : Real.sqrt x ≤ 4*Real.sqrt A := by
    have he : x ≤ (4*Real.sqrt A)^2 := by
      rw [mul_pow, Real.sq_sqrt hₐ.le]
      linarith
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  have hg₀ : |primeShell K A| * Real.sqrt x ≤ 4*C*x^a := by
    refine (mul_le_mul h₀ h₃ hₓ.le (by positivity)).trans ?_
    rw [show C*(A:ℝ)^((1/2+a)-1)*(4*Real.sqrt A) =
      4*C*((A:ℝ)^((1/2+a)-1)*Real.sqrt A) by ring, scaled_rpow hₐ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hₐ.le hl ha.le) (by positivity)
  have hg₁ : |primeShell K B| * Real.sqrt x ≤ 4*C*x^a := by
    refine (mul_le_mul_of_nonneg_right (h₁.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hu (by linarith)) hC))
      hₓ.le).trans ?_
    rw [mul_assoc, scaled_rpow hx]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlogB : Real.log B ≤ (Real.log 16 + 1) * x^a := by
    have he := Real.log_le_log hb (by linarith : (B:ℝ) ≤ 16*x)
    rw [Real.log_mul (by norm_num) hx.ne'] at he
    linarith [le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16)) h₂]
  obtain ⟨s,t,hs,ht,hw,_,he⟩ := prime_chord K hA hab hl hu
  let Q := s*primeShell K A+t*primeShell K B
  have hQ : |Q| * Real.sqrt x ≤ 4*C*x^a := by
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hₓ.le).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, add_mul,
      mul_assoc s, mul_assoc t]
    exact (add_le_add (mul_le_mul_of_nonneg_left hg₀ hs)
      (mul_le_mul_of_nonneg_left hg₁ ht)).trans_eq (by rw [← add_mul,hw,one_mul])
  have he' : |primeShell K x-Q| * Real.sqrt x ≤ 5400*d*(Real.log 16+1)*x^a := by
    have hlog₀ := Real.log_nonneg (hx₁.trans hu)
    refine (mul_le_mul_of_nonneg_right he hₓ.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hlogB (by positivity)) hg
      (by positivity) (by positivity)).trans_eq ?_
    unfold d
    ring
  apply le_of_mul_le_mul_right _ hₓ
  rw [mul_assoc, scaled_rpow hx, add_mul]
  have htri : |primeShell K x| ≤ |Q| + |primeShell K x-Q| := by
    simpa [add_comm] using (abs_sub_le (primeShell K x) Q 0)
  refine (mul_le_mul_of_nonneg_right htri hₓ.le).trans ?_
  rw [add_mul]
  exact add_le_add hQ he'

/-- The tent at every sufficiently large real cutoff is controlled by samples
on the q-th powers, for every positive integer q ≤ 4. -/
theorem prime_of_power_cutoffs {q : ℕ} (hq : 1 ≤ q) (h4 : q ≤ 4)
    {a C : ℝ} (ha : 0 < a) (hc : a ≤ 1/2) (hC : 0 ≤ C)
    (h : ∀ᶠ j : ℕ in atTop, |primeShell K ((j:ℝ)^q)| ≤ C*((j:ℝ)^q)^((1/2+a)-1)) :
    primeShell K =O[atTop] (· ^ ((1/2+a)-1) : ℝ → ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  have ho := (isLittleO_log_rpow_atTop ha).bound (by norm_num : (0:ℝ) < 1)
  refine isBigO_iff.mpr ⟨4*C + 5400*(Module.finrank ℚ K:ℝ)*(Real.log 16+1), ?_⟩
  filter_upwards [eventually_ge_atTop (↑(N^q:ℕ):ℝ), ho] with x hx hlog
  have hx₀ := (Nat.cast_nonneg _).trans hx
  obtain ⟨j,hl,hu⟩ := find_power (show q ≠ 0 by omega) ⌊x⌋₊
  have hjN : N ≤ j := by
    by_contra! h'
    exact (Nat.pow_le_pow_left h' q).not_gt ((Nat.le_floor hx).trans_lt hu)
  have hj := (hN j hjN).2
  have hu' := ((Nat.floor_lt hx₀).mp hu).le
  have hwide : (↑((j+1)^q:ℕ):ℝ) ≤ 16*↑(j^q:ℕ) := by
    push_cast
    exact (power_spacing hq h4 (by exact_mod_cast hj : (1:ℝ) ≤ j)).1
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _)] at hlog
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _)]
  refine power_interval K ha hc hC (Nat.one_le_pow _ _ hj) (hl.trans_lt hu)
    ((Nat.le_floor_iff hx₀).mp hl) hu' hwide (gap_scaled hq h4 hj hu')
    ((le_abs_self _).trans hlog) ?_ ?_
  · rw [Nat.cast_pow]; exact (hN j hjN).1
  · rw [Nat.cast_pow]; exact (hN (j+1) (by omega)).1

theorem rh_of_power_cutoffs {q : ℕ} (hq : 1 ≤ q) (h4 : q ≤ 4)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∃ C ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop,
      |primeShell K ((j:ℝ)^q)| ≤ C*((j:ℝ)^q)^((1/2+a)-1)) :
    DedekindZetaRH K := by
  apply rh_of_primeShell K
  intro a ha
  let b := min a (1/2)
  have hb : 0 < b := lt_min ha (by norm_num)
  have hu : b ≤ 1/2 := min_le_right _ _
  obtain ⟨C,hC,hc⟩ := h b hb hu
  exact (prime_of_power_cutoffs K hq h4 hb hu hC hc).trans (isBigO_iff.mpr ⟨1, by
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx₀ := zero_le_one.trans hx
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx₀ _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [show b ≤ a from min_le_left _ _])⟩)

theorem rh_of_cubic_cutoffs
    (h : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∃ C ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop,
      |primeShell K ((j:ℝ)^3)| ≤ C*((j:ℝ)^3)^((1/2+a)-1)) :
    DedekindZetaRH K := rh_of_power_cutoffs K (q := 3) (by decide) (by decide) h

theorem rh_of_quartic_cutoffs
    (h : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∃ C ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop,
      |primeShell K ((j:ℝ)^4)| ≤ C*((j:ℝ)^4)^((1/2+a)-1)) :
    DedekindZetaRH K := rh_of_power_cutoffs K (q := 4) (by decide) (by decide) h

theorem zero_forces_power_excess {q : ℕ} (hq : 1 ≤ q) (h4 : q ≤ 4)
    {Z : ℂ → ℂ} (hZ : IsDedekindZeta K Z)
    {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 1/2+a < w.re) (h₁ : w.re < 1)
    (hz : Z w = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∃ᶠ j : ℕ in atTop, B * ((j:ℝ)^q)^((1/2+a)-1) < |primeShell K ((j:ℝ)^q)| := by
  intro h
  have hp := prime_of_power_cutoffs K hq h4 ha (by linarith) hB
    (h.mono fun _ hh => le_of_not_gt hh)
  exact zero_free_of_shell K hZ (shell_of_prime K (by linarith) hp) hw (by linarith) h₁ hz

#print axioms prime_chord
#print axioms power_interval
#print axioms prime_of_power_cutoffs
#print axioms rh_of_power_cutoffs
#print axioms rh_of_cubic_cutoffs
#print axioms rh_of_quartic_cutoffs
#print axioms zero_forces_power_excess

end FieldTarget.Abel
