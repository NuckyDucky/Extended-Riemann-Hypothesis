import LiuAverageDecay

/-!
Combined coefficients for the exact Gaussian mesh.
At primes we take the complete-splitting correction. At higher prime
powers we keep the unpainted nonnegative coefficient. The positive
series dominates twice the finite mass, including at ramified primes.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open Real Filter Topology NumberField LiuPrime Finset
open scoped Classical

theorem support_exists (δ T : ℝ) (i : ℕ) : ∃ P : Finset Nat.Primes, support δ T i P := by
  let u := T-(i:ℝ)/T+δ*T/20000
  let s := {p : Nat.Primes | |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000}
  have hf : s.Finite := by
    apply ((Set.finite_le_nat ⌊exp u⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset
    intro p hp
    have hle := (abs_le.mp (show |log p.val - T + (i:ℝ)/T| ≤ δ*T/20000 from hp)).2
    apply Nat.le_floor
    rw [← log_le_iff_le_exp (by exact_mod_cast p.property.pos)]
    unfold u
    linarith
  exact ⟨hf.toFinset, fun p => hf.mem_toFinset⟩

variable (K : Type) [Field K] [NumberField K]

def ratio (p : Nat.Primes) : ℝ :=
  (1 - theta * (if Split K p then 1 else 0)) / (1 - theta / Module.finrank ℚ K)

def combined (m : ℕ) : ℝ :=
  if h : m.Prime then ratio K ⟨m,h⟩ * rational m else rational m

theorem ratio_bounds (p : Nat.Primes) : 0 ≤ ratio K p ∧ ratio K p ≤ 2 := by
  have h : (1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  have ht := LiuDifference.theta_range
  have hu := div_le_self ht.1.le h
  have hb : 0 < 1-theta / Module.finrank ℚ K := by linarith [ht.2]
  unfold ratio
  constructor
  · apply div_nonneg _ hb.le
    split <;> linarith [ht.2]
  · rw [div_le_iff₀ hb]
    split <;> linarith [ht.2]

theorem combined_bounds (m : ℕ) : 0 ≤ combined K m ∧ combined K m ≤ 2*rational m := by
  have hr := rational_nonneg m
  unfold combined
  split
  next h =>
    obtain ⟨h0,h2⟩ := ratio_bounds K ⟨m,h⟩
    exact ⟨mul_nonneg h0 hr,mul_le_mul_of_nonneg_right h2 hr⟩
  next => exact ⟨hr,by linarith⟩

theorem combined_summable {a : ℝ} (ha : 0 < a) : Summable (lineMass (combined K) a) := by
  refine Summable.of_nonneg_of_le (fun m => by unfold lineMass; positivity) ?_
    ((rational_summable ha).mul_left 2)
  intro m
  obtain ⟨h0,h2⟩ := combined_bounds K m
  simp only [lineMass, abs_of_nonneg h0,abs_of_nonneg (rational_nonneg m),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le

theorem combined_prime (p : Nat.Primes) :
    2 * weight K p = combined K p.val * (1 - 1 / (p.val:ℝ)) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hb : 0 < 1-theta / Module.finrank ℚ K := by
    have hh := LiuDifference.positive K
    unfold LiuDifference.scale at hh
    linarith
  rw [combined,dite_eq_left p.property,rational,ArithmeticFunction.vonMangoldt_apply_prime p.property]
  change _ = ratio K p * _ * _
  unfold ratio weight
  field_simp

theorem combined_jump (p : Nat.Primes) {D : ℕ} (hD : Split K p ↔ p.val ∣ D) :
    combined K p.val =
      (LiuParity.jump LiuParity.Q p.val - theta * LiuParity.jump (LiuParity.paintQ D) p.val) /
        ((p.val:ℝ) * (1-theta/Module.finrank ℚ K)) := by
  rw [combined,dite_eq_left p.property,rational,ArithmeticFunction.vonMangoldt_apply_prime p.property]
  change ratio K p * _ = _
  rw [ratio,hD,LiuParity.jump_total _ p.property,LiuParity.jump_split _ _ p.property]
  split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

theorem mass_le_combined (P : Finset Nat.Primes) (δ T : ℝ) (i : ℕ) :
    2 * mass K δ T i P ≤
      ∑ m ∈ P.image (fun p => p.val),
        combined K m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T)) := by
  rw [sum_image (s:=P) (g:=fun p : Nat.Primes => p.val)
    (fun p _ q _ he => Subtype.ext he),mass,mul_sum]
  apply sum_le_sum
  intro p _
  rw [← mul_assoc,combined_prime,beta]
  apply mul_le_mul_of_nonneg_right _ (by unfold gaussian; positivity)
  exact mul_le_of_le_one_right (combined_bounds K p.val).1 (sub_le_self _ (by positivity))

theorem field_estimate {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (he : extendsOn (combined K) (depth δ) δ (height δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, mass K δ T i P ≤ 1/2 + C*tolerance δ T := by
  obtain ⟨B,hB,h⟩ := at_target hd hδ (fun m => (combined_bounds K m).1)
    (combined_summable K hd) he
  refine ⟨B/2,by positivity,h.mono ?_⟩
  intro T ht i hi P
  linarith only [(mass_le_combined K P δ T i).trans (ht i hi _)]

/-- Applies to every valid selector, simultaneously for every allowed starting cut. -/
theorem phase_estimate {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16)
    (he : extendsOn (combined K) (depth δ) δ (height δ)) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P → ∀ D : ℕ, (∀ p ∈ P, Split K p ↔ p.val ∣ D) →
      ∀ n ≤ length T, meanRow (Module.finrank ℚ K) D δ T i P n ≤
        1/2 + C*tolerance δ T := by
  obtain ⟨B,_,h⟩ := field_estimate K hd hδ he
  refine ⟨inflate B,?_⟩
  filter_upwards [h,eventually_ge_atTop 128] with T ht hT
  intro i hi P hs D hD n hn
  exact (compare K hd hδ hT hi hs hD hn).2 (ht i hi P)

def rectangles : Prop :=
  ∃ᶠ δ : ℝ in 𝓝[>] (0:ℝ), extendsOn (combined K) (depth δ) δ (height δ)

/-- The input is an extension on each of the indicated compact rectangles. -/
theorem test_of_rectangles (h : rectangles K) : LiuPrime.Test K := by
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/16 :=
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/16)
  apply (h.and_eventually hh).mono
  rintro δ ⟨he,hd,hδ⟩
  obtain ⟨C,_,hc⟩ := field_estimate K hd hδ.le he
  refine ⟨C,hc.frequently.mono ?_⟩
  intro T ht i hi
  obtain ⟨P,hP⟩ := support_exists δ T i
  exact ⟨P,hP,ht i hi P⟩

theorem bound_of_rectangles
    (h : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], rectangles L) :
    LiuPrime.Bound := by
  intro L _ _ _
  exact test_of_rectangles L (h L)

/-- The actual signed discrepancy, with its split correction visible. -/
theorem exponential_with_split :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, (mass K δ T i P - 1/2) * LiuDifference.scale K ≤
        C * exp (-(beta δ*r^2/8*T)) + theta * (1 / Module.finrank ℚ K -
          LiuDifference.splitMass K P (LiuDifference.term δ T i)) := by
  obtain ⟨r,hr,hr',hh⟩ := total_exponential
  refine ⟨r,hr,hr',?_⟩
  intro δ hd hδ
  obtain ⟨C,hC,h⟩ := hh δ hd hδ
  refine ⟨C,hC,h.mono ?_⟩
  intro T ht i hi P
  rw [mass,sub_mul,LiuDifference.normalize,LiuDifference.discrepancy]
  linarith only [ht i hi P]

section DegreeOne
open IsDedekindDomain
open scoped NumberField
variable [IsGalois ℚ K]

local instance : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
  IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)

local instance : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
  IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K

theorem degree_one_split (hd : Module.finrank ℚ K = 1) (p : Nat.Primes) : Split K p := by
  intro v hv
  let I := Ideal.span ({(p.val : ℤ)} : Set ℤ)
  let : Fact p.val.Prime := ⟨p.property⟩
  let : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let : v.asIdeal.LiesOver I := by
    refine ⟨?_⟩
    unfold I
    rw [← hv]
    simp
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn I (𝓞 K) Gal(K/ℚ)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx I v.asIdeal Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg I v.asIdeal Gal(K/ℚ), IsGalois.card_aut_eq_finrank,hd] at h
  exact Nat.eq_one_of_mul_eq_one_left h

theorem degree_one_ink (hd : Module.finrank ℚ K = 1) : combined K = rational := by
  funext m
  have ht : 1 - theta ≠ 0 := by linarith [LiuDifference.theta_range.2]
  have he (p : Nat.Primes) : ratio K p = 1 := by
    rw [ratio, ite_eq_left (degree_one_split K hd p), hd, Nat.cast_one, mul_one, div_one, div_self ht]
  unfold combined
  split
  next hp => rw [he ⟨m,hp⟩,one_mul]
  next => rfl

theorem degree_one_exponential (hd : Module.finrank ℚ K = 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/16 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
        ∀ P : Finset Nat.Primes, mass K δ T i P ≤ 1/2 + C*exp (-(beta δ*r^2/8*T)) := by
  obtain ⟨r,hr,hr',he⟩ := rational_local
  refine ⟨r,hr,hr',?_⟩
  intro δ hδ hδ'
  obtain ⟨B,hB,h⟩ := local_rate hδ hδ' hr hr' rational_nonneg
    (fun _ ha => rational_summable ha) he
  refine ⟨B/2,by positivity,h.mono ?_⟩
  intro T ht i hi P
  have hm := mass_le_combined K P δ T i
  rw [degree_one_ink K hd] at hm
  linarith only [hm.trans (ht i hi _)]

end DegreeOne

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.combined_jump
#print axioms FieldTarget.LiuAverage.phase_estimate
#print axioms FieldTarget.LiuAverage.bound_of_rectangles
#print axioms FieldTarget.LiuAverage.exponential_with_split
#print axioms FieldTarget.LiuAverage.degree_one_exponential
