import PowerPackets
import SiftedEnergy

namespace CylinderBand.Sieve
open PrimeHorn FieldTarget.PrimePairs.ClassReadout Real Filter Finset CylinderBand.Order
open scoped Classical
noncomputable section

def pick (i j : Label) : ℝ := if j = i then 1 / size i else 0

theorem pick_le (i j : Label) : |pick i j| ≤ 1 := by
  have h := size_min i
  unfold pick
  split
  · rw [abs_of_nonneg (by exact div_nonneg zero_le_one (zero_le_one.trans h))]
    exact div_le_self zero_le_one h
  · norm_num

theorem first_lane (P : PlaceChoices) {N p : ℕ} (hp : p ∈ sample N)
    {i : Label} (hi : i ∈ labels) :
    coeff p 1 * four (pick i ∘ paint) (atPrime P p) 1 = classWeight P i.1 i.2 p := by
  obtain ⟨_,hprime,h23,_⟩ := mem_filter.mp hp
  rw [first_coeff,four_eq,ite_eq_left (by decide : Nat.Coprime 1 6),pow_one,
    Function.comp_apply,prime_paint P hprime h23,← weight_match P hi]
  simp only [lane,pick]
  split <;> ring

/-- Apply the same four-term operator to every class. Removed factors
are the same 2, 3 and 23. Start the tail at the left endpoint. -/
def extra (P : PlaceChoices) (a x : ℝ) (s : Bool) (i : Label) (p k : ℕ) :=
  if p.Prime ∧ p ≠ 23 ∧ unit12 p ∧ 2 ≤ k ∧ a ≤ (k:ℝ) * log p ∧
    (k:ℝ)*log p ≤ x ∧ (s = true ∨ (k:ℝ)*log p < x) then
    coeff p k * four (pick i ∘ paint) (atPrime P p) k else 0

theorem active_in_box (P : PlaceChoices) {T a x : ℝ} (hx : x ≤ 11/10*T)
    (s : Bool) (i : Label) (p k : ℕ) (h : extra P a x s i p k ≠ 0) :
    5 ≤ k ∧ p ∈ bases T ∧ k ∈ exps T p := by
  unfold extra at h
  split at h
  · rename_i h'
    obtain ⟨hp,_,_,hk,_,he,_⟩ := h'
    have h5 := fifth_or_later (pick i ∘ paint) (atPrime P p)
      (by omega : k ≠ 1) (right_ne_zero_of_mul h)
    exact ⟨h5,contains hp.one_lt h5 (he.trans hx)⟩
  · exact False.elim (h rfl)

def errorVec (P : PlaceChoices) (T a x : ℝ) (s : Bool) (i : Label) :=
  budget T (extra P a x s i)

theorem error_sq (P : PlaceChoices) {T a x : ℝ} (ht : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hx : x ≤ 11/10*T) (s : Bool) (i : Label) :
    exp x * (errorVec P T a x s i)^2 ≤ 4*T^2*exp (-(13/50*T)) := by
  refine tail_square hx (budget_le ht _ ?_)
  intro p hp k _
  unfold extra
  split
  · rename_i h
    obtain ⟨_,_,_,_,hl,_⟩ := h
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans
      (coeff_le (mem_Icc.mp hp).1 (ha.trans hl))
    rw [four_eq]
    split
    · exact pick_le _ _
    · norm_num
  · rw [abs_zero]
    exact mul_nonneg (exp_pos _).le (log_natCast_nonneg p)

theorem vector_sq (P : PlaceChoices) {T a x : ℝ} (ht : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hx : x ≤ 11/10*T) (s : Bool) :
    exp x * norm2 (errorVec P T a x s) ≤ 24 * (4*T^2*exp (-(13/50*T))) := by
  rw [norm2,Finset.mul_sum,← total_size,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (error_sq P ht ha hx s i) (zero_le_one.trans (size_min i))

/-- The common offset absorbs the history preceding a. At each cut
the same finite first-power reading is augmented by the surviving powers. -/
def sieveState (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ) (s : Bool) (x : ℝ) :=
  state P (cutoff T) z s x + errorVec P T a x s

theorem sieve_coefficients (P : PlaceChoices) (T a : ℝ) (z : Label → ℝ)
    (s : Bool) (x : ℝ) {i : Label} (hi : i ∈ labels) :
    sieveState P T a z s x i =
    (∑ p ∈ cut (sample (cutoff T)) s x,
      coeff p 1 * four (pick i ∘ paint) (atPrime P p) 1) - x/24 - z i +
    budget T (extra P a x s i) := by
  have he : (∑ p ∈ cut (sample (cutoff T)) s x,
      coeff p 1 * four (pick i ∘ paint) (atPrime P p) 1) =
      ∑ p ∈ cut (sample (cutoff T)) s x, classWeight P i.1 i.2 p :=
    sum_congr rfl (fun p hp => first_lane P (Finset.mem_filter.mp hp).1 hi)
  rw [he]
  rfl

theorem transfer (P : PlaceChoices) {T a x δ : ℝ} (ht : 0 ≤ T)
    (ha : 9/10*T ≤ a) (hx : x ≤ 11/10*T) (hd : 0 < δ) (z : Label → ℝ) (s : Bool)
    (he : 4*T^2*exp (-(13/50*T)) ≤ 1)
    (hs : exp x * norm2 (sieveState P T a z s x) ≤ exp (δ*T)) :
    pathCost P (cutoff T) z s x ≤ 50*exp (δ*T) := by
  have hp := mul_le_mul_of_nonneg_left
    (norm_diff (sieveState P T a z s x) (errorVec P T a x s)) (exp_pos x).le
  have hid : (fun i => sieveState P T a z s x i - errorVec P T a x s i) =
      state P (cutoff T) z s x := by funext i; simp [sieveState]
  rw [hid] at hp
  rw [pathCost,rotors_eq]
  have h1 := one_le_exp (mul_nonneg hd.le ht)
  linarith only [hp,h1,he,hs,vector_sq P ht ha hx s]

theorem cofinal_sieve (P : PlaceChoices) {δ B l : ℝ} (hd : 0 < δ) (hd' : δ < 1/1000)
    (hB : 0 < B) (hl : 0 < l)
    (h : ∀ t : ℝ, ∃ T ≥ t, ∃ z : Label → ℝ,
      ∀ x ∈ Set.Icc (T-2*radius T δ) (T+2*radius T δ+l), ∀ s,
        exp x * norm2 (sieveState P T (T-2*radius T δ) z s x) ≤ exp (δ*T)) :
    ∀ t : ℝ, ∃ T ≥ t, 0 ≤ T ∧ Good P δ B l T := by
  apply cofinal_path P hd hd' hB hl
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp ((geometry (l:=l) hd hd').and eventual_unit)
  intro t
  obtain ⟨T,ht,z,hz⟩ := h (max t t₀)
  obtain ⟨⟨hT,_,ha,hb⟩,he⟩ := h₀ T ((le_max_right _ _).trans ht)
  refine ⟨T,(le_max_left _ _).trans ht,z,?_⟩
  intro x hx s
  exact transfer P (by linarith) ha (hx.2.trans hb) hd z s he (hz x hx s)

end
end CylinderBand.Sieve
#print axioms CylinderBand.Sieve.pick_le
#print axioms CylinderBand.Sieve.first_lane
#print axioms CylinderBand.Sieve.active_in_box
#print axioms CylinderBand.Sieve.error_sq
#print axioms CylinderBand.Sieve.vector_sq
#print axioms CylinderBand.Sieve.sieve_coefficients
#print axioms CylinderBand.Sieve.transfer
#print axioms CylinderBand.Sieve.cofinal_sieve
