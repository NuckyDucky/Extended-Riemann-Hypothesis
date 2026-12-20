import HelixReading

/-!
Two adjacent diagonal heights can sometimes certify the entire exponent
vector. The family here includes the old cube with heights 108 and 256.
-/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners
open Crossing Finset
variable {d : ℕ}

theorem three_mod_eight (j : ℕ) : 3^j%8 = 1 ∨ 3^j%8 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- A positive divisor of the first height, whose successor divides
the second, must be either one or three. -/
theorem neighbor_divisor {x r d : ℕ} (hx : 0 < x)
    (h : x ∣ 2^r * 3^d) (h' : x+1 ∣ 2^r * 4^d) : x = 1 ∨ x = 3 := by
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add] at h'
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h'
  have ho : Nat.Coprime x 2 := by
    apply Nat.coprime_two_right.mpr
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      rw [pow_succ] at hk
      exact ⟨2^k - 1,by omega⟩
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    ((ho.pow_right r).dvd_of_dvd_mul_left h)
  have hj' := three_mod_eight j
  rw [← hj] at hj'
  by_cases hb : k ≤ 2
  · interval_cases k <;> norm_num at hk <;> omega
  obtain ⟨l,hl⟩ : ∃ l, k = l+3 := ⟨k-3,by omega⟩
  rw [hl,pow_add] at hk
  norm_num at hk
  omega

theorem diagonal_exponents (e : Fin d → ℕ) (m : ℤ) (r : ℕ)
    (h : height e * m = 2^r * 3^d)
    (h' : height (fun i => e i+1) * m = 2^r * 4^d) :
    ∀ i, e i = 2 := by
  have hm : 0 < m := pos_of_mul_pos_right
    (show 0 < height e*m by rw [h]; positivity)
    (by unfold height; exact prod_nonneg fun _ _ => by positivity)
  have bound (i : Fin d) : e i ≤ 2 := by
    have ha : ((e i:ℤ)+1) ∣ (2:ℤ)^r * 3^d := by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)) _
    have hb : (((e i+1:ℕ):ℤ)+1) ∣ (2:ℤ)^r * 4^d := by
      rw [← h']
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ i)) _
    have hc := neighbor_divisor (x:=e i+1) (r:=r) (d:=d) (by omega)
      (by exact_mod_cast ha) (by exact_mod_cast hb)
    omega
  intro i
  by_contra he
  have hl : (∏ j, 4*((e j:ℤ)+1)) < ∏ j, 3*(((e j+1:ℕ):ℤ)+1) := by
    refine prod_lt_prod₀ (fun _ _ => by positivity) (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
    · have := bound j
      omega
    · have := bound i
      omega
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at hl
  have hn : (4:ℤ)^d * (height e*m) < 3^d * (height (fun j => e j+1)*m) := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right hl hm
  rw [h,h'] at hn
  exact hn.ne (by ring)

/-- After one step in every direction, no further visit is needed on this family. -/
theorem diagonal_forecast {ps : List ℕ} (hi : independent ps) {n : ℤ} (hn : n ≠ 0)
    (r : ℕ) (h : mass n = 2^r * 3^ps.length)
    (h' : mass (scale ps (fun _ => 1)*n) = 2^r * 4^ps.length)
    (k : Fin ps.length → ℕ) :
    predict (mass n) (fun _ => mass n / 3) (diff (scale ps (fun _ => 1)*n)) k =
      pair (scale ps k*n) := by
  obtain ⟨m,e,hf,rfl⟩ := strip hi hn
  have he := diagonal_exponents e (mass m) r
    ((show _ = height e * mass m from (grid hi hf e).2).symm.trans h)
    ((after hi hf e (fun _ => 1)).2.symm.trans h')
  have hr : (fun _ : Fin ps.length => mass (scale ps e*m) / 3) = rises ps (scale ps e*m) := by
    funext i
    have ha := axis_rise hi hf e i
    rw [he i] at ha
    change 3*rise (ps.get i) (scale ps e*m) = _ at ha
    dsimp only [rises]
    rw [← ha, Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)]
  have hs : step (chooseStep e) = fun _ => 1 := by
    funext i
    simp [step,chooseStep,he]
  have hp : mass (scale ps e*m) ≠ 0 := by rw [h]; positivity
  have hc : sample ps (scale ps e*m) = diff (scale ps (fun _ => 1)*(scale ps e*m)) := by
    dsimp only [sample]
    rw [infer_eq hi hf e hp,hs]
  rw [hr,← hc]
  exact forecast hi _ _

#print axioms neighbor_divisor
#print axioms diagonal_exponents
#print axioms diagonal_forecast
end FieldTarget.CylinderThesis.Ellipse.Corners
