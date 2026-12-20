import HelixPrimeSupply

/-! Which patterns occur on an arbitrary number of axes? -/
noncomputable section
namespace FieldTarget.CylinderThesis.Ellipse.Corners.Census
open Finset ArithmeticFunction
variable {N d m t : ℕ}


private theorem positive_parts {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at h ⊢
  exact h

theorem demand_head (u : Fin (d+1) → Fin 3) (r : Fin 3) :
    demand u r = (if u 0 = r then 1 else 0) + demand (fun i : Fin d => u i.succ) r := by
  rw [demand,Fin.sum_univ_succ]
  rfl

theorem weight_head (x : Fin (d+1) → ℕ) :
    weight x = x 0 * weight (fun i : Fin d => x i.succ) := by
  rw [weight,Fin.prod_univ_succ]
  rfl

theorem within_supply (x : Fin d → ℕ) (hx : 0 < weight x) :
    feasible (weight x) (fun i => digit (x i)) := by
  induction d with
  | zero => intro r _;simp [demand]
  | succ d ih =>
    rw [weight_head] at hx ⊢
    obtain ⟨h0,ht⟩ := positive_parts hx
    intro r hr
    rw [demand_head,supply_mul h0 ht]
    exact Nat.add_le_add (costs_one h0 hr) (ih _ ht r hr)

theorem feasible_of_dvd {x : Fin d → ℕ} (hn : 0 < N) (hx : weight x ∣ N) :
    feasible N (fun i => digit (x i)) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨hw,hm⟩ := positive_parts hn
  intro r hr
  rw [supply_mul hw hm]
  exact le_trans (within_supply x hw r hr) (Nat.le_add_right _ _)

/-- Build one actual tuple, spending a prime only when a coordinate
is 0 or 2 mod 3. Each prime in the product is counted with multiplicity. -/
theorem realize_digits (hn : 0 < N) {u : Fin d → Fin 3} (hu : feasible N u) :
    ∃ x : Fin d → ℕ, weight x ∣ N ∧ (fun i => digit (x i)) = u := by
  induction d generalizing N with
  | zero => exact ⟨fun _ => 1,by simp [weight],funext (fun i => Fin.elim0 i)⟩
  | succ d ih =>
    obtain ⟨p,hp,hpn,hpr⟩ := choose_factor (N:=N) (a:=u 0) (by
      intro h
      have h1 := hu (u 0) h
      simp only [demand_head,↓reduceIte] at h1
      omega)
    obtain ⟨m,rfl⟩ := hpn
    obtain ⟨h0,hm⟩ := positive_parts hn
    have htail : feasible m (fun i : Fin d => u i.succ) := by
      intro r hr
      have h1 := hu r hr
      rw [demand_head,supply_mul h0 hm,hpr r hr] at h1
      exact Nat.le_of_add_le_add_left h1
    obtain ⟨x,hx,he⟩ := ih hm htail
    refine ⟨Fin.cons p x,?_,?_⟩
    · rw [weight_head]
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact Nat.mul_dvd_mul_left p hx
    · funext i
      cases i using Fin.cases with
      | zero => exact hp
      | succ j => simp only [Fin.cons_succ];exact congrFun he j

theorem digit_criterion (hn : 0 < N) (u : Fin d → Fin 3) :
    (∃ x : Fin d → ℕ, weight x ∣ N ∧ (fun i => digit (x i)) = u) ↔ feasible N u := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact feasible_of_dvd hn hx
  · exact realize_digits hn

/-- A finite ternary test for a phase design on any number of axes. -/
theorem cover_criterion {ι : Type*} (hn : 0 < N) (q : ι → Fin d → ℕ) :
    covers N q ↔ ∀ u : Fin d → Fin 3, feasible N u → ∃ l, ∀ i, u i ≠ missed (q l i) := by
  constructor
  · intro u0 u hu
    obtain ⟨x,hx,rfl⟩ := realize_digits hn hu
    obtain ⟨l,hl⟩ := u0 x hx
    exact ⟨l,fun i => (missed_iff _ _).mpr ((detectable _ _).mp hl i)⟩
  · intro h x hx
    obtain ⟨l,hl⟩ := h _ (feasible_of_dvd hn hx)
    exact ⟨l,(detectable _ _).mpr (fun i => (missed_iff _ _).mp (hl i))⟩

#print axioms within_supply
#print axioms realize_digits
#print axioms digit_criterion
#print axioms cover_criterion
end FieldTarget.CylinderThesis.Ellipse.Corners.Census
