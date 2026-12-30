import OrbGeneralFactors29

namespace PrimeOrb.CrossFactors29
open PrimeOrb.GeneralFactors29

/-- Swap one site on each side of the AB|CD cut, together with that cut. -/
theorem two_sites_and_block {A B C D : Type*}
    (T : A → B → C → D → ℤ) {M : ℤ} (hM : 0 ≤ M)
    (bound : ∀ a b c d, |T a b c d| ≤ M)
    (sa : ∀ a b c d i j k l, T a b c d * T i j k l = T i b c d * T a j k l)
    (sab : ∀ a b c d i j k l, T a b c d * T i j k l = T i j c d * T a b k l)
    (sc : ∀ a b c d i j k l, T a b c d * T i j k l = T a b k d * T i j c l) :
    ∃ (f : A → ℤ) (g : B → ℤ) (h : C → ℤ) (r : D → ℤ),
      (∀ a b c d, T a b c d = f a * g b * h c * r d) ∧
      (∀ a, |f a| ≤ M) ∧ (∀ b, |g b| ≤ M) ∧
      (∀ c, |h c| ≤ M) ∧ (∀ d, |r d| ≤ M) := by
  refine four_sites T hM bound sa ?_ sc
  intro a b c d i j k l
  rw [sab a b c d i j k l, sa i j c d a b k l]

/-- Two transverse block swaps suffice with the original entry bound.
The second swap need only be used on slices with either AB or CD fixed. -/
theorem crossing_blocks {A B C D : Type*}
    (T : A → B → C → D → ℤ) {M : ℤ} (hM : 0 ≤ M)
    (bound : ∀ a b c d, |T a b c d| ≤ M)
    (sab : ∀ a b c d i j k l, T a b c d * T i j k l = T i j c d * T a b k l)

    (sbc : ∀ a b c d i j k l, T a b c d * T i j k l = T a j k d * T i b c l) :
    ∃ (f : A → ℤ) (g : B → ℤ) (h : C → ℤ) (r : D → ℤ),
      (∀ a b c d, T a b c d = f a * g b * h c * r d) ∧
      (∀ a, |f a| ≤ M) ∧ (∀ b, |g b| ≤ M) ∧
      (∀ c, |h c| ≤ M) ∧ (∀ d, |r d| ≤ M) := by
  classical
  by_cases nz : ∃ a b c d, T a b c d ≠ 0
  case neg =>
    have z (a : A) (b : B) (c : C) (d : D) : T a b c d = 0 := by
      by_contra hn
      exact nz ⟨a,b,c,d,hn⟩
    have h0 : |(0:ℤ)| ≤ M := by simpa using hM
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun a b c d => by simp [z], fun _ => h0, fun _ => h0, fun _ => h0, fun _ => h0⟩
  obtain ⟨a₀,b₀,c₀,d₀,hn⟩ := nz
  let U (x : A × B) (y : C × D) := T x.1 x.2 y.1 y.2
  have cross : ∀ x y u v, U x y * U u v = U x v * U u y := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨i,j⟩ ⟨k,l⟩
    change T a b c d * T i j k l = T a b k l * T i j c d
    rw [sab a b c d i j k l, mul_comm]
  obtain ⟨F,G,fac,hF,hG⟩ := rank_one U hM (fun x y => bound x.1 x.2 y.1 y.2) cross
  have eqn (a b c d) : T a b c d = F (a,b) * G (c,d) := fac (a,b) (c,d)
  rw [eqn] at hn
  have left (a b i j) : F (a,b) * F (i,j) = F (a,j) * F (i,b) := by
    have hs := sbc a b c₀ d₀ i j c₀ d₀
    simp only [eqn] at hs
    apply mul_right_cancel₀ (mul_ne_zero (right_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))
    rw [mul_mul_mul_comm, hs, mul_mul_mul_comm]
  have right (c d k l) : G (c,d) * G (k,l) = G (c,l) * G (k,d) := by
    have hs := sbc a₀ b₀ c d a₀ b₀ k l
    simp only [eqn] at hs
    apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hn) (left_ne_zero_of_mul hn))
    rw [mul_mul_mul_comm, hs, mul_mul_mul_comm, mul_comm (G (k,d)) (G (c,l))]
  obtain ⟨f,g,hfg,hf,hg⟩ := rank_one (fun a b => F (a,b)) hM (fun a b => hF (a,b)) left
  obtain ⟨h,r,hhr,hh,hr⟩ := rank_one (fun c d => G (c,d)) hM (fun c d => hG (c,d)) right
  refine ⟨f,g,h,r,fun a b c d => ?_,hf,hg,hh,hr⟩
  rw [eqn, hfg a b, hhr c d, mul_assoc (f a * g b)]


/-- A single block swap and both singleton swaps on that same side
cannot detect the rank-two equality table on the remaining sites. -/
def residual (_a _b c d : Bool) : ℤ := if c = d then 1 else 0

theorem same_side_insufficient :
    (∀ a b c d, |residual a b c d| ≤ 1) ∧
    (∀ a b c d i j k l, residual a b c d * residual i j k l =
      residual i b c d * residual a j k l) ∧
    (∀ a b c d i j k l, residual a b c d * residual i j k l =
      residual a j c d * residual i b k l) ∧
    (∀ a b c d i j k l, residual a b c d * residual i j k l =
      residual i j c d * residual a b k l) ∧
    ¬ ∃ f g h r : Bool → ℤ, ∀ a b c d, residual a b c d = f a * g b * h c * r d := by
  refine ⟨by decide, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  rintro ⟨f,g,h,r,eqn⟩
  have hm : residual false false false false * residual false false true true =
      residual false false false true * residual false false true false := by
    simp only [eqn]
    ring
  exact (by decide : ¬ (residual false false false false * residual false false true true =
      residual false false false true * residual false false true false)) hm

#print axioms two_sites_and_block
#print axioms crossing_blocks
#print axioms same_side_insufficient
end PrimeOrb.CrossFactors29
