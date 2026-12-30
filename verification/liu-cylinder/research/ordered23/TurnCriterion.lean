import TurnContent
import Cycle
/-! Direct Frobenius test. Permutation enumeration follows PF.cycle_test.
The field-range argument follows PF.fixed_iff from Arithmetic23, in turn
based on Discriminant23CubicRootTrace. This proof uses only Mathlib. -/
namespace Plane23.Patch23
open PF
def Missing (p : ℕ) : Prop := ∀ a : ZMod p, a^3-a-1 ≠ 0
def X (n : ℕ) : ℤ := -23*(coeff n:ℤ)^2 - 9
variable {K : Type} [Field K] {x y z : K}

theorem fixed_test {p : ℕ} [Fact p.Prime] [CharP K p] (h : Triple x y z) :
    Missing p ↔ x^p ≠ x ∧ y^p ≠ y ∧ z^p ≠ z := by
  let m := ZMod.castHom (dvd_refl p) K
  have range (u : K) : u ∈ m.range ↔ u^p = u := by
    change u ∈ (ZMod.castHom (dvd_refl p) K).fieldRange ↔ _
    rw [ZMod.fieldRange_castHom_eq_bot]
    exact Subfield.mem_bot_iff_pow_eq_self K p
  have test (a : ZMod p) :
      a^3-a-1 = 0 ↔ m a = x ∨ m a = y ∨ m a = z := by
    rw [← map_eq_zero_iff m m.injective,map_sub,map_sub,map_pow,map_one,← h.factor]
    simp only [mul_eq_zero,sub_eq_zero,or_assoc]
  unfold Missing
  simp only [ne_eq,test,not_or,forall_and,← range]
  simp

theorem bad_swap (h : Triple x y z) (h23 : (23:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    turn x y z x z y ^ 2 ≠ 9 := by
  have a : turn x y z x z y = 3*x*(z-y) := by
    unfold turn
    linear_combination (y-z)*h.sum
  have b : (z-y)^2 = 4-3*x^2 := by
    linear_combination (3*x+y+z)*h.sum - 4*h.pairs
  rw [a,mul_pow,b]
  intro e
  have d : x^2-3*x-1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h3)
    linear_combination e + 27*x*h.roots.1
  have u : 3*x^2=1 := by linear_combination h.roots.1 - x*d
  have v : 9*x+2=0 := by linear_combination u - 3*d
  exact h23 (by linear_combination (9*x-2)*v - 27*u)

set_option maxHeartbeats 1800000 in
theorem permutation (h : Triple x y z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h23 : (23:K) ≠ 0) (h3 : (3:K) ≠ 0) (n : ℕ) (f : K →+* K) (hf : ∀ t, f t = t^n) :
    turn x y z (x^n) (y^n) (z^n) ^ 2 = 9 ↔ x^n ≠ x ∧ y^n ≠ y ∧ z^n ≠ z := by
  have h9 : (9:K) ≠ 0 := by
    rw [show (9:K)=3^2 by ring]; exact pow_ne_zero 2 h3
  have moves (u : K) (hu : u^3=u+1) : u^n=x ∨ u^n=y ∨ u^n=z := by
    have e := congrArg f hu
    rw [map_pow,map_add,map_one,hf] at e
    have eq := h.factor (u^n)
    rw [e,add_sub_cancel_left,sub_self] at eq
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using eq
  have inj (a b : K) (ne : a ≠ b) : a^n ≠ b^n := by
    rw [← hf,← hf]
    exact f.injective.ne ne
  have d := inj x y xy
  have e := inj x z xz
  have g := inj y z yz
  obtain ⟨hx,hy,hz⟩ := h.roots
  rcases moves x hx with a|a|a <;> rcases moves y hy with b|b|b <;>
    rcases moves z hz with c|c|c <;> try solve | exfalso; grind only
  · simp only [a,b,c,ne_eq,not_true_eq_false,false_and,iff_false]
    rw [show turn x y z x y z = 0 by unfold turn; ring,zero_pow (by decide : 2 ≠ 0)]
    exact Ne.symm h9
  · simp [a,b,c,bad_swap h h23 h3]
  · rw [a,b,c,show turn x y z y x z = turn z x y z y x by unfold turn; ring]
    simp [bad_swap (roll (roll h)) h23 h3]
  · simp [a,b,c,xy.symm,yz.symm,xz,(directions h).2.1]; ring
  · simp [a,b,c,xz.symm,xy,yz,(directions h).1]; ring
  · rw [a,b,c,show turn x y z z y x = turn y z x y x z by unfold turn; ring]
    simp [bad_swap (roll h) h23 h3]

theorem detect {p : ℕ} (hp : p.Prime) (hn : p ≠ 23) :
    (p:ℤ) ∣ X p ↔ Missing p := by
  by_cases e : p = 3
  · subst p
    unfold Missing
    decide +kernel
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let L := AlgebraicClosure (ZMod p)
  let m := ZMod.castHom (dvd_refl p) L
  have h23 : (23 : L) ≠ 0 := by
    rw [← map_ofNat m]
    exact fun e => ZMod.prime_ne_zero p 23 hn (m.injective (e.trans (map_zero m).symm))
  have h3 : (3 : L) ≠ 0 := by
    rw [← map_ofNat m]
    exact fun r => ZMod.prime_ne_zero p 3 e (m.injective (r.trans (map_zero m).symm))
  obtain ⟨x,y,z,h,xy,xz,yz⟩ := distinctTriple h23
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← map_eq_zero_iff m m.injective,
    fixed_test h,← permutation h xy xz yz h23 h3 p (frobenius L p) (fun _ => rfl)]
  have b := read_square h p
  rw [(remembers _ _ _ _ _ _).2.1,mul_pow,neg_sq] at b
  have g : turn x y z (x^p) (y^p) (z^p) ^ 2 = -23 * (coeff p:L)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h3)
    linear_combination b
  rw [g,map_intCast,X]
  push_cast
  exact sub_eq_zero

theorem per_zero {p : ℕ} (hp : p.Prime) (hn : p ≠ 23) : (p:ℤ) ∣ (per p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let L := AlgebraicClosure (ZMod p)
  let m := ZMod.castHom (dvd_refl p) L
  have h23 : (23 : L) ≠ 0 := by
    rw [← map_ofNat m]
    exact fun e => ZMod.prime_ne_zero p 23 hn (m.injective (e.trans (map_zero m).symm))
  obtain ⟨x,y,z,h,_⟩ := distinctTriple h23
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← map_eq_zero_iff m m.injective,
    Int.cast_natCast,map_natCast,powers h]
  simpa only [map_add,map_zero,frobenius_def] using congrArg (frobenius L p) h.sum

open scoped Classical in
theorem classified {p : ℕ} (hp : p.Prime) (hn : p ≠ 23) (d : ℤ) :
    Common p (X p) (per p) d ↔ d ∣ (if Missing p then (p:ℤ)^2 else 1) := by
  rw [exact_common (Nat.prime_iff_prime_int.mp hp) (per_zero hp hn)]
  simp only [detect hp hn]

#print axioms detect
#print axioms classified
end Plane23.Patch23
