import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

namespace PrimeOrb.GeneralFactors29
open Submodule.IsPrincipal

/-- Arbitrary index types, including empty ones. Both factors retain the entry bound. -/
theorem rank_one {A B : Type*} (T : A → B → ℤ)
    {M : ℤ} (hM : 0 ≤ M) (bound : ∀ x y, |T x y| ≤ M)
    (swap : ∀ x y u v, T x y * T u v = T x v * T u y) :
    ∃ (F : A → ℤ) (G : B → ℤ),
      (∀ x y, T x y = F x * G y) ∧ (∀ x, |F x| ≤ M) ∧ (∀ y, |G y| ≤ M) := by
  classical

  by_cases nz : ∃ u v, T u v ≠ 0
  case neg =>
    have z (x : A) (y : B) : T x y = 0 := by
      by_contra h
      exact nz ⟨x,y,h⟩
    exact ⟨fun _ => 0, fun _ => 0, fun x y => by simp [z],
      fun _ => by simpa using hM,
      fun _ => by simpa using hM⟩
  obtain ⟨u,v,huv⟩ := nz
  let I : Ideal ℤ := Ideal.span (Set.range (T u))
  let d := generator I
  have hd (y : B) : d ∣ T u y :=
    (mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨y,rfl⟩)
  have hd0 : d ≠ 0 := by
    intro h
    have hv := hd v
    rw [h, zero_dvd_iff] at hv
    exact huv hv
  choose G hG using hd
  -- Every element of the row ideal carries the corresponding combination
  -- of columns. The generator gives a common divisor with a compatible lift.
  have lift (z : ℤ) (hz : z ∈ Submodule.span ℤ (Set.range (T u))) :
      ∃ F : A → ℤ, ∀ x y, T x y * z = F x * T u y := by
    refine Submodule.span_induction
      (p := fun k _ => ∃ F : A → ℤ, ∀ x y, T x y * k = F x * T u y)
      ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j,rfl⟩
      exact ⟨fun x => T x j, fun x y => swap x y u j⟩
    · exact ⟨fun _ => 0, fun x y => by simp⟩
    · rintro i j _ _ ⟨f,hf⟩ ⟨g,hg⟩
      exact ⟨fun x => f x + g x, fun x y => by rw [mul_add, hf, hg, add_mul]⟩
    · rintro a k _ ⟨f,hf⟩
      refine ⟨fun x => a * f x, fun x y => ?_⟩
      rw [smul_eq_mul, mul_left_comm, hf, mul_assoc]
  obtain ⟨F,hF⟩ := lift d (generator_mem I)
  have fac (x : A) (y : B) : T x y = F x * G y := by
    apply mul_right_cancel₀ hd0
    rw [hF, hG y]
    ring
  have hn : F u * G v ≠ 0 := by rw [← fac]; exact huv
  have fpos : 1 ≤ |F u| := by
    have hf := abs_pos.mpr (left_ne_zero_of_mul hn)
    omega
  have gpos : 1 ≤ |G v| := by
    have hg := abs_pos.mpr (right_ne_zero_of_mul hn)
    omega
  refine ⟨F,G,fac,fun x => ?_,fun y => ?_⟩
  · have h := bound x v
    rw [fac, abs_mul] at h
    exact (le_mul_of_one_le_right (abs_nonneg _) gpos).trans h
  · have h := bound u y
    rw [fac, abs_mul] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) fpos).trans h

#print axioms rank_one

/-- Three individual swaps suffice. The fourth follows by interchanging
the two entries after the first three swaps. -/
theorem four_sites {A B C D : Type*}
    (T : A → B → C → D → ℤ) {M : ℤ} (hM : 0 ≤ M)
    (bound : ∀ a b c d, |T a b c d| ≤ M)
    (sa : ∀ a b c d i j k l, T a b c d * T i j k l = T i b c d * T a j k l)
    (sb : ∀ a b c d i j k l, T a b c d * T i j k l = T a j c d * T i b k l)
    (sc : ∀ a b c d i j k l, T a b c d * T i j k l = T a b k d * T i j c l) :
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
    rw [sa a b c d i j k l, sb i b c d a j k l, mul_comm]
  obtain ⟨F,G,fac,hF,hG⟩ := rank_one U hM (fun x y => bound x.1 x.2 y.1 y.2) cross
  have eqn (a b c d) : T a b c d = F (a,b) * G (c,d) := fac (a,b) (c,d)
  rw [eqn] at hn
  have left (a b i j) : F (a,b) * F (i,j) = F (a,j) * F (i,b) := by
    have hs := sb a b c₀ d₀ i j c₀ d₀
    simp only [eqn] at hs
    apply mul_right_cancel₀ (mul_ne_zero (right_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))
    rw [mul_mul_mul_comm, hs, mul_mul_mul_comm]
  have right (c d k l) : G (c,d) * G (k,l) = G (c,l) * G (k,d) := by
    have hs := sc a₀ b₀ c d a₀ b₀ k l
    simp only [eqn] at hs
    apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hn) (left_ne_zero_of_mul hn))
    rw [mul_mul_mul_comm, hs, mul_mul_mul_comm, mul_comm (G (k,d)) (G (c,l))]
  obtain ⟨f,g,hfg,hf,hg⟩ := rank_one (fun a b => F (a,b)) hM (fun a b => hF (a,b)) left
  obtain ⟨h,r,hhr,hh,hr⟩ := rank_one (fun c d => G (c,d)) hM (fun c d => hG (c,d)) right
  refine ⟨f,g,h,r,fun a b c d => ?_,hf,hg,hh,hr⟩
  rw [eqn, hfg a b, hhr c d, mul_assoc (f a * g b)]

#print axioms four_sites
end PrimeOrb.GeneralFactors29

