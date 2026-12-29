import WindingPlanes

noncomputable section
namespace OrbWinding
open OrbCarry
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime]

theorem smallA {m n : ℤ} (h : A m n ≤ 2) (h' : 0 < A m n) :
    n = 0 ∧ (m = 1 ∨ m = -1) := by
  unfold A at *
  have hn : n = 0 := by
    by_contra nh
    have h1 : 1 ≤ n^2 := by have := sq_pos_of_ne_zero nh; omega
    nlinarith [sq_nonneg (2*m+n)]
  subst n
  have hm : -1 ≤ m ∧ m ≤ 1 := by constructor <;> by_contra! <;> nlinarith
  obtain ⟨lo,hi⟩ := hm
  interval_cases m <;> norm_num at *

theorem smallB {m n : ℤ} (h : B m n ≤ 2) (h' : 0 < B m n) :
    n = 0 ∧ (m = 1 ∨ m = -1) := by
  unfold B at *
  have hn : n = 0 := by
    by_contra nh
    have h1 : 1 ≤ n^2 := by have := sq_pos_of_ne_zero nh; omega
    nlinarith [sq_nonneg (4*m+n)]
  subst n
  have hm : -1 ≤ m ∧ m ≤ 1 := by constructor <;> by_contra! <;> nlinarith
  obtain ⟨lo,hi⟩ := hm
  interval_cases m <;> norm_num at *

theorem split (ho : Odd p) (a b : ℤ) (hp : (p:ℤ)=B a b)
    (u v : ℤ) (he : (p:ℤ) ∣ Q u v) :
    line p (delta p) u v ∨ line p (-(delta p:ZMod p)) u v := by
  unfold B at hp
  have hd := signed p Fact.out ho a b hp
  have hb := normWitness ho a b hp
  have h0 : (0:ZMod p) = 2*(a:ZMod p)^2+a*b+3*b^2 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) hp
  have sq : (delta p:ZMod p)^2 = -23 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination ((delta p:ZMod p)*b+(4*(a:ZMod p)+b))*hd - 8*h0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  unfold Q at he
  push_cast at he
  unfold line
  apply mul_eq_zero.mp
  linear_combination 8*he - (v:ZMod p)^2*sq

theorem shells (ho : Odd p) (a b : ℤ) (hp : (p:ℤ)=B a b)
    (u v : ℤ) (he : (p:ℤ) ∣ Q u v) (hlo : 0 < Q u v) (hhi : Q u v ≤ 2*(p:ℤ)) :
    (line p (delta p) u v ↔ Q u v = p) ∧
    (line p (-(delta p:ZMod p)) u v ↔ Q u v = 2*(p:ℤ)) ∧
    (Q u v = p ↔ (u=a+b ∧ v= -b) ∨ (u= -(a+b) ∧ v=b)) ∧
    (Q u v = 2*(p:ℤ) ↔ (u= -2*b ∧ v=a+b) ∨ (u=2*b ∧ v= -(a+b))) := by
  have hpos : 0 < (p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA : line p (delta p) u v → Q u v = p ∧
      ((u=a+b ∧ v= -b) ∨ (u= -(a+b) ∧ v=b)) := by
    intro hl
    obtain ⟨m,n,rfl,rfl⟩ := ((coordinates ho a b hp).1 u v).mp hl
    rw [(energy a b m n).1, ← hp] at hlo hhi ⊢
    obtain ⟨rfl,rfl|rfl⟩ := smallA (m:=m) (n:=n) (by nlinarith) (by nlinarith)
    all_goals simp [A]
  have hB : line p (-(delta p:ZMod p)) u v → Q u v = 2*(p:ℤ) ∧
      ((u= -2*b ∧ v=a+b) ∨ (u=2*b ∧ v= -(a+b))) := by
    intro hl
    obtain ⟨m,n,rfl,rfl⟩ := ((coordinates ho a b hp).2 u v).mp hl
    rw [(energy a b m n).2, ← hp] at hlo hhi ⊢
    obtain ⟨rfl,rfl|rfl⟩ := smallB (m:=m) (n:=n) (by nlinarith) (by nlinarith)
    all_goals simp [B, mul_comm]
  have hL := split ho a b hp u v he
  have h₁ : line p (delta p) u v ↔ Q u v = p :=
    ⟨fun l => (hA l).1,fun e => hL.resolve_right fun l => by have := (hB l).1; omega⟩
  have h₂ : line p (-(delta p:ZMod p)) u v ↔ Q u v = 2*(p:ℤ) :=
    ⟨fun l => (hB l).1,fun e => hL.resolve_left fun l => by have := (hA l).1; omega⟩
  refine ⟨h₁,h₂,⟨fun e => (hA (h₁.mpr e)).2,?_⟩,⟨fun e => (hB (h₂.mpr e)).2,?_⟩⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rw [hp] <;> unfold Q B <;> ring
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rw [hp] <;> unfold Q B <;> ring

#print axioms smallA
#print axioms smallB
#print axioms split
#print axioms shells
end OrbWinding
