import PrimeOrbJoint29

/-! # Minimum size when the width pair is fixed across all placements -/

namespace PrimeOrb.PatchGap.Joint
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

variable {N k j r e x y : ℕ}

def sites (k j : ℕ) : ℕ :=
  if 2*k < j+6 then 4
  else if k%2=0 ∧ j+6=2*k then 4*k-8
  else if k < j+3+(k-1)%2 then 4*k-7
  else 4*k-6

private def Win (k j e x y : ℕ) : Prop :=
  k*(x+y)+e*y < (x+1)*(y+1)+j+(x+y)+e*x

private theorem test (hk : k=2*r+e+1) :
    2*((r+e)*y+r*x) < (x+1)*(y+1)+j ↔ Win k j e x y := by
  unfold Win
  rw [hk]
  constructor <;> intro h <;> linarith only [h]

private theorem am (p q : ℕ) : 2*p*q ≤ p*p+q*q := by
  rcases le_total p q with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (z*z)]
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (z*z)]

private theorem short {p q : ℕ} (hj : j+6 ≤ 2*k) (he : e ≤ 1)
    (w : Win k j e (p+1) (q+1)) (hs : p+q+12 ≤ 4*k) :
    p+q+12 = 4*k ∧ e=1 ∧ j+6=2*k := by
  unfold Win at w
  have h₁ := Nat.mul_le_mul_left (p+q) hs
  have h₂ := am p (q+2*e)
  have e1 : e=1 := by
    by_contra ne
    have e0 : e = 0 := by omega
    subst e
    linarith only [h₁,h₂,w,hj]
  subst e
  have tight : j+6=2*k := by
    by_contra ne
    linarith only [h₁,h₂,w,show j+7 ≤ 2*k by omega]
  refine ⟨?_,rfl,tight⟩
  by_contra ne
  have h₄ := Nat.mul_le_mul_left (p+q) (show p+q+13 ≤ 4*k by omega)
  have small : p+q < 4 := by linarith only [h₄,h₂,w,hj]
  have hk : 4 ≤ k := by omega
  have h₅ := Nat.mul_le_mul_left (p+q) hk
  rcases (show q=0 ∨ p ≤ 2 by omega) with h|h
  · subst q
    linarith only [h₅,w,hj,Nat.zero_le p]
  · linarith only [h₅,w,hj,Nat.mul_le_mul_right q h]

private theorem odd_test (hk : 3 ≤ k) (hn : N+7=4*k) (e : ℕ) :
    Win k j e (left N e) (right N e) ↔ k < j+3+e := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hk
  have h₁ : left N e=2*t+2 := by unfold left; split <;> omega
  have h₂ : right N e=2*t+1 := by unfold right; omega
  unfold Win
  rw [h₁,h₂,ht]
  constructor <;> intro h <;> linarith only [h]

theorem lower (h : Screens N k j) : sites k j ≤ N := by
  have hn : 4 ≤ N := by
    by_contra! small
    have := h (k+1) 0 (by
      intro p
      have := p.ab
      have := p.bc
      have := p.cd
      have := p.bound
      omega)
    omega
  unfold sites
  split
  · exact hn
  next hh =>
    let e := (k-1)%2
    have he : e ≤ 1 := by unfold e; omega
    obtain ⟨hx,hy,hs,opt⟩ := choice hn he
    have w : Win k j e (left N e) (right N e) :=
      (test (by unfold e; omega : k=2*((k-1)/2)+e+1)).mp
        ((formula hn (by omega : 0<k)).mp h)
    rcases (show N+8 ≤ 4*k ∨ N+7=4*k ∨ 4*k ≤ N+6 by omega) with a|a|a
    · obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (show 1 ≤ left N e from hx)
      obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ right N e from hy)
      rw [hp,hq,add_comm 1 p,add_comm 1 q] at w
      obtain ⟨le,par,eq⟩ := short (by omega : j+6≤2*k) he w (by omega)
      unfold e at par
      split <;> omega
    · have b := (odd_test (by omega : 3 ≤ k) a e).mp w
      unfold e at b
      split_ifs <;> omega
    · split_ifs <;> omega

theorem attain (k j : ℕ) : Screens (sites k j) k j := by
  unfold sites
  by_cases h : 2*k < j+6
  · rw [ite_eq_left h]
    exact fun u v z => Minimum.square.mpr h u v (z _)
  rw [ite_eq_right h]
  have hk : 3 ≤ k := by omega
  let e := (k-1)%2
  have he : e ≤ 1 := by unfold e; omega
  have hr : k=2*((k-1)/2)+e+1 := by unfold e; omega
  by_cases h₁ : k%2=0 ∧ j+6=2*k
  · rw [ite_eq_left h₁]
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    have hx : 0 < 2*t+4 := by omega
    have hy : 0 < 2*t+2 := by omega
    have hN : 2*t+4+(2*t+2)+2=4*k-8 := by omega
    have ep : e=1 := by unfold e; omega
    apply (threshold hr he hx hy hN (by unfold Optimal; omega)).mpr
    apply (test hr).mpr
    unfold Win
    rw [ht,ep]
    linarith only [h₁.2,ht]
  rw [ite_eq_right h₁]
  by_cases h₂ : k < j+3+(k-1)%2
  · rw [ite_eq_left h₂]
    have hN : 4 ≤ 4*k-7 := by omega
    obtain ⟨hx,hy,hs,opt⟩ := choice hN he
    apply (threshold hr he hx hy hs opt).mpr
    apply (test hr).mpr
    exact (odd_test hk (by omega : 4*k-7+7=4*k) e).mpr h₂
  rw [ite_eq_right h₂]
  have hsize : Minimum.sites k j = 4*k-6 := by unfold Minimum.sites; split <;> omega
  rw [← hsize]
  obtain ⟨p,hp⟩ := Minimum.attain k j
  exact fun u v z => hp u v (z _)

theorem least (k j : ℕ) :
    IsLeast {n : ℕ | Screens n k j} (sites k j) :=
  ⟨attain k j,fun _ h => lower h⟩

theorem even_saving (hk : 4 ≤ k) (par : k%2=0) (hj : j+6=2*k) :
    IsLeast {n : ℕ | Screens n k j} (4*k-8) ∧
      ∀ n, n < 4*k-6 → ∀ p : Quad n, ¬ Minimum.Detects p k j := by
  have eq : sites k j = 4*k-8 := by unfold sites; split_ifs <;> omega
  refine ⟨eq ▸ least k j,?_⟩
  intro n hn p h
  have := Minimum.lower p h
  unfold Minimum.sites at this
  split at this <;> omega

end PrimeOrb.PatchGap.Joint

#print axioms PrimeOrb.PatchGap.Joint.least
#print axioms PrimeOrb.PatchGap.Joint.even_saving
