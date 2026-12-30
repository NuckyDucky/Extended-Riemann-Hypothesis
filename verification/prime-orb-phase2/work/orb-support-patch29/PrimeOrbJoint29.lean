import PrimeOrbMinimum29
import Mathlib.Tactic.Linarith

/-!
# One list tested at several placements of fixed size

Here a width pair must pass every placement before it is accepted.
The two extremal placements have gaps (1,1,x,y) and (1,1,y,x).
All widths are arbitrary naturals, independent of any bundled term.
-/

namespace PrimeOrb.PatchGap.Joint
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Minimum

variable {N k j r e x y : ℕ}

def Screens (N k j : ℕ) : Prop :=
  ∀ u v : ℕ, (∀ p : Quad N, Pass p k j u v) → u+v ≤ k

def corner (hx : 0 < x) (hy : 0 < y) (hn : x+y+2 = N) : Quad N :=
  ⟨0, 1, 2, x+2, by decide, by decide, by omega, by omega⟩

private theorem values (hx : 0 < x) (hy : 0 < y) (hn : x+y+2 = N) :
    let p := corner hx hy hn
    A p = 1 ∧ B p = 1 ∧ C p = x ∧ D p = y := by
  dsimp [A,B,C,D,corner]
  omega

/-- Exact comparison at one bit beyond budget, with both coordinates positive. -/
theorem boundary (p : Quad N) {a b : ℕ} (hk : k = a+b+1) :
    Pass p k j (a+1) (b+1) ↔
      (A p+C p)*(B p+D p)+j ≤ 2*(a*(B p*D p)+b*(A p*C p)) := by
  obtain ⟨hh,hv,hc⟩ := gaps p
  have h₁ := congrArg (fun z : ℕ => a*z) hh
  have h₂ := congrArg (fun z : ℕ => b*z) hv
  unfold Pass
  rw [hk]
  constructor <;> intro h <;> linarith only [h₁,h₂,hc,h]

private theorem prod (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a+b ≤ a*b+1 := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from ha)
  rw [hs]
  have h' := Nat.mul_le_mul_left s hb
  rw [add_mul,one_mul]
  omega

/-- The optimal opposite sums differ by about twice the parity correction. -/
def Optimal (e x y : ℕ) : Prop :=
  y ≤ x ∧ (x+y = 2 ∨ (x ≤ y+2*e+1 ∧ y+2*e ≤ x+1))

private theorem extremum {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (opt : Optimal e x y) (hn : s+t=x+y) :
    (s+1)*(t+1) + 2*e*y ≤ (x+1)*(y+1) + 2*e*t := by
  rcases opt.2 with h | ⟨h₁,h₂⟩
  · rw [show s=x by omega, show t=y by omega]
  rcases lt_trichotomy s x with h | h | h
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ x from h)
    have h' : t = y+(1+z) := by omega
    have h'' := Nat.mul_le_mul_right (1+z) (show s ≤ y+2*e by omega)
    rw [h',hz]
    linarith only [h'']
  · rw [h,show t=y by omega]
  · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ s from h)
    have h' : y = t+(1+z) := by omega
    have h'' := Nat.mul_le_mul_right (1+z) (show t+2*e ≤ x by omega)
    rw [h',hz]
    linarith only [h'']

/-- If the extremal test fails, the same balanced illegal pair works everywhere. -/
theorem evades (hk : k=2*r+e+1) (hx : 0 < x) (hy : 0 < y) (hn : x+y+2=N)
    (opt : Optimal e x y) (fail : (x+1)*(y+1)+j ≤ 2*((r+e)*y+r*x))
    (p : Quad N) : Pass p k j (r+e+1) (r+1) := by
  apply (boundary p (by omega : k=r+e+r+1)).mpr
  obtain ⟨ha,hb,hc,hd⟩ := positive p
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A p+C p by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ B p+D p by omega)
  have len : A p+C p+(B p+D p)=N := by
    have := p.ab
    have := p.bc
    have := p.cd
    have := p.bound
    unfold A B C D
    omega
  have st : s+t=x+y := by omega
  have peak := extremum (by omega : 0<s) (by omega : 0<t) hx hy opt st
  have ps := prod _ _ ha hc
  have pt := prod _ _ hb hd
  have h₁ := Nat.mul_le_mul_left r (show s ≤ A p*C p by omega)
  have h₂ := Nat.mul_le_mul_left (r+e) (show t ≤ B p*D p by omega)
  have h₃ := congrArg (fun z : ℕ => r*z) st
  rw [hs,ht]
  linarith only [peak,fail,h₁,h₂,h₃]

private theorem sorted_cost {u v a b H V : ℕ}
    (h : a+b ≤ u+v) (ha : a ≤ u) (hV : V ≤ H) :
    a*H+b*V ≤ u*H+v*V := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hV
  linarith only [Nat.mul_le_mul_right V h, Nat.mul_le_mul_right z ha]

/-- The larger width is tested against the more expensive orientation. -/
theorem two (hk : k=2*r+e+1) (he : e ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hn : x+y+2=N) (hxy : y ≤ x) (hit : 2*((r+e)*y+r*x) < (x+1)*(y+1)+j)
    {u v : ℕ} (h : Pass (corner hx hy hn) k j u v)
    (g : Pass (corner hy hx (by omega : y+x+2=N)) k j u v) : u+v ≤ k := by
  by_contra! large
  rcases le_total v u with huv | huv
  · let p := corner hx hy hn
    obtain ⟨ha,hb,hc,hd⟩ := values hx hy hn
    obtain ⟨hh,hv,_⟩ := gaps p
    change A p = 1 at ha
    change B p = 1 at hb
    change C p = x at hc
    change D p = y at hd
    rw [hb,hd,one_mul] at hh
    rw [ha,hc,one_mul] at hv
    have b : Pass p k j (r+e+1) (r+1) := by
      apply le_trans _ h
      apply Nat.add_le_add_right
      exact sorted_cost (by omega) (by omega) (by omega : p.vert potential ≤ p.horiz potential)
    have z := (boundary p (by omega : k=r+e+r+1)).mp b
    rw [ha,hb,hc,hd,one_mul,one_mul,add_comm 1 x,add_comm 1 y] at z
    exact Nat.not_lt_of_ge z hit
  · have hN : y+x+2=N := by omega
    let p := corner hy hx hN
    obtain ⟨ha,hb,hc,hd⟩ := values hy hx hN
    obtain ⟨hh,hv,_⟩ := gaps p
    change A p = 1 at ha
    change B p = 1 at hb
    change C p = y at hc
    change D p = x at hd
    rw [hb,hd,one_mul] at hh
    rw [ha,hc,one_mul] at hv
    have b : Pass p k j (r+1) (r+e+1) := by
      apply le_trans _ g
      apply Nat.add_le_add_right
      rw [add_comm,add_comm (u*_)]
      exact sorted_cost (by omega) (by omega) (by omega : p.horiz potential ≤ p.vert potential)
    have z := (boundary p (by omega : k=r+(r+e)+1)).mp b
    rw [ha,hb,hc,hd,one_mul,one_mul,add_comm 1 x,add_comm 1 y,
      mul_comm (y+1), add_comm (r*x)] at z
    exact Nat.not_lt_of_ge z hit

theorem threshold (hk : k=2*r+e+1) (he : e ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hn : x+y+2=N) (opt : Optimal e x y) :
    Screens N k j ↔ 2*((r+e)*y+r*x) < (x+1)*(y+1)+j := by
  constructor
  · intro h
    by_contra! miss
    have := h _ _ (evades hk hx hy hn opt miss)
    omega
  · intro hit u v h
    exact two hk he hx hy hn opt.1 hit (h _) (h _)

/-- Choose the maximizing gaps explicitly for every number of sites. -/
def left (N e : ℕ) : ℕ :=
  (N-1)/2 + if 4 < N ∧ N%2=0 then e else 0

def right (N e : ℕ) : ℕ := N-2-left N e

theorem choice (hn : 4 ≤ N) (he : e ≤ 1) :
    0 < left N e ∧ 0 < right N e ∧ left N e + right N e + 2 = N ∧
      Optimal e (left N e) (right N e) := by
  unfold Optimal right left
  split <;> omega

theorem formula (hn : 4 ≤ N) (hk : 0 < k) :
    let r := (k-1)/2
    let e := (k-1)%2
    let x := left N e
    let y := right N e
    Screens N k j ↔ 2*((r+e)*y+r*x) < (x+1)*(y+1)+j := by
  have he : (k-1)%2 ≤ 1 := by omega
  obtain ⟨hx,hy,hN,opt⟩ := choice hn he
  exact threshold (by omega : k=2*((k-1)/2)+(k-1)%2+1) he hx hy hN opt

/-- The same candidate and list must serve both tests. All other constraints
on the candidate are allowed and can couple arbitrary rows. -/
theorem joint_list {α : Type*} {ι : α → Type*} (P : α → Prop)
    (U V : (a : α) → ι a → ℕ)
    (hk : k=2*r+e+1) (he : e ≤ 1) (hj : j ≤ 2*k) (hx : 0 < x) (hy : 0 < y)
    (hn : x+y+2=N) (hxy : y ≤ x) (hit : 2*((r+e)*y+r*x) < (x+1)*(y+1)+j) :
    (∃ a, P a ∧ ∀ i, Pass (corner hx hy hn) k j (U a i) (V a i) ∧
      Pass (corner hy hx (by omega : y+x+2=N)) k j (U a i) (V a i)) ↔
      ∃ a, P a ∧ ∀ i, U a i + V a i ≤ k := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,fun i => two hk he hx hy hn hxy hit (h i).1 (h i).2⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,fun i => ⟨legal _ hj (h i),legal _ hj (h i)⟩⟩

end PrimeOrb.PatchGap.Joint

#print axioms PrimeOrb.PatchGap.Joint.evades
#print axioms PrimeOrb.PatchGap.Joint.two
#print axioms PrimeOrb.PatchGap.Joint.threshold
#print axioms PrimeOrb.PatchGap.Joint.formula
#print axioms PrimeOrb.PatchGap.Joint.joint_list
