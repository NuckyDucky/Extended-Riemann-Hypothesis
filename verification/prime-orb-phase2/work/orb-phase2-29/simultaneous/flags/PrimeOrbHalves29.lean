import PrimeOrbFlagWindow29

/-!
# Two-strip arithmetic with three columns per two bits

The smaller side uses the exact zero at the first radius.
The integer strip lengths are 11/8, 2 and 5/2 times 4^i/2^w.
-/
namespace PrimeOrb.Halves
open Finset PrimeOrb.Flags
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

variable {r w a i e u : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

def factor (a : ℕ) : ℕ := if a = 1 then 870 else if a = 3 then 1660 else 2600
def count (a : ℕ) : ℕ := if a = 1 then 11 else if a = 3 then 16 else 20

theorem rate {d : Fin r → ℕ} (hs : Bound S d 2 6 a) (ha : a = 1 ∨ a = 3 ∨ a = 5) :
    Rate 2 6 a (factor a) S d := by
  have a1 := cap hs 1
  have a2 := cap hs 2
  have a3 := cap hs 3
  have a4 := cap hs 4
  have af : a = 1 → PrimeOrb.Sides.visits S d 1 = 0 := by
    intro h
    exact head hs (by omega)
  unfold Rate
  rw [first]
  rcases ha with rfl|rfl|rfl <;>
    norm_num [adjust,factor] at a1 a2 a3 a4 af ⊢ <;> omega

def Budget (n p q m : ℕ) : Prop :=
  0 < m ∧ m ≤ n ∧ 100*(p*m+m) ≤ 95*n ∧
    100*(q+p*m*(m+1)+m*m) ≤ 199*n*m

theorem costs {n x p q : ℕ} (ha : a = 1 ∨ a = 3 ∨ a = 5) (hp : 0 < x)
    (hn : 2^3*4^(2+1)*x ≤ n)
    (hl : 1000*q ≤ factor a*2^3*n*x) (hr : 1000*4*2^3*x*p ≤ factor (6-a)*n) :
    Budget n p q (count a*x) := by
  have hs := Nat.mul_le_mul_right x hn
  have ht := Nat.mul_le_mul_right x hr
  have hx : n ≤ n*x := Nat.le_mul_of_pos_right n hp
  rcases ha with rfl|rfl|rfl <;>
    norm_num [Budget,factor,count] at hn hl hr hs ht ⊢ <;>
    repeat' first | constructor | linarith only [hp,hn,hl,hr,hs,ht,hx]

def Fits (v : Fin r → ℕ) (w : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧
    100*(p v w i*m+m) ≤ 95*2^w ∧
    100*(q v i+p v w i*m*(m+1)+m*m) ≤ 199*2^w*m

theorem fit (hv : ∀ j, v j ≤ w) (he : 2 ≤ e) (hu : 3 ≤ u)
    (h : Window v w 2 6 e u) : Fits v w := by
  obtain ⟨S,i,a,g,o,low,high⟩ := h
  have lt := g.lt
  have ha : a = 1 ∨ a = 3 ∨ a = 5 := by omega
  have hb : 6-a = 1 ∨ 6-a = 3 ∨ 6-a = 5 := by omega
  have l := left_cost g (by decide) (by decide) (rate g.left ha) (by omega : 5 ≤ w) (by omega)
  have h := right_cost g (by decide) (by decide) (rate g.right hb) (by omega) (by omega) hv
  obtain ⟨x,xp,xn,xl,xr⟩ := Flags.normalize (u := 3) (e := 2) (by omega) (by omega) l h
  exact ⟨i,count a*x,costs ha xp xn xl xr⟩

theorem schedule (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+52 ≤ 3*w) :
    Fits v w ∨ Fits (fun j => w-v j) w := by
  rcases orient (A := 2) (B := 6) (e := 4) (u := 8)
      (by decide) v hv (by omega) with h|h
  · exact Or.inl (fit hv (by decide) (by decide) h)
  · exact Or.inr (fit (fun _ => Nat.sub_le ..) (by decide) (by decide) h)

theorem tight (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 2*r+25 ≤ 3*w) :
    Fits v w ∨ Fits (fun j => w-v j) w := by
  rcases orient (A := 2) (B := 6) (e := 2) (u := 3)
      (by decide) v hv (by omega) with h|h
  · exact Or.inl (fit hv (by decide) (by decide) h)
  · exact Or.inr (fit (fun _ => Nat.sub_le ..) (by decide) (by decide) h)

end PrimeOrb.Halves
#print axioms PrimeOrb.Halves.rate
#print axioms PrimeOrb.Halves.costs
#print axioms PrimeOrb.Halves.schedule
#print axioms PrimeOrb.Halves.tight
