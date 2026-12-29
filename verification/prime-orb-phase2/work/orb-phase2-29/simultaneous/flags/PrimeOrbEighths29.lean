import PrimeOrbFlagWindow29

/-!
# Two-strip arithmetic with eight columns per five bits

Round the four short radii down separately. The strip lengths
are exact integer multiples of (4^i/2^w)/32.
-/
namespace PrimeOrb.Eighths
open Finset PrimeOrb.Flags
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

variable {r w a i e u : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

def factor (a : ℕ) : ℕ :=
  if a = 1 then 852 else if a = 3 then 1462 else if a = 5 then 1606 else if a = 7 then 1653 else
  if a = 9 then 1841 else if a = 11 then 2416 else if a = 13 then 2604 else 3214
def count (a : ℕ) : ℕ :=
  if a = 1 then 33 else if a = 3 then 48 else if a = 5 then 52 else if a = 7 then 60 else
  if a = 9 then 67 else if a = 11 then 78 else if a = 13 then 85 else 123

theorem rate {d : Fin r → ℕ} (hs : Bound S d 5 16 a) (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15) :
    Rate 5 16 a (factor a) S d := by
  have a1 := cap hs 1
  have a2 := cap hs 2
  have a3 := cap hs 3
  have a4 := cap hs 4
  unfold Rate
  rw [first]
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [adjust,factor] at a1 a2 a3 a4 ⊢ <;> omega

def Budget (n p q m : ℕ) : Prop :=
  0 < m ∧ m ≤ n ∧ 1000*(p*m+m) ≤ 995*n ∧
    1000*(q+p*m*(m+1)+m*m) ≤ 1999*n*m

theorem costs {n x p q : ℕ} (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15) (hp : 0 < x)
    (hn : 2^5*4^(3+1)*x ≤ n)
    (hl : 1000*q ≤ factor a*2^5*n*x) (hr : 1000*4*2^5*x*p ≤ factor (16-a)*n) :
    Budget n p q (count a*x) := by
  have hs := Nat.mul_le_mul_right x hn
  have ht := Nat.mul_le_mul_right x hr
  have hx : n ≤ n*x := Nat.le_mul_of_pos_right n hp
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [Budget,factor,count] at hn hl hr hs ht ⊢ <;>
    repeat' first | constructor | linarith only [hp,hn,hl,hr,hs,ht,hx]

def Fits (v : Fin r → ℕ) (w : ℕ) : Prop :=
  ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧
    1000*(p v w i*m+m) ≤ 995*2^w ∧
    1000*(q v i+p v w i*m*(m+1)+m*m) ≤ 1999*2^w*m

theorem fit (hv : ∀ j, v j ≤ w) (he : 3 ≤ e) (hu : 5 ≤ u)
    (h : Window v w 5 16 e u) : Fits v w := by
  obtain ⟨S,i,a,g,o,low,high⟩ := h
  have lt := g.lt
  have ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
  have hb : 16-a = 1 ∨ 16-a = 3 ∨ 16-a = 5 ∨ 16-a = 7 ∨ 16-a = 9 ∨ 16-a = 11 ∨ 16-a = 13 ∨ 16-a = 15 := by omega
  have l := left_cost g (by decide) (by decide) (rate g.left ha) (by omega : 5 ≤ w) (by omega)
  have h := right_cost g (by decide) (by decide) (rate g.right hb) (by omega) (by omega) hv
  obtain ⟨x,xp,xn,xl,xr⟩ := Flags.normalize (u := 5) (e := 3) (by omega) (by omega) l h
  exact ⟨i,count a*x,costs ha xp xn xl xr⟩

theorem schedule (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 5*r+97 ≤ 8*w) :
    Fits v w ∨ Fits (fun j => w-v j) w := by
  rcases orient (A := 5) (B := 16) (e := 3) (u := 5)
      (by decide) v hv (by omega) with h|h
  · exact Or.inl (fit hv (by decide) (by decide) h)
  · exact Or.inr (fit (fun _ => Nat.sub_le ..) (by decide) (by decide) h)

end PrimeOrb.Eighths
#print axioms PrimeOrb.Eighths.rate
#print axioms PrimeOrb.Eighths.costs
#print axioms PrimeOrb.Eighths.schedule

