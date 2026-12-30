import PrimeOrbHighSides29
import PrimeOrbEighths29

/-!
# Two strips for eighteen columns per eleven bits

A singleton gives zero visits at distance zero in every phase below
eleven. All remaining phases need only five integral radii. Reuse the
eight-fifths strip budget without changing either height constant.
-/
namespace PrimeOrb.Eighteenths
open Finset PrimeOrb.Flags
open PrimeOrb.Eighths (Fits Budget)
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500

variable {r w a b : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

/-- Round upwards on each of the seven intervals. -/
def bucket (a : ℕ) : ℕ :=
  if a ≤ 9 then 9 else if a ≤ 11 then 11 else if a ≤ 13 then 13 else
  if a ≤ 21 then 21 else if a ≤ 23 then 23 else if a ≤ 25 then 25 else 35

def factor (a : ℕ) : ℕ :=
  if a = 9 then 1043 else if a = 11 then 1616 else if a = 13 then 1651 else
  if a = 21 then 1852 else if a = 23 then 2416 else if a = 25 then 2461 else 3366

def count (a : ℕ) : ℕ :=
  if a = 9 then 512 else if a = 11 then 800 else if a = 13 then 840 else
  if a = 21 then 1024 else if a = 23 then 1220 else if a = 25 then 1220 else 1536

theorem ceiling (ha : a ≤ 35) : a ≤ bucket a := by
  unfold bucket
  split_ifs <;> omega

theorem pair (ha : a < 36) (ho : a%2 = 1) :
    (bucket a = 9 ∧ bucket (36-a) = 35) ∨
    (bucket a = 11 ∧ bucket (36-a) = 25) ∨
    (bucket a = 13 ∧ bucket (36-a) = 23) ∨
    (bucket a = 21 ∧ bucket (36-a) = 21) ∨
    (bucket a = 23 ∧ bucket (36-a) = 13) ∨
    (bucket a = 25 ∧ bucket (36-a) = 11) ∨
    (bucket a = 35 ∧ bucket (36-a) = 9) := by
  unfold bucket
  split_ifs <;> omega

theorem first_radius {d : Fin r → ℕ} (hs : Bound S d 11 36 a) :
    11 * PrimeOrb.Sides.visits S d 1 ≤ a := by
  let T := S.filter (fun j => d j = 0)
  have z : ∑ j ∈ T, d j = 0 :=
    sum_eq_zero fun j hj => (mem_filter.mp hj).2
  have v : PrimeOrb.Sides.visits S d 1 = (T.card:ℤ) := by
    have f (j : Fin r) : PrimeOrb.Occupancy.tent 1 (d j) =
        if d j = 0 then 1 else 0 := by
      unfold PrimeOrb.Occupancy.tent
      split <;> omega
    simp only [PrimeOrb.Sides.visits,f,← sum_filter,T,sum_const,nsmul_eq_mul,mul_one]
  rw [v]
  have h := hs T (filter_subset ..)
  rw [z,mul_zero,zero_add,pow_two,← mul_assoc] at h
  by_cases ht : T.card = 0
  · simp [ht]
  · exact_mod_cast le_of_mul_le_mul_right h (Nat.pos_of_ne_zero ht)

theorem rate {d : Fin r → ℕ} (hs : Bound S d 11 36 a) (ha : a ≤ 35) :
    RadiusSix 11 36 (bucket a) (factor (bucket a)) S d := by
  have h := widen hs (ceiling ha)
  have a1 := first_radius h
  have a2 := cap h 2
  have a3 := cap h 3
  have a4 := cap h 4
  have a5 := cap h 5
  have step := PrimeOrb.Sides.step S d 5
  rw [Flags.first] at step
  norm_num at step
  unfold RadiusSix
  have t : bucket a = 9 ∨ bucket a = 11 ∨ bucket a = 13 ∨ bucket a = 21 ∨
      bucket a = 23 ∨ bucket a = 25 ∨ bucket a = 35 := by
    unfold bucket
    split_ifs <;> omega
  rcases t with eq|eq|eq|eq|eq|eq|eq <;>
    norm_num [eq,adjust,factor] at a1 a2 a3 a4 a5 ⊢ <;> omega

theorem costs {n x p q : ℕ} (ha : a < 36) (ho : a%2 = 1) (hp : 0 < x)
    (hn : 2^9*4^(5+1)*x ≤ n)
    (hl : 1000*q ≤ factor (bucket a)*2^9*n*x)
    (hr : 1000*4*2^9*x*p ≤ factor (bucket (36-a))*n) :
    Budget n p q (count (bucket a)*x) := by
  have hs := Nat.mul_le_mul_right x hn
  have ht := Nat.mul_le_mul_right x hr
  have hx : n ≤ n*x := Nat.le_mul_of_pos_right n hp
  rcases pair ha ho with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;>
    norm_num [l,r,Budget,factor,count] at hn hl hr hs ht ⊢ <;>
    repeat' first | constructor | linarith only [hp,hn,hl,hr,hs,ht,hx]

theorem fit (hv : ∀ j, v j ≤ w) (h : Window v w 11 36 5 9) : Fits v w := by
  obtain ⟨S,i,a,g,o,low,high⟩ := h
  have lt := g.lt
  have pos := g.pos
  have ha : a ≤ 35 := by omega
  have hb : 36-a ≤ 35 := by omega
  have l := leftSix g (by decide) (by decide) (ceiling ha)
    (rate g.left ha) (by omega : 6 ≤ w) (by omega)
  have h := rightSix g (by decide) (by decide) (ceiling hb)
    (rate g.right hb) (by omega) (by omega) hv
  obtain ⟨x,xp,xn,xl,xr⟩ := Flags.normalize (u := 9) (e := 5) low high l h
  exact ⟨i,count (bucket a)*x,costs lt o xp xn xl xr⟩

theorem schedule (v : Fin r → ℕ) (hv : ∀ j, v j ≤ w) (hr : 11*r+361 ≤ 18*w) :
    Fits v w ∨ Fits (fun j => w-v j) w := by
  rcases orient36 (e := 5) (u := 9) v hv (by omega) with h|h
  · exact Or.inl (fit hv h)
  · exact Or.inr (fit (fun _ => Nat.sub_le ..) h)

end PrimeOrb.Eighteenths
#print axioms PrimeOrb.Eighteenths.rate
#print axioms PrimeOrb.Eighteenths.costs
#print axioms PrimeOrb.Eighteenths.schedule
