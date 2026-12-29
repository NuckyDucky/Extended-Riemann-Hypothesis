import PrimeOrbSmallCut29

/-!
# Positive integer combinations of the two ordered cylinder estimates

A proposed failure pays every cut and every reflected cut. Split on how
many widths fall into an end interval. In each branch the certificate
combines those lower bounds with the known end count. Check each possible
width against a common cap, then compare the total cap to the bill.

All parameters are natural numbers. The external search for useful weights
does not enter the proof.
-/
noncomputable section
namespace PrimeOrb.SmallCut
open Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {w : ℕ}

abbrev Ticket := Bool × ℕ × ℕ

def entry (w j : ℕ) (rev : Bool) (v : ℕ) : ℕ :=
  if (if rev then w-v else v) < j then 1 else 0

def tally (t : Fin (w+2) → Term w) (j : ℕ) (rev : Bool) :=
  ∑ i, entry w j rev (t i).v

theorem complement (t : Fin (w+2) → Term w) (j : ℕ) (rev : Bool) :
    tally t j rev + tally t (w+1-j) (!rev) = w+2 := by
  unfold tally
  rw [← sum_add_distrib]
  have same (i : Fin (w+2)) : entry w j rev (t i).v + entry w (w+1-j) (!rev) (t i).v = 1 := by
    have := (t i).width
    cases rev <;> simp only [entry,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      <;> split_ifs <;> omega
  simp [same]

def amount (w : ℕ) : List Ticket → ℕ
  | [] => 0
  | (_,m,c)::xs => c * (2^w * min m (2^w)) + amount w xs

def weight (w v : ℕ) : List Ticket → ℕ
  | [] => 0
  | (s,m,c)::xs => c * charge w (min m (2^w)) (if s then w-v else v) + weight w v xs

theorem total (hw : 3 ≤ w) (hu : w ≤ 12) (t : Fin (w+2) → Term w)
    (ht : ∀ i, Binary (t i)) (bad : ¬ Separates 33 t) (l : List Ticket) :
    amount w l ≤ ∑ i, weight w (t i).v l := by
  induction l with
  | nil => simp [amount,weight]
  | cons x l ih =>
    obtain ⟨s,m,c⟩ := x
    simp only [amount,weight,sum_add_distrib,← mul_sum]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_left
    have h := floor_cost hw hu t ht bad (min m (2^w)) (min_le_right ..)
    cases s
    · exact h.1
    · exact h.2

theorem certificate (hw : 3 ≤ w) (hu : w ≤ 12) (t : Fin (w+2) → Term w)
    (ht : ∀ i, Binary (t i)) (bad : ¬ Separates 33 t)
    (l : List Ticket) (j : ℕ) (rev : Bool) (a b cap lo hi : ℕ)
    (left : lo ≤ tally t j rev) (right : hi ≤ tally t j true)
    (bound : ∀ v : Fin (w+1), weight w v.val l + a * entry w j rev v.val +
      b * entry w j true v.val ≤ cap)
    (gap : (w+2)*cap < amount w l + a*lo + b*hi) : False := by
  have h (i : Fin (w+2)) := bound ⟨(t i).v, by have := (t i).width; omega⟩
  have all := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at all
  exact gap.not_ge ((Nat.add_le_add (Nat.add_le_add (total hw hu t ht bad l)
    (Nat.mul_le_mul_left a left)) (Nat.mul_le_mul_left b right)).trans all)

theorem at6 (t : Fin 8 → Term 6) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 3 ≤ tally t 2 false
  · by_cases h : 3 ≤ tally t 2 true
    · exact certificate (w := 6) (by decide) (by decide) t ht bad
        [(true,3,908), (true,64,17), (false,3,344), (false,4,313), (false,64,17)]
        2 false 60104 60104 102336 3 3 l h (by decide +kernel) (by decide +kernel)
    · have ch : 6 ≤ tally t 5 false := by
        have := complement t 2 true
        norm_num at this
        omega
      exact certificate (w := 6) (by decide) (by decide) t ht bad
        [(true,3,6), (true,49,1), (true,2,13), (false,45,5)]
        5 false 3600 0 5200 6 0 ch (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 6 ≤ tally t 5 true := by
      have := complement t 2 false
      norm_num at this
      omega
    exact certificate (w := 6) (by decide) (by decide) t ht bad
      [(true,45,5), (false,2,13), (false,49,1), (false,3,6)]
      5 true 3600 0 5200 6 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at7 (t : Fin 9 → Term 7) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 5 ≤ tally t 4 false
  · exact certificate (w := 7) (by decide) (by decide) t ht bad
      [(false,99,1), (true,114,1), (false,4,26), (false,5,68), (false,98,4), (true,17,5)]
      4 false 17723 0 25728 5 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 5 ≤ tally t 4 true := by
      have := complement t 4 false
      norm_num at this
      omega
    exact certificate (w := 7) (by decide) (by decide) t ht bad
      [(true,99,2), (true,98,14), (false,17,17), (true,4,83), (false,114,3), (true,5,220)]
      4 true 57600 0 83184 5 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at8 (t : Fin 10 → Term 8) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 4 ≤ tally t 3 false
  · exact certificate (w := 8) (by decide) (by decide) t ht bad
      [(false,197,8), (true,197,2), (true,3,360), (false,11,123), (false,10,27), (false,196,2), (true,2,277), (true,196,1)]
      3 false 141785 0 204879 4 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 7 ≤ tally t 6 true := by
      have := complement t 3 false
      norm_num at this
      omega
    exact certificate (w := 8) (by decide) (by decide) t ht bad
      [(true,240,4), (true,239,1), (true,34,35), (false,2,138), (false,13,17), (false,39,3), (false,209,1), (false,210,1)]
      6 true 115200 0 167696 7 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at9 (t : Fin 11 → Term 9) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 4 ≤ tally t 3 false
  · exact certificate (w := 9) (by decide) (by decide) t ht bad
      [(false,25,91), (true,6,402), (true,5,235), (false,4,528), (false,409,9), (false,5,5), (false,80,6), (true,394,3)]
      3 false 567138 0 819072 4 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 8 ≤ tally t 7 true := by
      have := complement t 3 false
      norm_num at this
      omega
    exact certificate (w := 9) (by decide) (by decide) t ht bad
      [(true,477,25), (true,476,16), (false,25,182), (false,80,12), (false,4,865), (true,2,1309), (false,409,18), (false,5,116), (true,68,279)]
      7 true 3686400 0 5326145 8 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at10 (t : Fin 12 → Term 10) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 4 ≤ tally t 3 false
  · exact certificate (w := 10) (by decide) (by decide) t ht bad
      [(false,789,5), (true,789,2), (true,12,485), (true,11,152), (false,788,5), (false,10,153), (false,3,247), (false,48,125), (false,2,2026), (true,788,1)]
      3 false 2268554 0 3278848 4 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 9 ≤ tally t 8 true := by
      have := complement t 3 false
      norm_num at this
      omega
    exact certificate (w := 10) (by decide) (by decide) t ht bad
      [(true,137,58), (true,136,12), (true,956,10), (true,3,720), (false,2,213), (false,10,76), (false,789,3), (false,48,63), (false,788,2), (false,3,443)]
      8 true 3686400 0 5331920 9 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at11 (t : Fin 13 → Term 11) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 4 ≤ tally t 3 false
  · exact certificate (w := 11) (by decide) (by decide) t ht bad
      [(false,1578,6), (true,1578,2), (true,29,199), (true,28,224), (true,4,2133), (false,5,2351), (false,93,127), (false,22,61), (false,92,11), (false,1577,4), (true,1577,1)]
      3 false 9074215 0 13108352 4 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 10 ≤ tally t 9 true := by
      have := complement t 3 false
      norm_num at this
      omega
    exact certificate (w := 11) (by decide) (by decide) t ht bad
      [(true,1911,3), (true,274,35), (false,5,588), (false,92,3), (true,5,500), (false,93,32), (true,6,100), (false,22,15), (false,1577,1), (false,1578,1), (true,1912,2)]
      9 true 7372800 0 10649600 10 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

theorem at12 (t : Fin 14 → Term 12) (ht : ∀ i, Binary (t i)) : Separates 33 t := by
  by_contra bad
  by_cases l : 4 ≤ tally t 3 false
  · exact certificate (w := 12) (by decide) (by decide) t ht bad
      [(false,3156,3), (true,3156,1), (true,3,1600), (true,49,170), (true,48,149), (true,2,3200), (false,10,218), (false,11,982), (false,181,39), (false,3155,2), (false,180,36)]
      3 false 18148431 0 26214912 4 0 l (Nat.zero_le _) (by decide +kernel) (by decide +kernel)
  · have cl : 11 ≤ tally t 10 true := by
      have := complement t 3 false
      norm_num at this
      omega
    exact certificate (w := 12) (by decide) (by decide) t ht bad
      [(true,3820,10), (true,548,69), (true,12,929), (true,2,2032), (false,2,2399), (false,11,563), (false,42,66), (false,3155,2), (false,192,64), (false,12,262), (false,3156,3)]
      10 true 58982400 0 85236816 11 0 cl (Nat.zero_le _) (by decide +kernel) (by decide +kernel)

end PrimeOrb.SmallCut
end
#print axioms PrimeOrb.SmallCut.at6
#print axioms PrimeOrb.SmallCut.at7
#print axioms PrimeOrb.SmallCut.at8
#print axioms PrimeOrb.SmallCut.at9
#print axioms PrimeOrb.SmallCut.at10
#print axioms PrimeOrb.SmallCut.at11
#print axioms PrimeOrb.SmallCut.at12
