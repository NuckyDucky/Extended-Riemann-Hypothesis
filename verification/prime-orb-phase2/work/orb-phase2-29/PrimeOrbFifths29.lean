import PrimeOrbOrdered29
import PrimeOrbSplit29

/-!
# Converting a sparse gap to an integer rectangle

A single extra width at the middle is included in the optimization.
Each of the two orientations gives it a cost of at least half the alphabet.
The real list can spend that saving on the diagonal of the triangle and
on rounding the number of letters. No additional column is assumed.
-/
noncomputable section
namespace PrimeOrb.Ordered
open Sides Finset FieldTarget FieldTarget.AxisTables FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
attribute [local instance 2000] instDecidableEqFin
set_option linter.concreteInstances false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {w r i a k : ℕ} {v : Fin r → ℕ} {S : Finset (Fin r)}

def Pays (a l m : ℕ) : Prop :=
  0 < m ∧ m ≤ 2*l ∧
  311 * (factor a*l^2 + factor (10-a)*tri m) ≤ 308 * (960*l*m) + 311 * (480*l)

theorem schedule (e : ℕ) (ha : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9)
    (hc : e = 0 → 5 ≤ a) : ∃ m, Pays a (2^e) m := by
  by_cases low : e < 3
  · let f (c n : ℕ) :=
      if c = 0 then (if n = 5 then 1 else 2)
      else if c = 1 then (if n ≤ 3 then 1 else if n ≤ 5 then 2 else 4)
      else (if n ≤ 3 then 3 else if n ≤ 5 then 5 else 8)
    use f e a
    interval_cases e <;> rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      first | omega | (unfold Pays; decide)
  let x := 2^(e-3)
  have hp : 0 < x := by unfold x; positivity
  rw [show 2^e = 8*x by unfold x; rw [show 8 = 2^3 by decide,← pow_add,
    Nat.add_sub_of_le (by omega : 3 ≤ e)]]
  let m := if a ≤ 3 then 6*x else if a ≤ 5 then 11*x else 16*x
  refine ⟨m,?_,?_,?_⟩
  · unfold m; split_ifs <;> omega
  · unfold m; split_ifs <;> omega
  have ht := twice_tri m
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [m,factor] at ht ⊢ <;> nlinarith only [ht,hp,sq_nonneg x]

def fee (w m i v : ℕ) : ℕ :=
  if v ≤ i then 4^v else tri m * 4^(w-v)

theorem total (h : Split v S i a) (hw : 5 ≤ w) (hi : i < w)
    (hv : ∀ j, v j ≤ w) (m : ℕ) :
    480*(∑ j, fee w m i (v j)) ≤ factor a * 4^i +
      tri m * (factor (10-a)*4^(w-(i+1))) := by
  rw [← sum_add_sum_compl S,mul_add]
  apply Nat.add_le_add
  · have eq : (∑ j ∈ S, fee w m i (v j)) = ∑ j ∈ S, (4:ℕ)^v j :=
      sum_congr rfl fun j hj => ite_eq_left (h.low j hj)
    rw [eq]
    exact left_cost h hw hi
  · have eq : (∑ j ∈ Sᶜ, fee w m i (v j)) = tri m * ∑ j ∈ Sᶜ, (4:ℕ)^(w-v j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => ite_eq_right (Nat.not_le.mpr (h.high j hj))
    rw [eq,mul_left_comm]
    exact Nat.mul_le_mul_left _ (right_cost h hw hi hv)

theorem choose_rectangle (hv : ∀ j, v j ≤ w) (h : Upper v w) (hw : 5 ≤ w) :
    ∃ i m : ℕ, 0 < m ∧ m ≤ 2^w ∧
      311 * (2 * ∑ j, fee w m i (v j)) ≤ 308 * (2 * (2^w*m)) + 311 * 2^w := by
  obtain ⟨S,i,a,p,hi,up⟩ := h
  have odd := p.odd
  let e := 2*i+1-w
  let l := 2^e
  have el : e+w = 2*i+1 := by unfold e; omega
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨m,mp,ml,rate⟩ := schedule e odd (by omega)
  change 311*(factor a*l^2 + factor (10-a)*tri m) ≤
    308*(960*l*m)+311*(480*l) at rate
  refine ⟨i,m,mp,ml.trans ?_,?_⟩
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have left : 2*l*4^i = 2^w*l^2 := by
    unfold l
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_succ',← pow_add,← pow_mul,← pow_add]
    congr 1
    omega
  have right : 2*l*4^(w-(i+1)) = 2^w := by
    unfold l
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_succ',← pow_add]
    congr 1
    omega
  have top : 2*l*(480*(∑ j, fee w m i (v j))) ≤
      2^w*(factor a*l^2 + factor (10-a)*tri m) := by
    refine (Nat.mul_le_mul_left (2*l) (total p hw hi hv m)).trans_eq ?_
    calc
      _ = factor a * (2*l*4^i) + factor (10-a)*tri m*(2*l*4^(w-(i+1))) := by ring
      _ = _ := by rw [left,right]; ring
  apply le_of_mul_le_mul_left _ (show 0 < 480*l by positivity)
  linarith only [Nat.mul_le_mul_left 311 top, Nat.mul_le_mul_left (2^w) rate]

theorem paid {m j : ℕ} (hu : 0 < m) (mid : 2*j ≤ w+1 ∧ w ≤ 2*j+1) :
    2^w ≤ 2*fee w m i j := by
  have f (n : ℕ) (h : w ≤ 2*n+1) : (2:ℕ)^w ≤ 2*4^n := by
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  unfold fee
  split
  · exact f j mid.2
  · have hp : 0 < tri m := by
      have hp : 0 < m*(m+1) := Nat.mul_pos hu (Nat.succ_pos m)
      rw [← twice_tri] at hp
      omega
    exact (f (w-j) (by omega)).trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ hp))

theorem pays_rows (t : Term w) (a : ℕ) (hv : t.v ≤ a) (hu : t.u+a ≤ w) (m i : ℕ) :
    rows t m ≤ fee w m i a := by
  unfold rows fee
  simp only [show 4 = 2^2 by decide,← pow_mul]
  split
  · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (min_le_right _ _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cover (hw : 5 ≤ w) (t : Fin r → Term w) (z : Fin (r+1) → ℕ)
    (hz : ∀ j, z j ≤ w) (hz0 : 2*z 0 ≤ w+1 ∧ w ≤ 2*z 0+1)
    (hv : ∀ j, (t j).v ≤ z j.succ) (hu : ∀ j, (t j).u+z j.succ ≤ w)
    (h : Upper z w) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2^w ∧ 311 * (∑ j, rows (t j) m) ≤ 308 * (2^w*m) := by
  obtain ⟨i,m,pos,le,rate⟩ := choose_rectangle hz h hw
  have gift := paid (i := i) pos hz0
  have b := sum_le_sum (s := univ) (fun j _ => pays_rows (t j) _ (hv j) (hu j) m i)
  rw [Fin.sum_univ_succ] at rate
  refine ⟨m,pos,le,?_⟩
  omega

def Fits (t : Fin r → Term w) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ 2^w ∧ 311 * (∑ j, rows (t j) m) ≤ 308 * (2^w*m)

theorem either_side (hw : 5 ≤ w) (t : Fin r → Term w) (hr : 4*r+5 ≤ 5*w) :
    Fits t ∨ Fits (fun j => CylinderShop.flip (t j)) := by
  let z : Fin (r+1) → ℕ := Fin.cases (w/2) (fun j => (t j).v)
  have zero : z 0 = w/2 := rfl
  have next (j : Fin r) : z j.succ = (t j).v := by simp [z]
  have hz : ∀ j, z j ≤ w := by
    intro j
    cases j using Fin.cases with
    | zero => rw [zero]; omega
    | succ j => rw [next]; have := (t j).width; omega
  rcases oriented z hz (by omega) with h|h
  · left
    exact cover hw t z hz (by omega) (fun j => (next j).symm.le)
      (fun j => by rw [next]; exact (t j).width) h
  · right
    refine cover hw _ _ (fun _ => Nat.sub_le ..) (by omega) ?_ ?_ h
    · intro j
      change (t j).u ≤ w-z j.succ
      rw [next]
      have := (t j).width
      omega
    · intro j
      change (t j).v+(w-z j.succ) ≤ w
      rw [next]
      have := (t j).width
      omega

/-- Uniform integer tests for arbitrary legal signed lists at five
columns per four bits, with the additive cost of one middle width. -/
theorem five_fourths (hw : 5 ≤ w) (t : Fin r → Term w) (ht : ∀ j, Binary (t j))
    (hr : 4*r+5 ≤ 5*w) : Separates 308 t := by
  rcases either_side hw t hr with ⟨m,p,h,fit⟩ | ⟨m,p,h,fit⟩
  · exact binary (by omega) h p t ht (by decide) fit
  · exact Rectangle.reverse_cut t
      (binary (by omega) h p _ (fun j => CylinderShop.flip_binary (ht j)) (by decide) fit)

end PrimeOrb.Ordered
end
#print axioms PrimeOrb.Ordered.schedule
#print axioms PrimeOrb.Ordered.choose_rectangle
#print axioms PrimeOrb.Ordered.either_side
#print axioms PrimeOrb.Ordered.five_fourths
