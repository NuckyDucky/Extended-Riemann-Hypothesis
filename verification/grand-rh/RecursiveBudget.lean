import Mathlib

/-! General energy schedules. A window can pay either for every live level or
for the squared norm of its orthogonal change. Those charges are different.
Variables in the proofs are real. The two-channel form follows componentwise.
-/
noncomputable section
namespace GrandRH.RecursiveBudget
open Finset Filter Topology

/-- Running prefix energy with consecutive log-two positions. -/
def price (x : ℝ) : List ℝ → ℝ
  | [] => x^2
  | a :: as => (3/4)*x^2 + price (x/2+a) as

/-- Append the remaining coefficients of (z−2)F after the first prefix −2p. -/
def spell (p : ℝ) : List ℝ → List ℝ
  | [] => [p]
  | a :: as => (p-2*a) :: spell a as

theorem whiten (p : ℝ) (as : List ℝ) :
    price (-2*p) (spell p as) = 3*(p^2 + (as.map (fun x => x^2)).sum) := by
  induction as generalizing p with
  | nil => simp [price,spell]; ring
  | cons a as ih =>
    simp only [spell,price,List.map_cons,List.sum_cons]
    rw [show -2*p/2+(p-2*a) = -2*a by ring,ih]
    ring

/-- One slot is now the state of the following layer. -/
def tensor {ι κ : Type*} (u : ι → ℝ) (v : κ → ℝ) (i : ι × κ) := u i.1 * v i.2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def weight (u : ι → ℝ) := ∑ i, u i
def size (u : ι → ℝ) := ∑ i, (u i)^2

theorem compose (u : ι → ℝ) (v : κ → ℝ) :
    weight (tensor u v) = weight u * weight v ∧
    size (tensor u v) = size u * size v := by
  constructor <;> simp [weight,size,tensor,Fintype.sum_prod_type,
    mul_pow,Finset.sum_mul,Finset.mul_sum] <;> rw [Finset.sum_comm]

theorem capacity (w : ι → ℝ) (hw : weight w = 1) :
    1 ≤ (Fintype.card ι:ℝ)*size w := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) w
  simp only [weight] at hw
  simpa [size,hw] using h

/-- Three or more letters suffice for any specified step ratio allowed
by the cardinality inequality. Signed real weights are permitted. -/
theorem realize (n : ℕ) (r : ℝ) (h : 1 ≤ ((n:ℝ)+3)*r) (hr : r ≤ 1) :
    ∃ w : Fin (n+3) → ℝ, weight w = 1 ∧ size w = r ∧ w 0 = r := by
  let a := (1-r)/((n:ℝ)+2)
  let d := (1-r)*(((n:ℝ)+3)*r-1)/(2*((n:ℝ)+2))
  let t := Real.sqrt d
  have ht : t^2 = d := Real.sq_sqrt (by
    unfold d
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)) (by positivity))
  let w : Fin (n+3) → ℝ := Fin.cons r (Fin.cons (a+t) (Fin.cons (a-t) (fun _ : Fin n => a)))
  refine ⟨w,?_,?_,by simp [w]⟩
  · simp [weight,w,Fin.sum_univ_succ]
    dsimp [a]
    field_simp
    ring
  · simp [size,w,Fin.sum_univ_succ]
    have e : r^2 + (((n:ℝ)+2)*a^2 + 2*d) = r := by
      dsimp [a,d]
      field_simp
      ring
    linear_combination e + 2 * ht

/-- The zero digit coefficient equals the squared sum of coefficients.
This condition makes the removed directions orthogonal at each refinement. -/
theorem one_step (v : κ → ℝ) (z : κ) [DecidableEq κ]
    (hv : v z = size v) :
    (∑ i, ((if i=z then (1:ℝ) else 0) - v i)^2) = 1-size v := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite, hv, size] at *
  linarith

theorem debit (u : ι → ℝ) (v : κ → ℝ) (z : κ) [DecidableEq κ]
    (hv : v z = size v) :
    size (fun i : ι × κ => (if i.2=z then u i.1 else 0) - tensor u v i) =
      size u - size (tensor u v) := by
  have h (i : ι × κ) : (if i.2=z then u i.1 else 0) - tensor u v i =
      tensor u (fun j => (if j=z then 1 else 0)-v j) i := by
    unfold tensor
    by_cases h : i.2 = z <;> simp [h,mul_sub]
  simp_rw [h]
  rw [(compose _ _).2,(compose u v).2]
  have he : size (fun j => (if j=z then 1 else 0)-v j) = 1-size v := one_step v z hv
  rw [he]
  ring

/-- Real and imaginary components of a retained amplitude and its complement. -/
theorem reserve (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let h := Real.sqrt (r*(1-r))
    r^2+h^2 = r ∧ (1-r)^2+(-h)^2 = 1-r ∧ r*(1-r)+h*(-h)=0 := by
  have h := Real.sq_sqrt (mul_nonneg hr (sub_nonneg.mpr hr'))
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem schedule (p : ℕ → ℝ) (i n : ℕ) :
    ∑ j ∈ range n, (p (i+j)-p (i+(j+1))) = p i - p (i+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem lifetime (p : ℕ → ℝ) {l : ℝ} (hd : Antitone p) (ht : Tendsto p atTop (𝓝 l)) :
    HasSum (fun j => p j - p (j+1)) (p 0-l) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => sub_nonneg.mpr (hd (Nat.le_succ j)))]
  have he (n : ℕ) : ∑ j ∈ range n, (p j-p (j+1)) = p 0 - p n := by
    simpa using schedule p 0 n
  simp_rw [he]
  exact tendsto_const_nhds.sub ht

theorem all_levels {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (A : ℝ) :
    HasSum (fun j : ℕ => A*r^(j+1)) (A*r/(1-r)) := by
  have h := (hasSum_geometric_of_lt_one hr hr').mul_left (A*r)
  simp only [pow_succ', ← mul_assoc,div_eq_mul_inv]
  exact h

def eight (i : Fin 8) : ℝ := ![2,2,2,9,9,9,9,8] i / 50

theorem eight_rules :
    weight eight = 1 ∧ size eight = 4/25 ∧ eight 7 = size eight := by
  norm_num [weight,size,eight,Fin.sum_univ_succ]

def uniform (_i : Fin 8) : ℝ := 1/8

theorem joint_rules : weight (tensor uniform eight) = 1 ∧
    size (tensor uniform eight) = 1/50 ∧ tensor uniform eight (0,7) = 1/50 := by
  rw [(compose _ _).1,(compose _ _).2,eight_rules.1,eight_rules.2.1]
  norm_num [weight,size,tensor,uniform,eight]

theorem pair_address (a b : Fin 8) :
    (finProdFinEquiv (b.rev,a)).val = a.val + 8*(7-b.val) := by
  change a.val + 8*b.rev.val = _
  simp only [Fin.val_rev]
  omega

theorem full_range (k : ℕ) :
    Function.Bijective (finFunctionFinEquiv : (Fin k → Fin 64) → Fin (64^k)) :=
  finFunctionFinEquiv.bijective

#print axioms whiten
#print axioms compose
#print axioms capacity
#print axioms realize
#print axioms one_step
#print axioms debit
#print axioms reserve
#print axioms schedule
#print axioms lifetime
#print axioms all_levels
#print axioms eight_rules
#print axioms joint_rules
#print axioms pair_address
#print axioms full_range
end GrandRH.RecursiveBudget
