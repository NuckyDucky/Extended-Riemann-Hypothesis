import OrbProduct

/-!
# Transfer across widths with an explicit height budget

A list covers the target up to exponent H if every bounded integer
functional annihilating the list also annihilates the target. The input
exponent carries a reserve of six bits per bit of external width for
taking partial sums in products.
-/
noncomputable section
namespace PrimeOrb.Product
open FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
variable {w v h k l H : ℕ}

def cost (w h : ℕ) := h + 6*w

def Covers {I : Type} (t : I → Term w) (H : ℕ) : Prop :=
  ∀ h, cost w h ≤ H → ∀ f : Quad w → ℤ,
    (∀ x, |f x| ≤ 2^h) → (∀ i, ∑ x, f x * read (t i) x = 0) →
    ∑ x, f x * target x = 0

def Offer (w k H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Term w), Fintype.card I ≤ 2^k ∧
    (∀ i, Binary (t i)) ∧ Covers t H

theorem contraction {f g : Quad v → ℤ}
    (hf : ∀ x, |f x| ≤ 2^h) (hg : ∀ x, |g x| ≤ 2^(2*v)) :
    |∑ x, f x * g x| ≤ 2^(h+6*v) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _x : Quad v, (2:ℤ)^h * 2^(2*v) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hf x) (hg x) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,card_quad,nsmul_eq_mul]
      push_cast
      rw [← pow_add,← pow_add]
      congr 1
      omega

theorem target_bound (x : Quad v) : |target x| ≤ 2^(2*v) := by
  have h : (1:ℤ) ≤ 2^(2*v) := one_le_pow₀ (by norm_num)
  unfold target
  split <;> simp only [abs_one,abs_zero] <;> omega

theorem cross {I J : Type} {t : I → Term w} {u : J → Term v}
    (signed : ∀ i, Binary (t i)) (a : Covers t H) (b : Covers u H) :
    Covers (fun p : I × J => product (t p.1) (u p.2)) H := by
  intro h hh f hf hz
  let g (x : Quad w) (y : Quad v) := f (row w v (x,y))
  let outer (x : Quad w) := ∑ y, g x y * target y
  have out : ∑ x, outer x * target x = 0 := by
    apply a (h+6*v) (by unfold cost at *; omega) outer
    · intro x
      exact contraction (fun y => hf (row w v (x,y))) target_bound
    intro i
    let inner (y : Quad v) := ∑ x, g x y * read (t i) x
    have inn : ∑ y, inner y * target y = 0 := by
      apply b (h+6*w) (by unfold cost at *; omega) inner
      · intro y
        exact contraction (fun x => hf (row w v (x,y))) (read_bound _ (signed i))
      intro j
      have z := hz (i,j)
      rw [← (row w v).sum_comp, Fintype.sum_prod_type] at z
      simp only [read_product] at z
      simp only [inner,g,sum_mul,mul_assoc]
      rw [sum_comm]
      exact z
    simp only [inner,sum_mul] at inn
    simp only [outer,sum_mul]
    rw [← inn, sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    ring
  rw [← (row w v).sum_comp, Fintype.sum_prod_type]
  simp only [target_row]
  rw [← out]
  simp only [outer,g,sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem offer_add (a : Offer w k H) (b : Offer v l H) :
    Offer (w+v) (k+l) H := by
  obtain ⟨I,_,t,ht,st,ct⟩ := a
  obtain ⟨J,_,u,hu,su,cu⟩ := b
  refine ⟨I × J, inferInstance,fun p => product (t p.1) (u p.2),?_,
    fun p => binary_product (st p.1) (su p.2),cross st ct cu⟩
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul ht hu

theorem tail (w H : ℕ) : Offer w (2*w) H := by
  refine ⟨Pair w,inferInstance,point, (card_pair w).le,point_signs,?_⟩
  intro h _ f _ hz
  calc
    _ = ∑ x, ∑ a, f x * read (point a) x := by simp_rw [← mul_sum,point_sum]
    _ = 0 := by rw [sum_comm]; simp only [hz,sum_const_zero]

theorem product_count (x : Offer w k H) (n : ℕ) : Offer (n*w) (n*k) H := by
  induction n with
  | zero => simpa using tail 0 H
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact offer_add ih x

theorem from_bad {C D : ℕ} (bad : ¬ Tests C D w) (room : H ≤ cost w (C*w)) :
    Offer w (w/D) H := by
  unfold Tests at bad
  push Not at bad
  obtain ⟨r,t,hr,ht,no⟩ := bad
  refine ⟨Fin r,inferInstance,t,by simpa using hr,ht,?_⟩
  intro h small f hf hz
  by_contra ne
  have hh : h ≤ C*w := by unfold cost at *; omega
  exact no ⟨f,fun x => (hf x).trans (pow_le_pow_right₀ (by norm_num) hh),hz,ne⟩

theorem impossible {C D : ℕ} (good : Tests C D w)
    (count : k ≤ w/D) (reserve : cost w (C*w) ≤ H) (offers : Offer w k H) : False := by
  obtain ⟨I,_,t,ht,signed,cover⟩ := offers
  let e := (Fintype.equivFin I).symm
  obtain ⟨f,hf,hz,ne⟩ := good _ (fun i => t (e i))
    (ht.trans (Nat.pow_le_pow_right (by decide) count)) (fun i => signed _)
  apply ne
  apply cover _ reserve f hf
  intro i
  simpa only [e,Equiv.symm_apply_apply] using hz (Fintype.equivFin I i)

end PrimeOrb.Product
end
#print axioms PrimeOrb.Product.cross
#print axioms PrimeOrb.Product.offer_add
#print axioms PrimeOrb.Product.tail
#print axioms PrimeOrb.Product.product_count
#print axioms PrimeOrb.Product.from_bad
#print axioms PrimeOrb.Product.impossible
