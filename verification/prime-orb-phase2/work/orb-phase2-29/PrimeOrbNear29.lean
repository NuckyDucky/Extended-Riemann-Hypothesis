import PrimeOrbWalk29

/-!
# An equivalent target over the reals

Only integer vectors may generate Near. Their coefficients on the original list
can be arbitrary real numbers. All the generators use the same fixed list.
-/
noncomputable section
namespace PrimeOrb.IntegerWalk
open Finset Filter FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.concreteInstances false

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}
def lift (X : I → ℤ) := fun i => (X i : ℝ)

def Near (W : J → I → ℤ) (m : ℕ) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ {v | ∃ Y : I → ℤ, ∃ c : J → ℝ, lift Y = v ∧
    ∀ i, |(Y i:ℝ) - ∑ j, c j * W j i| ≤ 3 / m}

theorem membership {W : J → I → ℤ} {X : I → ℤ} (h : Increments W X m) :
    lift X ∈ Near W m := by
  obtain ⟨c,Y,_,hy,_,he⟩ := h
  have eq : lift X = ∑ k ∈ range m, lift (Y k) := by
    ext i
    rw [Finset.sum_apply]
    change (X i:ℝ) = ∑ k ∈ range m, (Y k i:ℝ)
    exact_mod_cast (hy i).symm
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨Y k,c k,rfl,he k⟩

theorem kill (W : J → I → ℤ) (f : I → ℤ) (hm : 0 < m)
    (small : 3 * ∑ i, |f i| < (m:ℤ)) (ann : ∀ j, ∑ i, f i * W j i = 0)
    (v : I → ℝ) (hv : v ∈ Near W m) : ∑ i, (f i:ℝ) * v i = 0 := by
  let F : (I → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => ∑ i, (f i:ℝ)*u i
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  suffices hs : Near W m ≤ LinearMap.ker F from hs hv
  apply Submodule.span_le.mpr
  rintro _ ⟨Y,c,rfl,h⟩
  change ∑ i, (f i:ℝ)*(Y i:ℝ) = 0
  have zero : (∑ i, (f i:ℝ) * (∑ j, c j * W j i)) = 0 := by
    simp_rw [Finset.mul_sum, mul_left_comm ((f _):ℝ) (c _)]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by
      rw [← Finset.mul_sum]
      have z : (∑ i, (f i:ℝ) * W j i) = 0 := by exact_mod_cast ann j
      rw [z,mul_zero]
  have lt : |∑ i, (f i:ℝ)*(Y i:ℝ)| < 1 := by
    rw [← sub_zero (∑ i, (f i:ℝ)*(Y i:ℝ)), ← zero, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_lt ?_
    calc
      _ ≤ ∑ i, |(f i:ℝ)| * (3 / m) := sum_le_sum fun i _ => by
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
      _ < 1 := by
        rw [← Finset.sum_mul, ← mul_div_assoc, div_lt_iff₀ (by positivity),one_mul,mul_comm]
        exact_mod_cast small
  have z : |∑ i, f i * Y i| < (1:ℤ) := by exact_mod_cast lt
  have hz : ∑ i, f i * Y i = 0 := by
    rw [abs_lt] at z
    omega
  exact_mod_cast hz

variable {A C w D r : ℕ}
def lists (t : Fin r → Term w) := fun j => CylinderTest.read (t j)

def Outside : Prop :=
  ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) →
      lift (@target w) ∉ Near (lists t) (2^(A*w))

def NoWalk : Prop :=
  ∃ A D : ℕ, 0 < D ∧ ∃ᶠ w : ℕ in atTop,
    ∀ (r : ℕ) (t : Fin r → Term w), r ≤ 2^(w/D) → (∀ j, Binary (t j)) →
      ¬ Increments (lists t) target (2^(A*w))

theorem outside_at (hw : 2 ≤ w) {t : Fin r → Term w} (h : Separates C t) :
    lift (@target w) ∉ Near (lists t) (2^((C+5)*w)) := by
  obtain ⟨f,hf,killW,detect⟩ := h
  have hs : (∑ i, |f i|) ≤ (2:ℤ)^(4*w)*2^(C*w) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,card_quad,Nat.cast_pow,Nat.cast_ofNat]
      using sum_le_sum (s := univ) (fun i _ => hf i)
  have small : 3 * ∑ i, |f i| < ((2^((C+5)*w):ℕ):ℤ) := by
    have k : 3 < (2:ℤ)^w :=
      lt_of_lt_of_le (by decide : (3:ℤ) < 2^2) (pow_le_pow_right₀ (by decide) hw)
    refine (mul_le_mul_of_nonneg_left hs (by decide : (0:ℤ) ≤ 3)).trans_lt ?_
    push_cast
    rw [show (C+5)*w=w+(4*w+C*w) by ring,pow_add,pow_add]
    exact mul_lt_mul_of_pos_right k (by positivity)
  intro h
  have z := kill (lists t) f (by positivity) small killW _ h
  unfold lift at z
  apply detect
  exact_mod_cast z

theorem outside (h : Separation) : Outside := by
  obtain ⟨C,D,hd,h⟩ := h
  refine ⟨C+5,D,hd,(h.and_eventually (eventually_ge_atTop 2)).mono ?_⟩
  rintro w ⟨test,hw⟩ r t hr ht
  exact outside_at hw (test r t hr ht)

theorem Outside.no_walk (h : Outside) : NoWalk := by
  obtain ⟨A,D,hd,h⟩ := h
  exact ⟨A,D,hd,h.mono fun _ test r t hr ht w => test r t hr ht (membership w)⟩

theorem test_at (hw : 5 ≤ w) {t : Fin r → Term w}
    (h : ¬ Increments (lists t) target (2^(A*w))) : Separates (A+1) t := by
  by_contra miss
  let p := 2*w+1
  have hc : Fintype.card (Quad w) < 4^p := by
    rw [card_quad,show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold p; omega)
  have bound : (2*p+1)*2^(A*w) ≤ 2^((A+1)*w) := by
    rw [show 2*p+1=4*w+3 by unfold p; omega, show (A+1)*w=1*w+A*w by ring,pow_add]
    exact Nat.mul_le_mul_right _ (Grid.narrow hw).le
  refine h (walk _ _ (by positivity) ?_ hc ?_)
  · intro x
    unfold target
    split <;> simp
  intro f hf hz
  by_contra hn
  exact miss ⟨f,fun i => (hf i).trans (by exact_mod_cast bound), hz, hn⟩

theorem NoWalk.separation (h : NoWalk) : Separation := by
  obtain ⟨A,D,hd,h⟩ := h
  refine ⟨A+1,D,hd,(h.and_eventually (eventually_ge_atTop 5)).mono ?_⟩
  rintro w ⟨test,hw⟩ r t hr ht
  exact test_at hw (test r t hr ht)

theorem outside_iff : Outside ↔ Separation :=
  ⟨fun h => h.no_walk.separation, outside⟩

theorem no_walk_iff : NoWalk ↔ Separation :=
  ⟨NoWalk.separation, fun h => (outside h).no_walk⟩

end PrimeOrb.IntegerWalk
end

#print axioms PrimeOrb.IntegerWalk.kill
#print axioms PrimeOrb.IntegerWalk.membership
#print axioms PrimeOrb.IntegerWalk.outside_at
#print axioms PrimeOrb.IntegerWalk.test_at
#print axioms PrimeOrb.IntegerWalk.outside_iff
#print axioms PrimeOrb.IntegerWalk.no_walk_iff
