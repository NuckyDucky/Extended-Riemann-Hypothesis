import OrbMissing
import OrbDescent
import OrbBands
import OrbEvery

/-!
# Complete intervals of integer separation and nearly linear height

The scale multiplier is chosen before the separator constants. The
constants work for every slot length and every rational exponent
obeying the same budget. They need not be uniform as the rational
exponent tends to one.
-/
noncomputable section
namespace PrimeOrb.Dense
open Filter FieldTarget FieldTarget.CylinderTest
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Schedule Slots Descent
set_option linter.concreteInstances false
set_option exponentiation.threshold 6200
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {d n a b : ℕ}

theorem lower_pos (hg : Slots.gap n ≤ d) : 0 < lower d n := by
  have : 13 ≤ Slots.gap n := by unfold Slots.gap; omega
  unfold lower
  omega

theorem fixed (d : ℕ) (hd : 0 < d) :
    ∃ C D : ℕ, 0 < D ∧ ∀ n, Slots.gap n ≤ d → ∀ a b : ℕ,
      upper d n*b < lower d n*a → Bands.Intervals (Tests C D) a b n := by
  obtain ⟨x,hx,eq⟩ := choose_parameter ((Two.size+1)*d)
  obtain ⟨K,hK,h⟩ := Slots.windows d hd x hx eq
  let M := 12000*K+3
  let p := parameters x hx K M hK
  obtain ⟨C,D,hD,atWidth⟩ := failed_patch K p.L p.H
  obtain ⟨u,hu⟩ := eventually_atTop.mp atWidth
  have hj : 2 ≤ divisor K := by
    have hv : 0 < 4*K := by omega
    exact Nat.succ_le_succ (Nat.mul_pos hv hv)
  refine ⟨C,D,hD,?_⟩
  intro n hn a b ratio
  apply Bands.transfer (lower_pos hn) hj ratio
  unfold Bands.Frequent
  filter_upwards [h M, eventually_ge_atTop u] with R all late
  obtain ⟨k,lo,hi,none⟩ := all n hn
  refine ⟨k,lo,hi,?_⟩
  intro w hw he
  have le : u ≤ 2*w := calc
    _ ≤ R := late
    _ ≤ lower d n*R := Nat.le_mul_of_pos_left _ (lower_pos hn)
    _ ≤ k := lo
    _ ≤ 2^k := Nat.lt_two_pow_self.le
    _ ≤ w := hw
    _ ≤ 2*w := by omega
  apply hu _ le
  exact none w hw he

theorem scale (n : ℕ) (ba : b < a) :
    ∃ d : ℕ, 0 < d ∧ Slots.gap n ≤ d ∧ upper d n*b < lower d n*a := by
  let d := Slots.gap n*(2*a+3*b+1)
  have hg : 0 < Slots.gap n := by unfold Slots.gap; omega
  have hd : Slots.gap n ≤ d := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨d,hg.trans_le hd,hd,?_⟩
  have e : 2*Slots.gap n*a + 3*Slots.gap n*b < d := by unfold d; nlinarith only [hg]
  have b₁ := Nat.mul_le_mul_left (1000*d) (show b+1 ≤ a from ba)
  unfold lower upper
  rw [Nat.sub_mul,Nat.add_mul]
  rw [Nat.mul_succ] at b₁
  omega

theorem intervals (n : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ Bands.Intervals (Tests C D) a b n := by
  obtain ⟨d,hd,hg,r⟩ := scale n ba
  obtain ⟨C,D,hD,h⟩ := fixed d hd
  exact ⟨C,D,hD,h n hg a b r⟩

theorem block (H : ℕ) (ba : b < a) :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q,
      Y ≤ q ∧ (H*q)^b ≤ Y^a ∧
      ∀ t, q ≤ t → t ≤ H*q → Tests C D t ∧ ¬ RootedPrice.Fit (C+5) D t := by
  obtain ⟨C,D,hD,h⟩ := intervals H ba
  refine ⟨C,D,hD,?_⟩
  unfold Bands.Intervals at h
  filter_upwards [h,eventually_gt_atTop 0] with Y hit hy
  obtain ⟨q,lo,hi,all⟩ := hit
  have ub := Nat.mul_le_mul_right q (show H ≤ 2^H from Nat.lt_two_pow_self.le)
  refine ⟨q,lo,(Nat.pow_le_pow_left ub b).trans hi,?_⟩
  intro t l r
  have u := all t l (r.trans ub)
  exact ⟨u,blocks ((hy.trans_le lo).trans_le l) u⟩

theorem every (ba : b < a) :
    ∃ D : ℕ, 0 < D ∧ ∀ E : ℕ, D < E → Every.Uniform a b E := by
  obtain ⟨C,D,hD,h⟩ := intervals 0 ba
  refine ⟨D,hD,?_⟩
  intro E he
  apply Every.spread (C := C) hD he
  unfold Bands.Intervals at h
  filter_upwards [h] with Y hit
  obtain ⟨q,lo,hi,ok⟩ := hit
  rw [pow_zero,one_mul] at hi ok
  exact ⟨q,lo,hi,ok q le_rfl le_rfl⟩

theorem near_linear (b : ℕ) :
    ∃ E K : ℕ, 0 < E ∧ ∀ w : ℕ, 0 < w → ∃ B : ℕ,
      (B*w)^b ≤ K*w^(b+1) ∧ Tests B E w ∧ ¬ RootedPrice.Fit (B+5) E w := by
  obtain ⟨D,_,h⟩ := every (Nat.lt_succ_self b)
  obtain ⟨K,hK⟩ := h (D+1) (Nat.lt_succ_self _)
  exact ⟨D+1,K,Nat.succ_pos _,hK⟩

theorem example100 :
    ∃ C D : ℕ, 0 < D ∧ ∀ᶠ Y : ℕ in atTop, ∃ q,
      Y ≤ q ∧ (100*q)^100 ≤ Y^101 ∧
      ∀ t, q ≤ t → t ≤ 100*q → Tests C D t ∧ ¬ RootedPrice.Fit (C+5) D t :=
  block 100 (by decide)

end PrimeOrb.Dense
end
#print axioms PrimeOrb.Dense.fixed
#print axioms PrimeOrb.Dense.scale
#print axioms PrimeOrb.Dense.intervals
#print axioms PrimeOrb.Dense.block
#print axioms PrimeOrb.Dense.every
#print axioms PrimeOrb.Dense.near_linear
#print axioms PrimeOrb.Dense.example100
