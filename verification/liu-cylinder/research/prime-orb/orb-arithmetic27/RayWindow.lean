import RayGrid

/-! ## Rounded prime testing on a fixed box of shifts -/
noncomputable section
namespace OrbArithmetic.Sharp
open Filter Real Finset MeasureTheory
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open scoped Classical Topology
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

open NumberField Points
variable {K : Type} [Field K] [NumberField K] {h T R : ℝ} {P : ℕ}

def ShortTest (h T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ J : Finset ℝ, (J.card:ℝ) ≤ T^2*floorScale T ∧
    RegularTest h (radius T) (lifts h T) J f

lemma loss_pos (P : ℕ) (ht : 0 < T) : 0 < loss P T := div_pos (pow_pos ht _) (scale_pos T)

lemma loss_le {P Q : ℕ} (h : P ≤ Q) (ht : 1 ≤ T) : loss P T ≤ loss Q T :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ ht h) (scale_pos T).le

namespace Late
variable (s : Late h T)
include s

lemma edge {n : ℝ} (hn : n ≤ T^2*floorScale T) : n*mx T ≤ loss 100 T := by
  have t := s.st
  have p := scale_pos T
  refine le_trans (b := loss 24 T) ?_ (loss_le (by norm_num) s.one)
  calc
    _ ≤ T^2*floorScale T * (T^22 / exp T) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [loss,← scale_sq]; field_simp

lemma drift (g : Gal(K/ℚ)) : (∑ p ∈ strip T, ordinary g p)*step T ≤ loss 100 T := by
  have t := s.st
  have p := scale_pos T
  refine le_trans (b := loss 0 T) ?_ (loss_le (by norm_num) s.one)
  unfold step loss
  refine (mul_le_mul_of_nonneg_right (s.prime_sum g) (show 0 ≤ 1/(exp T*T^22) by positivity)).trans ?_
  rw [← scale_sq,pow_zero]
  field_simp
  exact le_trans (by linarith only [s.ht,s.large] : 4 ≤ floorScale T)
    (le_mul_of_one_le_left p.le (one_le_pow₀ s.one))

lemma rounded {q : ℝ} (hq : 0 < q) (lh : log q = h) (g : Gal(K/ℚ))
    {f : ℝ → ℝ} (hf : ShortTest h T f) (W : ℝ) :
    ∃ L : Band, L.Fundamental q ∧ L.card = cells T ∧
      L.carrier ⊆ Set.Icc (exp (-(18*log T))) (exp (18*log T)) ∧ ∀ t ≤ W,
        score (strip T) (ordinary g) t f ≤ L.weight (exp (-t)) (ordinary g)+3*loss 100 T := by
  obtain ⟨J,count,reg⟩ := hf
  have hm : 0 ≤ mx T := by unfold mx; positivity
  obtain ⟨L,fl,n,dom,bound⟩ :=
    sandwich (W := W) (spaced s.sh s.cell_pos) (strip T) (ordinary g)
      s.many reg s.avail s.pool hq lh s.narrow hm (ordinary_nonneg g)
      (fun _ hp => s.prime_cap g hp) s.gap (scale_pos T) s.tilt s.criterion
  refine ⟨L,fl,n,dom,fun t ht => ?_⟩
  exact (bound t ht).trans (by linarith only [s.drift g,s.edge count])

lemma base_cover (hr : 0 ≤ R) (r : R ≤ log T) :
    Set.Icc (T-R) (T+R) ⊆ Set.Icc (T-R) (2*(T-R)) := by
  exact Set.Icc_subset_Icc le_rfl (by linarith only [hr,r,s.wide])

lemma band_size (hr : 0 ≤ R) (r : R ≤ log T) :
    (cells T:ℝ) ≤ exp (30*(T-R)) := by
  have pw : T^25 ≤ exp (T/2) := s.absorb (by norm_num : 25 ≤ 500)
  refine s.cell_counts.2.trans ?_
  refine (mul_le_mul_of_nonneg_left pw (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [r,hr,s.wide,s.ht])

lemma inside {D : ℕ} (hd : 40 ≤ D) (hr : 0 ≤ R) (r : R ≤ log T) :
    Set.Icc (exp (-(18*log T))) (exp (18*log T)) ⊆ Set.Icc (1/(T-R)^D) ((T-R)^D) := by
  have e : T ≤ (T-R)^2 := by nlinarith only [s.ht,r,hr,s.wide]
  have g : 1 ≤ T-R := by linarith only [s.ht,s.wide,r]
  have p : 0 < T-R := zero_lt_one.trans_le g
  have u : exp (18*log T) ≤ (T-R)^D := by
    rw [show 18*log T = ↑(18:ℕ)*log T by norm_num,exp_natCast_mul,exp_log s.st]
    refine (pow_le_pow_left₀ s.st.le e (18:ℕ)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ g (by omega)
  rw [exp_neg,one_div]
  exact Set.Icc_subset_Icc (by simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) u) u

lemma price {A : ℝ} (ha : 0 ≤ A) (hp : 100 ≤ P) (hr : 0 ≤ R) (r : R ≤ log T)
    (allow : A*floorScale R+3 ≤ T) :
    A*(T-R)^P / exp ((T-R)/2) + 3*loss 100 T ≤ loss (P+1) T := by
  have t := s.st
  have low : 0 ≤ T-R := by linarith only [s.ht,r,s.wide]
  have u := scale_pos T
  have v := scale_pos R
  have eq : exp ((T-R)/2) = floorScale T / floorScale R := by rw [sub_div,exp_sub]; rfl
  rw [eq,div_div_eq_mul_div]
  calc
    _ ≤ A*T^P*floorScale R/floorScale T + 3*loss P T := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low (sub_le_self T hr) P) ha) v.le) u.le)
        (mul_le_mul_of_nonneg_left (loss_le hp s.one) (by norm_num))
    _ = (A*floorScale R+3)*(T^P/floorScale T) := by rw [loss]; ring
    _ ≤ T*(T^P/floorScale T) := mul_le_mul_of_nonneg_right allow (by positivity)
    _ = _ := by rw [loss,pow_succ]; ring

end Late

#print axioms Late.rounded
#print axioms Late.inside
#print axioms Late.price
end OrbArithmetic.Sharp
