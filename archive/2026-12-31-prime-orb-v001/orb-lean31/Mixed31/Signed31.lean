import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max

/- Mixed31/FejerBound31.lean -/
/- FejerKernel31/FejerKernel31.lean -/
noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset

def D (L : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, Real.cos (((p:ℝ)-(q:ℝ))*t)

theorem D_zero (L : ℕ) : D L 0 = (L:ℝ)^2 := by
  simp [D,sq]

theorem D_even (L : ℕ) (t : ℝ) : D L (-t) = D L t := by
  simp [D,mul_neg]

private def F (t : ℝ) (p q : ℕ) := cos (((p:ℝ)-(q:ℝ))*t)

private theorem stencil (t : ℝ) (p q : ℕ) :
    (2-2*cos t)*F t p q =
      (F t (p+1) (q+1)-F t p (q+1)) - (F t (p+1) q-F t p q) := by
  unfold F
  push_cast
  rw [show ((p:ℝ)+1-(q+1))*t = (p-q:ℝ)*t by ring,
    show ((p:ℝ)-(q+1))*t = (p-q:ℝ)*t-t by ring,
    show ((p:ℝ)+1-q)*t = (p-q:ℝ)*t+t by ring,
    cos_sub,cos_add]
  ring

/-- Telescoping on the square keeps the formula valid at removable points. -/
theorem D_identity (L : ℕ) (t : ℝ) :
    sin (t/2)^2 * D L t = sin (L*t/2)^2 := by
  have e : (2-2*cos t) * D L t = 2-2*cos (L*t) := by
    change (2-2*cos t) * (∑ p ∈ range L, ∑ q ∈ range L, F t p q) = _
    rw [mul_sum]
    have row (p : ℕ) : (2-2*cos t)*(∑ q ∈ range L, F t p q) =
        (F t (p+1) L-F t p L) - (F t (p+1) 0-F t p 0) := by
      rw [mul_sum]
      simp_rw [stencil]
      exact sum_range_sub (fun q => F t (p+1) q-F t p q) L
    simp_rw [row]
    rw [sum_sub_distrib,sum_range_sub (fun p => F t p L),sum_range_sub (fun p => F t p 0)]
    simp [F,neg_mul]
    <;> ring
  have hh (x : ℝ) : 2-2*cos x = 4*sin (x/2)^2 := by
    have h := cos_two_mul_eq_one_sub (x/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    rw [h]
    ring
  rw [hh,hh] at e
  linarith

theorem D_bound (L : ℕ) {t : ℝ} (h : 0 < |t|) (ht : |t| ≤ π) :
    |D L t| ≤ π^2 / |t|^2 := by
  have he : D L |t| = D L t := by
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,D_even]
  have hs := Real.mul_le_sin (show 0 ≤ |t|/2 by positivity) (by linarith)
  rw [show 2/π*(|t|/2) = |t|/π by ring] at hs
  have hπ := Real.pi_pos
  have hd : (|t|/π)^2 * |D L t| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2)
      (abs_nonneg _)).trans ?_
    rw [← he,← abs_of_nonneg (sq_nonneg (sin (|t|/2))),← abs_mul,D_identity,
      abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  rw [div_pow,div_mul_eq_mul_div,(div_le_iff₀ (by positivity : 0 < π^2)),one_mul] at hd
  rw [le_div_iff₀ (by positivity : 0 < |t|^2),mul_comm]
  exact hd

#print axioms D_zero
#print axioms D_even
#print axioms D_identity
#print axioms D_bound
end PrimeOrb.Fejer31
end

/- FejerRow31/FejerRow31.lean -/
namespace PrimeOrb.Fejer31
noncomputable section

/-- A primitive majorizing the reciprocal square on the punctured integer line. -/
def potential (k : ℤ) : ℝ :=
  if k < 0 then 1 / (-(k : ℝ))
  else if 1 < k then 4 - 1 / ((k : ℝ) - 1) else 2

theorem bounds (k : ℤ) : 0 ≤ potential k ∧ potential k ≤ 4 := by
  unfold potential
  split
  · rename_i h
    have hk : (1:ℝ) ≤ -(k:ℝ) := by exact_mod_cast (show 1 ≤ -k by omega)
    have hp : 0 < -(k:ℝ) := by linarith
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  · split
    · rename_i h
      have hk : (1:ℝ) ≤ (k:ℝ)-1 := by exact_mod_cast (show 1 ≤ k-1 by omega)
      have hp : 0 < (k:ℝ)-1 := by linarith
      have hu : (1:ℝ)/((k:ℝ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
      have hl : 0 ≤ (1:ℝ)/((k:ℝ)-1) := by positivity
      constructor <;> linarith
    · norm_num

private theorem diff {x : ℝ} (hx : 1 < x) :
    1 / x^2 ≤ 1 / (x-1) - 1 / x := by
  have hp : 0 < x := by linarith
  have hq : 0 < x - 1 := by linarith
  field_simp
  linarith

theorem increment (k : ℤ) :
    1 / (k:ℝ)^2 ≤ potential (k+1) - potential k := by
  rcases lt_trichotomy k 0 with h|h|h
  · by_cases ha : k = -1
    · subst k; norm_num [potential]
    rw [potential,if_pos (by omega),potential,if_pos h]
    push_cast
    have hn : (1:ℝ) < -(k:ℝ) := by exact_mod_cast (show 1 < -k by omega)
    rw [show -((k:ℝ)+1) = -(k:ℝ)-1 by ring]
    simpa only [neg_sq] using diff hn
  · subst k; norm_num [potential]
  · by_cases ha : k = 1
    · subst k; norm_num [potential]
    simp only [potential, if_neg (show ¬ k+1 < 0 by omega), if_pos (show 1 < k+1 by omega),
      if_neg (show ¬ k < 0 by omega), if_pos (show 1 < k by omega), Int.cast_add, Int.cast_one,
      add_sub_cancel_right]
    have hp : (1:ℝ) < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    linarith [diff hp]

/-- The direct and reflected terms telescope outwards from the same boundary. -/
theorem row_bound (N i : ℕ) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  let F := fun j : ℕ => potential ((i:ℤ)+j+1) - potential ((i:ℤ)-j+1)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hl := increment ((i:ℤ)-j)
      have hr := increment ((i:ℤ)+j+1)
      push_cast at hl hr
      have hd : (if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) = 1/((i:ℝ)-j)^2 := by
        split
        · subst j; simp
        · rfl
      rw [hd]
      unfold F
      rw [show (i:ℤ)+(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)+j+1+1 by omega,
          show (i:ℤ)-(↑(j+1:ℕ):ℤ)+1 = (i:ℤ)-j by omega]
      linarith only [hl,hr]
    _ ≤ 4 := by
      rw [Finset.sum_range_sub,show F 0 = 0 by simp [F],sub_zero]
      exact (sub_le_self _ (bounds _).1).trans (bounds _).2

theorem row_sum (N : ℕ) {i : ℕ} (hi : i<N) :
    (∑ j ∈ Finset.range N, ((if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) +
      1/((i:ℝ)+j+1)^2)) ≤ 4 := by
  clear hi
  exact row_bound N i

#print axioms bounds
#print axioms increment
#print axioms row_bound
#print axioms row_sum
end
end PrimeOrb.Fejer31

/- FejerPair31/FejerPair31.lean -/
noncomputable section
namespace PrimeOrb.Fejer31
open Real Finset



def S (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range N, c i * sin (t * θ i)

private theorem expand_pair (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) :
    2 * S N c θ t ^ 2 = ∑ i ∈ range N, ∑ j ∈ range N,
      c i*c j*(cos (t*(θ i-θ j))-cos (t*(θ i+θ j))) := by
  rw [S,sq,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sub t,mul_add t,cos_sub,cos_add]
  ring

private theorem exchange (N L : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ range L, ∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ p ∈ range L, ∑ q ∈ range L, f p q i j := by
  have h (p : ℕ) : (∑ q ∈ range L, ∑ i ∈ range N, ∑ j ∈ range N, f p q i j) =
      ∑ i ∈ range N, ∑ j ∈ range N, ∑ q ∈ range L, f p q i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem gram (N L : ℕ) (c θ : ℕ → ℝ) :
    2*(∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2) =
    ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*(D L (θ i-θ j)-D L (θ i+θ j)) := by
  simp_rw [mul_sum,expand_pair]
  rw [exchange]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp_rw [D,← sum_sub_distrib,mul_sum]

#print axioms gram
end PrimeOrb.Fejer31
end

/- Mixed31/Frame.lean.in -/
noncomputable section
namespace PrimeOrb.Fejer31
open Finset Real
set_option maxHeartbeats 900000
set_option maxRecDepth 4500

def W (i j : ℕ) : ℝ :=
  (if i=j then 0 else (1:ℝ)/((i:ℝ)-j)^2) + 1/((i:ℝ)+j+1)^2

theorem symmW (i j : ℕ) : W i j = W j i := by
  unfold W
  rw [add_comm (i:ℝ) (j:ℝ),sub_sq_comm (i:ℝ) (j:ℝ)]
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem Wpos (i j : ℕ) : 0 ≤ W i j := by
  unfold W
  split_ifs <;> positivity

theorem rows (N : ℕ) (c : ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, |c i*c j| *W i j ≤
      4*(∑ i ∈ range N, c i^2) := by
  have h : (∑ i ∈ range N, ∑ j ∈ range N, c i^2*W i j) ≤ 4*(∑ i ∈ range N, c i^2) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (row_sum N (mem_range.mp hi)) (sq_nonneg _)
  have h' : (∑ i ∈ range N, ∑ j ∈ range N, c j^2*W i j) ≤ 4*(∑ i ∈ range N, c i^2) := by
    rw [sum_comm]
    conv_lhs => enter [2,j,2,i]; rw [symmW i j]
    exact h
  have d : 2*(∑ i ∈ range N, ∑ j ∈ range N, |c i*c j| *W i j) ≤
      (∑ i ∈ range N, ∑ j ∈ range N, c i^2*W i j)+(∑ i ∈ range N, ∑ j ∈ range N, c j^2*W i j) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← add_mul,← mul_assoc,abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      nlinarith [sq_nonneg (|c i|-|c j|), sq_abs (c i), sq_abs (c j)]) (Wpos i j)
  linarith

def Spaced (N : ℕ) (θ : ℕ → ℝ) (d : ℝ) : Prop :=
  0 < d ∧ (∀ i<N, 0 ≤ θ i ∧ θ i ≤ π/2) ∧
  (∀ i<N, ∀ j<N, i ≤ j → ((j:ℝ)-i)*d ≤ θ j-θ i) ∧
  (∀ i<N, ∀ j<N, ((i:ℝ)+j+1)*d ≤ θ i+θ j)

variable {N : ℕ} {θ : ℕ → ℝ} {d : ℝ}

theorem sep_bound (L : ℕ) (hd : 0<d) {k t : ℝ} (hk : 0<k)
    (h : k*d ≤ |t|) (ht : |t| ≤ π) : |D L t| ≤ (π^2/d^2)*(1/k^2) := by
  apply le_trans (D_bound L ((mul_pos hk hd).trans_le h) ht)
  rw [show π^2/d^2*(1/k^2) = π^2/(k*d)^2 by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2)

theorem point (L : ℕ) (hs : Spaced N θ d) {i j : ℕ} (hi : i<N) (hj : j<N) :
    |D L (θ i-θ j)-D L (θ i+θ j)-(if i=j then (L:ℝ)^2 else 0)| ≤
      (π^2/d^2) * W i j := by
  obtain ⟨hd,ha,hb,hc⟩ := hs
  obtain ⟨u,v⟩ := ha i hi
  obtain ⟨x,y⟩ := ha j hj
  have sumh : |D L (θ i+θ j)| ≤ π^2/d^2 * (1/((i:ℝ)+j+1)^2) := by
    refine sep_bound L hd (by positivity) ?_ ?_
    · exact (hc i hi j hj).trans (le_abs_self _)
    · rw [abs_of_nonneg (add_nonneg u x)]
      linarith
  unfold W
  by_cases he : i=j
  · subst j
    simpa [D_zero] using sumh
  rw [ite_eq_right he, ite_eq_right he,sub_zero,mul_add]
  apply (abs_sub _ _).trans (add_le_add _ sumh)
  have hk : 0 < |(i:ℝ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))
  rw [← sq_abs ((i:ℝ)-j)]
  refine sep_bound L hd hk ?_ (abs_le.mpr ⟨by linarith, by linarith⟩)
  rcases le_total i j with h|h
  · rw [abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
        abs_sub_comm (θ i)]
    exact (hb i hi j hj h).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (j:ℝ) ≤ i))]
    exact (hb j hj i hi h).trans (le_abs_self _)

theorem frame (L : ℕ) (hs : Spaced N θ d) (c : ℕ → ℝ) :
    |2*(∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2) -
       (L:ℝ)^2 * (∑ i ∈ range N, c i^2)| ≤
      4*(π^2/d^2)*(∑ i ∈ range N, c i^2) := by
  let diag := fun i j : ℕ => if i=j then (L:ℝ)^2 else 0
  have hd : (L:ℝ)^2 * (∑ i ∈ range N, c i^2) =
      ∑ i ∈ range N, ∑ j ∈ range N, c i*c j*diag i j := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp [diag,mul_ite,hi,sq,mul_comm,mul_assoc]
  rw [gram,hd,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, π^2/d^2*(|c i*c j| *W i j) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sub,abs_mul, mul_left_comm (π^2/d^2)]
      exact mul_le_mul_of_nonneg_left (point L hs (mem_range.mp hi) (mem_range.mp hj)) (abs_nonneg _)
    _ ≤ _ := by
      simp_rw [← mul_sum]
      rw [mul_comm (4:ℝ) (π^2/d^2),mul_assoc]
      exact mul_le_mul_of_nonneg_left (rows N c) (by positivity)

theorem lower_frame (L : ℕ) (hs : Spaced N θ d) (c : ℕ → ℝ) (hl : 4*π ≤ (L:ℝ)*d) :
    3/8 * (L:ℝ)^2 * (∑ i ∈ range N, c i^2) ≤
      ∑ p ∈ range L, ∑ q ∈ range L, S N c θ ((p:ℝ)-q)^2 := by
  have hd := hs.1
  have h : 4*(π^2/d^2) ≤ (L:ℝ)^2/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  have hm := mul_le_mul_of_nonneg_right h (sum_nonneg (s:= range N)
      (fun i _ => sq_nonneg (c i)))
  linarith [(abs_le.mp (frame L hs c)).1]

#print axioms rows
#print axioms point
#print axioms frame
#print axioms lower_frame
end PrimeOrb.Fejer31
end

/- Mixed31/Signed.lean.in -/
noncomputable section
namespace PrimeOrb.Fejer31
open Finset Real
set_option maxHeartbeats 950000

def total (L : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ range L, ∑ q ∈ range L, f ((p:ℝ)-q)

/-- Keep the diagonal out when passing to a single harmonic. -/
theorem select (L : ℕ) (hL : 2 ≤ L) (f : ℝ → ℝ)
    (hz : f 0 = 0) (he : ∀ t, f (-t) = f t) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ total L f ≤ (L:ℝ)*((L:ℝ)-1)*f l := by
  have ha : (Ico 1 L).Nonempty := ⟨1,mem_Ico.mpr ⟨le_rfl,hL⟩⟩
  obtain ⟨l,hl,hm⟩ := exists_max_image (Ico 1 L) (fun i => f (i:ℝ)) ha
  refine ⟨l,(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,?_⟩
  have upper (p q : ℕ) (hp : p<L) (hq : q<L) (heq : p ≠ q) : f ((p:ℝ)-q) ≤ f l := by
    rcases lt_or_gt_of_ne heq with h|h
    · rw [← neg_sub (q:ℝ),he,← Nat.cast_sub h.le]
      exact hm (q-p) (mem_Ico.mpr (by omega))
    · rw [← Nat.cast_sub h.le]
      exact hm (p-q) (mem_Ico.mpr (by omega))
  calc
    _ ≤ ∑ p ∈ range L, ∑ q ∈ range L, (f (l:ℝ)-if p=q then f l else 0) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      by_cases h : p=q
      · simp [h,hz]
      · simpa [h] using upper p q (mem_range.mp hp) (mem_range.mp hq) h
    _ = _ := by
      have row (p : ℕ) (hp : p ∈ range L) :
          (∑ q ∈ range L, (f (l:ℝ)-if p=q then f l else 0)) = (L:ℝ)*f l-f l := by
        rw [sum_sub_distrib]; simp [hp]
      rw [sum_congr rfl row,sum_const,card_range,nsmul_eq_mul]
      ring

theorem choose_harmonic (L : ℕ) (hL : 2 ≤ L) (f : ℝ → ℝ)
    (hz : f 0 = 0) (he : ∀ t, f (-t) = f t) (C : ℝ)
    (h : C * (L:ℝ)^2 ≤ total L f) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ C*(L:ℝ)/((L:ℝ)-1) ≤ f l := by
  obtain ⟨l,hl,hll,hf⟩ := select L hL f hz he
  have hp : (2:ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨l,hl,hll,(div_le_iff₀ (by linarith : 0 < (L:ℝ)-1)).mpr ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by linarith)
  nlinarith only [h.trans hf]

theorem S_neg (N : ℕ) (c θ : ℕ → ℝ) (t : ℝ) :
    S N c θ (-t) = - S N c θ t := by
  simp [S,neg_mul]

theorem one_frequency {N : ℕ} {θ : ℕ → ℝ} {d : ℝ} (L : ℕ) (hL : 2≤L)
    (hs : Spaced N θ d) (c : ℕ → ℝ) (hl : 4*π ≤ (L:ℝ)*d) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧ 3/8*(∑ i ∈ range N, c i^2)*(L:ℝ)/((L:ℝ)-1) ≤ S N c θ l ^2 := by
  apply choose_harmonic L hL (fun t => S N c θ t ^ 2) (by simp [S]) (by simp [S_neg])
  rw [mul_right_comm]
  exact lower_frame L hs c hl

variable {α : Type*}
def pairPower (s : Finset α) (n : α → ℕ) (θ x y : α → ℕ → ℝ) (t : ℝ) :=
  ∑ e ∈ s, (S (n e) (x e) (θ e) t ^2 + S (n e) (y e) (θ e) t ^2)

/-- Each block has its own angles. The same harmonic serves both signed
coordinates in every block, even with zero or negative weights. -/
theorem joint (s : Finset α) (n : α → ℕ) (θ x y w : α → ℕ → ℝ) (d : α → ℝ)
    (L : ℕ) (hL : 2≤L) (hs : ∀ e ∈ s, Spaced (n e) (θ e) (d e))
    (hl : ∀ e ∈ s, 4*π ≤ (L:ℝ)*d e)
    (hw : ∀ e ∈ s, ∀ i < n e, w e i ≤ x e i ^ 2 + y e i ^ 2) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧
      3/8*(∑ e ∈ s, ∑ i ∈ range (n e), w e i)*(L:ℝ)/((L:ℝ)-1) ≤ pairPower s n θ x y l := by
  apply choose_harmonic L hL (pairPower s n θ x y) (by simp [pairPower,S])
    (by simp [pairPower,S_neg])
  unfold total pairPower
  have swap (p : ℕ) :
      (∑ q ∈ range L, ∑ e ∈ s,
        (S (n e) (x e) (θ e) ((p:ℝ)-q)^2+S (n e) (y e) (θ e) ((p:ℝ)-q)^2)) =
      ∑ e ∈ s, ∑ q ∈ range L,
        (S (n e) (x e) (θ e) ((p:ℝ)-q)^2+S (n e) (y e) (θ e) ((p:ℝ)-q)^2) := sum_comm
  simp_rw [swap]
  rw [sum_comm (s:=range L) (t:=s),mul_right_comm,mul_sum]
  refine sum_le_sum fun e he => ?_
  simp_rw [sum_add_distrib]
  have ew : (∑ i ∈ range (n e), w e i) ≤
      (∑ i ∈ range (n e), x e i ^2)+(∑ i ∈ range (n e), y e i ^2) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => hw e he i (mem_range.mp hi)
  apply (mul_le_mul_of_nonneg_left ew (by positivity : 0 ≤ 3/8*(L:ℝ)^2)).trans
  rw [mul_add]
  exact add_le_add (lower_frame L (hs e he) (x e) (hl e he)) (lower_frame L (hs e he) (y e) (hl e he))

def G (u v : ℝ) := (u+v)/2
def H (u v : ℝ) := (u-v)/2
theorem branch (c u v : ℝ) : (c*G u v)^2+(c*H u v)^2 = c^2*((u^2+v^2)/2) := by
  unfold G H
  ring

theorem two_marks (s : Finset α) (n : α → ℕ) (θ c u v : α → ℕ → ℝ) (d : α → ℝ)
    (L : ℕ) (hL : 2≤L) (hs : ∀ e ∈ s, Spaced (n e) (θ e) (d e))
    (hl : ∀ e ∈ s, 4*π ≤ (L:ℝ)*d e)
    (hu : ∀ e ∈ s, ∀ i < n e, u e i ^ 2 = 1)
    (hv : ∀ e ∈ s, ∀ i < n e, v e i ^ 2 = 1) :
    ∃ l : ℕ, 1 ≤ l ∧ l < L ∧
      3/8*(∑ e ∈ s, ∑ i ∈ range (n e), c e i^2)*(L:ℝ)/((L:ℝ)-1) ≤
      pairPower s n θ (fun e i => c e i*G (u e i) (v e i))
        (fun e i => c e i*H (u e i) (v e i)) l := by
  refine joint s n θ _ _ (fun e i => c e i^2) d L hL hs hl ?_
  intro e he i hi
  rw [branch,hu e he i hi,hv e he i hi]
  exact le_of_eq (by ring)

#print axioms select
#print axioms choose_harmonic
#print axioms one_frequency
#print axioms joint
#print axioms branch
#print axioms two_marks
end PrimeOrb.Fejer31
end
