import Rows31
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Positivity

noncomputable section
namespace E31
open Finset FieldTarget.CylinderThesis.Ellipse

/- Periodic segment and odd diagonal lemmas from concave/Geo31.lean (concave agent).
   Source e42a6bf4b7e90f528282e0928ef23937d3d809f04eecadcfd9e1bf9c553e59ed.
   The duplicate len is omitted in favor of Rows31.len (E31.len). -/
private def seg (μ : ℤ → ℂ) (a : ℤ) (n : ℕ) := ∑ j ∈ range n, μ (a + j)

private theorem seg_add (μ : ℤ → ℂ) (a : ℤ) (n m : ℕ) :
    seg μ a (n+m) = seg μ a n + seg μ (a+n) m := by
  unfold seg
  rw [sum_range_add]
  simp only [Nat.cast_add, add_assoc]

theorem period_sum_shift {μ : ℤ → ℂ} {p : ℕ}
    (hp : Function.Periodic μ (p : ℤ))
    (hz : ∑ j ∈ range p, μ j = 0) (a : ℤ) :
    ∑ j ∈ range p, μ (a+j) = 0 := by
  have hs (b : ℤ) : seg μ (b+1) p = seg μ b p := by
    have h := (seg_add μ b 1 p).symm.trans
        ((congrArg (seg μ b) (Nat.add_comm 1 p)).trans (seg_add μ b p 1))
    have h1 (x : ℤ) : seg μ x 1 = μ x := by simp [seg]
    rw [h1, h1, hp b, Nat.cast_one, add_comm (μ b)] at h
    exact add_right_cancel h
  change seg μ a p = 0
  induction a using Int.induction_on with
  | zero => simpa [seg] using hz
  | succ n ih => exact (hs _).trans ih
  | pred n ih =>
    have h := hs (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

/-- Every interval costs at most half a period, even if it crosses zero. -/
theorem consecutive_bound {μ : ℤ → ℂ} {c : ℕ} (hc : 0 < c)
    (hp : Function.Periodic μ (2 * (c : ℤ)))
    (hz : ∑ j ∈ range (2*c), μ j = 0)
    (hu : ∀ s, ‖μ s‖ ≤ 1) (a : ℤ) (n : ℕ) :
    ‖∑ j ∈ range n, μ (a+j)‖ ≤ (c : ℝ) := by
  have h0 (x : ℤ) : seg μ x (2*c) = 0 :=
    period_sum_shift (by push_cast; exact hp) hz x
  have short (x : ℤ) (m : ℕ) (hm : m ≤ c) : ‖seg μ x m‖ ≤ (c : ℝ) := by
    unfold seg
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun (i : ℕ) _ => hu (x+i))).trans ?_)
    simpa using (Nat.cast_le.mpr hm : (m : ℝ) ≤ (c : ℝ))
  change ‖seg μ a n‖ ≤ (c : ℝ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2*c ≤ n
    · rw [← Nat.sub_add_cancel hn, seg_add, h0, add_zero]
      exact ih _ (by omega)
    by_cases h : n ≤ c
    · exact short _ _ h
    have he := seg_add μ a n (2*c-n)
    rw [Nat.add_sub_of_le (by omega), h0] at he
    rw [eq_neg_of_add_eq_zero_left he.symm, norm_neg]
    exact short _ _ (by omega)

def jNorm (j s : ℤ) : ℤ := j^2 + (3*s^2-j*s)/2
def jRow (h : ℤ → ℂ) (j s : ℤ) : ℂ := if s % 2 = 0 then h (jNorm j s) else -h (jNorm j s)

/-- Odd D makes the reflection reverse parity. The congruence gives an involution
preserving the norm. Lifting D to 3D² handles each additional factor of 3. -/
theorem reflection_exists (c : ℕ) (hc : 0 < c) :
    ∃ D : ℤ, D % 2 = 1 ∧ ∃ q : ℤ, D*(3*D-1) = 2*(c:ℤ)*q := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    rcases (show c%3=0 ∨ c%3=1 ∨ c%3=2 by omega) with h|h|h
    · obtain ⟨D,hd,q,hq⟩ := ih (c/3) (by omega) (by omega)
      refine ⟨3*D^2, ?_, D*(3*D+1)*q, ?_⟩
      · rw [pow_two, Int.mul_emod, Int.mul_emod D D, hd]
        decide
      · rw [show (c:ℤ) = 3*((c/3:ℕ):ℤ) by omega]
        linear_combination 3*D*(3*D+1)*hq
    · let D := (1+2*(c:ℤ))/3
      have he : 3*D-1 = 2*(c:ℤ) := by dsimp [D]; omega
      refine ⟨D, by omega, D, ?_⟩
      rw [he, mul_comm]
    · let D := (1-2*(c:ℤ))/3
      have he : 3*D-1 = -2*(c:ℤ) := by dsimp [D]; omega
      refine ⟨D, by omega, -D, ?_⟩
      rw [he]
      ring

private theorem j_shift {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ))
    (j s t q : ℤ) (he : (t-s)*(3*(t+s)-j) = 2*(c:ℤ)*q) :
    h (jNorm j t) = h (jNorm j s) := by
  have hh : 3*t^2-j*t = 3*s^2-j*s+q*(c:ℤ)*2 := by linear_combination he
  unfold jNorm
  rw [hh, Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0), ← add_assoc]
  exact hp.int_mul q _

theorem j_period {c : ℕ} {h : ℤ → ℂ} (hp : Function.Periodic h (c : ℤ)) (j : ℤ) :
    Function.Periodic (jRow h j) (2*(c:ℤ)) := by
  intro s
  have he := j_shift hp j s (s+2*(c:ℤ)) (3*(s+2*(c:ℤ)+s)-j) (by ring)
  unfold jRow
  rw [he, show (s+2*(c:ℤ))%2 = s%2 by omega]

private def reflectJ (D j s : ℤ) := s + D*(j-6*s)

theorem j_zero {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (j : ℤ) (hj : j % 2 = 1) : ∑ s ∈ range (2*c), jRow h j s = 0 := by
  obtain ⟨D,hd,q,hq⟩ := reflection_exists c hc
  let p : ℤ := 2*(c:ℤ)
  have hpos : 0 < p := by dsimp [p]; omega
  let F := reflectJ D j
  have hm (s : ℤ) : jRow h j (F s) = - jRow h j s := by
    have he : h (jNorm j (F s)) = h (jNorm j s) := by
      apply j_shift hp j s (F s) (q*(j-6*s)^2)
      dsimp [F, reflectJ]
      linear_combination (j-6*s)^2*hq
    have hodd : (D*(j-6*s))%2 = 1 := by
      rw [Int.mul_emod, hd, show (j-6*s)%2=1 by omega]
      decide
    have hflip : (F s)%2 = 0 ↔ ¬ s%2=0 := by dsimp [F,reflectJ]; omega
    simp only [jRow, he, hflip]
    split_ifs <;> simp_all only [not_true_eq_false, not_false_eq_true, neg_neg]
  let T (s : ℕ) := (F s % p).toNat
  have hT (s : ℕ) : T s ∈ range (2*c) := by
    have := Int.emod_lt_of_pos (F s) hpos
    dsimp [T,p] at *
    rw [mem_range]
    omega
  have hcast (s : ℕ) : (T s:ℤ) = F s % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  have hInv (s : ℕ) (hs : s ∈ range (2*c)) : T (T s) = s := by
    rw [mem_range] at hs
    have ht : F (T s) = (s:ℤ) + (-(2*q*(j-6*s)) - (1-6*D)*(F s / p))*p := by
      rw [hcast, Int.emod_def]
      dsimp [F, reflectJ, p]
      linear_combination -2*(j-6*(s:ℤ))*hq
    have hs' : (s:ℤ) < p := by dsimp [p]; omega
    apply Int.ofNat_inj.mp
    rw [hcast, ht, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hs']
  have hsub (s : ℕ) : jRow h j (T s) = -jRow h j s := by
    rw [hcast, Int.emod_def, mul_comm p, ← hm]
    exact (j_period hp j).sub_int_mul_eq _
  have hz : (∑ s ∈ range (2*c), jRow h j s) = ∑ s ∈ range (2*c), -jRow h j s := by
    refine sum_bij' (fun s _ => T s) (fun s _ => T s) (fun s _ => hT s)
      (fun s _ => hT s) hInv hInv ?_
    intro s _
    rw [hsub, neg_neg]
  rw [sum_neg_distrib] at hz
  linear_combination hz / 2

theorem j_bound {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ) (hp : Function.Periodic h (c : ℤ))
    (hb : ∀ n, ‖h n‖ ≤ 1) (j : ℤ) (hj : j % 2 = 1) (a b : ℤ) :
    ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ) := by
  have he : (∑ s ∈ range (b+1-a).toNat, jRow h j (a+s)) =
      ∑ s ∈ Icc a b, jRow h j s := by
    refine sum_bij (fun s _ => a+s) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_range, mem_Icc]; intros; omega
    · intros; omega
    · intro s hs
      rw [mem_Icc] at hs
      refine ⟨(s-a).toNat, mem_range.mpr (by omega), by omega⟩
  rw [← he]
  apply consecutive_bound hc (j_period hp j) (j_zero hc h hp j hj)
  intro s
  unfold jRow
  split <;> simpa using hb (jNorm j s)

#print axioms reflection_exists
#print axioms j_period
#print axioms j_zero
#print axioms j_bound

/- Exact diagonal slicing and bounds (rows agent). -/
def jt (t : ℤ) : ℤ := 2*t + 1

theorem diag_change (t s : ℤ) :
    normRow s (t - s/2) = jNorm (jt t) s ∧
    24 * jNorm (jt t) s = (6*s-jt t)^2 + 23*(jt t)^2 := by
  have he : 2 * normRow s (t - s/2) = 2*(jt t)^2 + (3*s^2-jt t*s) := by
    unfold normRow jt
    split
    · generalize hu : s / 2 = u
      rw [show s = 2*u by omega]
      ring
    · generalize hu : s / 2 = u
      rw [show s = 2*u+1 by omega]
      ring
  have hh : normRow s (t - s/2) = jNorm (jt t) s := by
    unfold jNorm
    omega
  refine ⟨hh, ?_⟩
  rw [← hh]
  linear_combination 12*he

def jRad (X : ℝ) := Real.sqrt (24*X/23)
def jCount (X : ℝ) := ⌊(jRad X + 1)/2⌋₊
def jRange (X : ℝ) := Ico (-(jCount X : ℤ)) (jCount X : ℤ)
def jLo (X : ℝ) (j : ℤ) : ℤ := ⌈((j : ℝ) - Real.sqrt (24*X - 23*(j:ℝ)^2))/6⌉
def jHi (X : ℝ) (j : ℤ) : ℤ := ⌊((j : ℝ) + Real.sqrt (24*X - 23*(j:ℝ)^2))/6⌋
def jSlice (X : ℝ) (j : ℤ) := Icc (jLo X j) (jHi X j)

theorem jRange_iff {X : ℝ} (hX : 0 ≤ X) (t : ℤ) :
    t ∈ jRange X ↔ 23*(jt t : ℝ)^2 ≤ 24*X := by
  have hr : 0 ≤ jRad X := Real.sqrt_nonneg _
  have hs : jRad X ^2 = 24*X/23 := Real.sq_sqrt (by positivity)
  have h1 : (jCount X : ℝ) ≤ (jRad X + 1)/2 := Nat.floor_le (by positivity)
  have h2 : (jRad X + 1)/2 < (jCount X : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : (jt t : ℝ) = 2*(t:ℝ)+1 := by simp [jt]
  rw [hj,jRange,mem_Ico]
  constructor
  · intro ht
    have hl : -(jCount X : ℝ) ≤ t := by exact_mod_cast ht.1
    have hu : (t:ℝ)+1 ≤ jCount X := by exact_mod_cast (show t+1 ≤ (jCount X:ℤ) by omega)
    have ha : -(jRad X) ≤ 2*(t:ℝ)+1 := by linarith
    have hb : 2*(t:ℝ)+1 ≤ jRad X := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · intro ht
    have hsq : (2*(t:ℝ)+1)^2 ≤ jRad X ^2 := by linarith
    have ha := abs_le.mp ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hr))
    constructor
    · by_contra! hn
      have he : (t:ℝ)+1 ≤ -(jCount X:ℝ) := by exact_mod_cast (show t+1 ≤ -(jCount X:ℤ) by omega)
      linarith [ha.1]
    · by_contra! hn
      have he : (jCount X:ℝ) ≤ t := by exact_mod_cast hn
      linarith [ha.2]

theorem jCover {X : ℝ} (hX : 0 ≤ X) (t s : ℤ) :
    normRow s (t-s/2) ≤ (⌊X⌋₊ : ℕ) ↔ t ∈ jRange X ∧ s ∈ jSlice X (jt t) := by
  have hp := normRow_pos s (t-s/2)
  have hf : normRow s (t-s/2) ≤ (⌊X⌋₊ : ℕ) ↔ (normRow s (t-s/2) : ℝ) ≤ X := by
    rw [show normRow s (t-s/2) ≤ (⌊X⌋₊ : ℕ) ↔ (normRow s (t-s/2)).toNat ≤ ⌊X⌋₊ by omega,
      Nat.le_floor_iff hX, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  have hid : 24*(jNorm (jt t) s:ℝ) = (6*(s:ℝ)-(jt t:ℝ))^2 + 23*(jt t:ℝ)^2 := by
    exact_mod_cast (diag_change t s).2
  rw [hf,(diag_change t s).1,jRange_iff hX,jSlice,mem_Icc,jLo,jHi,Int.ceil_le,Int.le_floor]
  constructor
  · intro hn
    have hs : 23*(jt t:ℝ)^2 ≤ 24*X := by nlinarith [sq_nonneg (6*(s:ℝ)-(jt t:ℝ))]
    have he : (6*(s:ℝ)-(jt t:ℝ))^2 ≤ (Real.sqrt (24*X-23*(jt t:ℝ)^2))^2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
      linarith
    have ha := abs_le.mp ((sq_le_sq.mp he).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)))
    exact ⟨hs, by linarith [ha.1], by linarith [ha.2]⟩
  · rintro ⟨hs,hl,hu⟩
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hs), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Exact odd-diagonal formula for the full signed difference. -/
theorem diagonal_exact (h : ℤ → ℂ) {X : ℝ} (hX : 0 ≤ X) :
    (∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ((reps A n : ℂ) - (reps B n : ℂ)) * h n) =
      ∑ t ∈ jRange X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s := by
  let T := (jRange X).biUnion fun t =>
    (jSlice X (jt t)).image fun s => (s,t-s/2)
  have hT (s k : ℤ) : (s,k) ∈ T ↔ normRow s k ≤ (⌊X⌋₊ : ℕ) := by
    constructor
    · intro hp
      obtain ⟨t,ht,hs⟩ := mem_biUnion.mp hp
      obtain ⟨v,hv,he⟩ := mem_image.mp hs
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (jCover hX t v).mpr ⟨ht,hv⟩
    · intro hp
      have he := (jCover hX (k+s/2) s).mp (by simpa using hp)
      exact mem_biUnion.mpr ⟨_,he.1,mem_image.mpr ⟨s,he.2,by simp⟩⟩
  have hcov (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : ∀ s k, normRow s k = n → (s,k) ∈ T := by
    intro s k he
    rw [hT,he]
    exact_mod_cast (mem_Icc.mp hn).2
  calc
    _ = ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, ∑ p ∈ T,
          if normRow p.1 p.2 = n then row h p.1 p.2 else 0 :=
      sum_congr rfl fun n hn => row_shell h T n (hcov n hn)
    _ = ∑ p ∈ T, row h p.1 p.2 := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      rintro ⟨s,k⟩ hp
      have hl := normRow_pos s k
      have hu := (hT s k).mp hp
      have hm : (normRow s k).toNat ∈ Icc 1 ⌊X⌋₊ := mem_Icc.mpr (by omega)
      have he (n : ℕ) : normRow s k = n ↔ (normRow s k).toNat = n := by omega
      simp only [he]
      exact sum_ite_eq_of_mem _ _ (fun _ => row h s k) hm
    _ = _ := by
      unfold T
      rw [sum_biUnion]
      · refine sum_congr rfl fun t _ => ?_
        rw [sum_image]
        · refine sum_congr rfl fun s _ => ?_
          simp only [row,jRow,(diag_change t s).1]
        · exact fun _ _ _ _ he => (Prod.mk.inj he).1
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨a,_,rfl⟩ := mem_image.mp hx
        obtain ⟨b,_,he⟩ := mem_image.mp hy
        simp only [Prod.mk.injEq] at he
        omega

theorem jCount_small {X : ℝ} (hX : 0 ≤ X) (hm : 2 ≤ jCount X) :
    2 * (jCount X : ℝ)^2 ≤ X := by
  have hr : 0 ≤ jRad X := Real.sqrt_nonneg _
  have hs : jRad X ^2 = 24*X/23 := Real.sq_sqrt (by positivity)
  have h1 : (jCount X : ℝ) ≤ (jRad X + 1)/2 := Nat.floor_le (by positivity)
  have h2 : 2 ≤ (jCount X : ℝ) := by exact_mod_cast hm
  have h3 : (2*(jCount X : ℝ)-1)^2 ≤ jRad X ^2 := by
    apply sq_le_sq₀ (by linarith) hr |>.mpr
    linarith
  nlinarith [sq_nonneg ((jCount X:ℝ)-2)]

theorem jCount_sharp {X : ℝ} (hX : 1 ≤ X) : (jCount X : ℝ) ≤ Real.sqrt X := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  by_cases hm : 2 ≤ jCount X
  · nlinarith [jCount_small (by linarith : 0 ≤ X) hm]
  · have h1 : (jCount X:ℝ) ≤ 1 := by exact_mod_cast (show jCount X ≤ 1 by omega)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (jCount X)]

theorem jCount_improved {X : ℝ} (hX : 2 ≤ X) : (jCount X : ℝ) ≤ Real.sqrt (X/2) := by
  rw [Real.le_sqrt (by positivity) (by linarith)]
  by_cases hm : 2 ≤ jCount X
  · linarith [jCount_small (by linarith : 0 ≤ X) hm]
  · have h1 : (jCount X:ℝ) ≤ 1 := by exact_mod_cast (show jCount X ≤ 1 by omega)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (jCount X)]

def theta (h : ℤ → ℂ) (X : ℝ) : ℂ :=
  ∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n

theorem twice_theta (h : ℤ → ℂ) {X : ℝ} (hX : 0 ≤ X) :
    2 * theta h X = ∑ t ∈ jRange X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s := by
  rw [← diagonal_exact h hX, theta, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem theta_count {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X : ℝ} (hX : 0 ≤ X) : ‖theta h X‖ ≤ (c:ℝ) * (jCount X:ℝ) := by
  have hc : (jRange X).card = 2 * jCount X := by
    rw [jRange,Int.card_Ico]
    omega
  have h1 : ‖∑ t ∈ jRange X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s‖ ≤ ∑ _t ∈ jRange X, (c:ℝ) := norm_sum_le_of_le _
        (fun t _ => hrow (jt t) (by unfold jt; omega) (jLo X (jt t)) (jHi X (jt t)))
  rw [← twice_theta h hX, norm_mul, Complex.norm_ofNat, sum_const, nsmul_eq_mul, hc] at h1
  push_cast at h1
  linarith

#print axioms diagonal_exact
#print axioms jCount_improved
#print axioms jCount_sharp
#print axioms theta_count
/-- The involution s ↦ j/3−s reverses parity and fixes the norm on every odd
diagonal divisible by 3, without any periodicity requirement. -/
theorem j_cancel_three (h : ℤ → ℂ) (X : ℝ) (t : ℤ) (ht : t%3 = 1) :
    (∑ s ∈ jSlice X (jt t), jRow h (jt t) s) = 0 := by
  let d := (jt t)/3
  have he : jt t = 3*d := by unfold d jt; omega
  have hd : d%2 = 1 := by unfold d jt; omega
  refine sum_involution (fun s _ => d-s) ?_ ?_ ?_ ?_
  · intro s _
    have hsame : jNorm (jt t) (d-s) = jNorm (jt t) s := by
      rw [he,jNorm,jNorm, show 3*(d-s)^2 - 3*d*(d-s) = 3*s^2-3*d*s by ring]
    unfold jRow
    rw [hsame]
    by_cases hs : s%2 = 0
    · simp [hs, show (d-s)%2 ≠ 0 by omega]
    · simp [hs, show (d-s)%2 = 0 by omega]
  · intro s _ _
    omega
  · intro s hs
    rw [jSlice,mem_Icc,jLo,jHi,Int.ceil_le,Int.le_floor] at hs ⊢
    have hreal : (jt t:ℝ) = 3*(d:ℝ) := by exact_mod_cast he
    rw [Int.cast_sub]
    constructor <;> linarith [hs.1,hs.2]
  · intro s _
    omega

def survivors (X : ℝ) := (jRange X).filter fun t => ¬ t%3 = 1
def pairs (X : ℝ) := (2*jCount X + 1)/3

theorem survivors_card (X : ℝ) : (survivors X).card = 2*pairs X := by
  let q : ℕ := (jCount X + 1)/3
  have hd : (Ico (-(q:ℤ)) q).card = ((jRange X).filter fun t => t%3 = 1).card := by
    refine card_bij (fun i _ => 3*i+1) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter,jRange,mem_Ico]
      rw [mem_Ico] at hi
      unfold q at hi
      omega
    · intro i _ j _ he
      omega
    · intro t ht
      rw [mem_filter,jRange,mem_Ico] at ht
      refine ⟨t/3, ?_, by omega⟩
      rw [mem_Ico]
      unfold q
      omega
  have hs := (jRange X).card_filter_add_card_filter_not (fun t => t%3 = 1)
  rw [← hd,Int.card_Ico] at hs
  unfold survivors pairs jRange
  unfold jRange q at hs
  rw [Int.card_Ico] at hs
  omega

theorem theta_survivors {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X : ℝ} (hX : 0 ≤ X) : ‖theta h X‖ ≤ (c:ℝ) * (pairs X:ℝ) := by
  have he : 2 * theta h X = ∑ t ∈ survivors X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s := by
    rw [twice_theta h hX]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro t ht hn
    exact j_cancel_three h X t (by by_contra hne; exact hn (mem_filter.mpr ⟨ht,hne⟩))
  have h1 : ‖∑ t ∈ survivors X, ∑ s ∈ jSlice X (jt t), jRow h (jt t) s‖ ≤
      ∑ _t ∈ survivors X, (c:ℝ) :=
    norm_sum_le_of_le _ fun t _ => hrow (jt t) (by unfold jt; omega) (jLo X (jt t)) (jHi X (jt t))
  rw [← he, norm_mul, Complex.norm_ofNat, sum_const, nsmul_eq_mul, survivors_card] at h1
  push_cast at h1
  linarith

theorem pairs_le (X : ℝ) : (pairs X : ℝ) ≤ (jRad X + 2)/3 := by
  have hr : 0 ≤ jRad X := Real.sqrt_nonneg _
  have h1 : (jCount X : ℝ) ≤ (jRad X + 1)/2 := Nat.floor_le (by positivity)
  have h2 : 3*(pairs X:ℝ) ≤ 2*(jCount X:ℝ)+1 := by
    exact_mod_cast (show 3*pairs X ≤ 2*jCount X+1 by unfold pairs; omega)
  linarith

#print axioms j_cancel_three
#print axioms survivors_card
#print axioms theta_survivors
#print axioms pairs_le

theorem pairs_five {X : ℝ} (hX : 0 ≤ X) (hp : 2 ≤ pairs X) :
    5 * (pairs X : ℝ)^2 ≤ X := by
  have hr : 0 ≤ jRad X := Real.sqrt_nonneg _
  have hs : jRad X ^2 = 24*X/23 := Real.sq_sqrt (by positivity)
  have h1 : (jCount X : ℝ) ≤ (jRad X + 1)/2 := Nat.floor_le (by positivity)
  by_cases he : pairs X = 2
  · have hm : 3 ≤ (jCount X:ℝ) := by
      exact_mod_cast (show 3 ≤ jCount X by unfold pairs at he; omega)
    have h5 : 5 ≤ jRad X := by linarith
    rw [he]
    norm_num
    nlinarith
  · have h3 : 3 ≤ (pairs X:ℝ) := by exact_mod_cast (show 3 ≤ pairs X by omega)
    have hb := pairs_le X
    have hl : 3*(pairs X:ℝ)-2 ≤ jRad X := by linarith
    have hl2 : (3*(pairs X:ℝ)-2)^2 ≤ jRad X ^2 :=
      (sq_le_sq₀ (by linarith) hr).mpr hl
    nlinarith [sq_nonneg ((pairs X:ℝ)-3)]

theorem pairs_uniform {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    (pairs X : ℝ) ≤ Real.sqrt (X/K) := by
  have hx : 0 ≤ X := (hK.le.trans hX)
  rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ hK]
  by_cases hp : 2 ≤ pairs X
  · nlinarith [pairs_five hx hp, mul_nonneg (sq_nonneg (pairs X:ℝ)) (sub_nonneg.mpr hk)]
  · have h1 : (pairs X:ℝ) ≤ 1 := by exact_mod_cast (show pairs X ≤ 1 by omega)
    have h2 : (pairs X:ℝ)^2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) (pairs X)]
    nlinarith

theorem theta_uniform {c : ℕ} (h : ℤ → ℂ)
    (hrow : ∀ j : ℤ, j % 2 = 1 → ∀ a b : ℤ, ‖∑ s ∈ Icc a b, jRow h j s‖ ≤ (c:ℝ))
    {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * Real.sqrt (X/K) :=
  (theta_survivors h hrow (hK.le.trans hX)).trans
    (mul_le_mul_of_nonneg_left (pairs_uniform hK hk hX) (by positivity))

#print axioms pairs_five
#print axioms theta_uniform


theorem periodic_pairs {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * (pairs X:ℝ) :=
  theta_survivors h (j_bound hc h hp hb) hX

theorem periodic_asymptotic {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * ((Real.sqrt (24*X/23)+2)/3) :=
  (periodic_pairs hc h hp hb hX).trans (mul_le_mul_of_nonneg_left (pairs_le X) (by positivity))

theorem periodic_uniform {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X K : ℝ} (hK : 0 < K) (hk : K ≤ 5) (hX : K ≤ X) :
    ‖theta h X‖ ≤ (c:ℝ) * Real.sqrt (X/K) :=
  theta_uniform h (j_bound hc h hp hb) hK hk hX

theorem periodic_sharp {c : ℕ} (hc : 0 < c) (h : ℤ → ℂ)
    (hp : Function.Periodic h (c : ℤ)) (hb : ∀ n, ‖h n‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) :
    ‖∑ n ∈ Icc (1 : ℕ) ⌊X⌋₊, (((reps A n : ℂ) - (reps B n : ℂ))/2) * h n‖ ≤
      (c:ℝ) * Real.sqrt X := by
  simpa only [theta,div_one] using periodic_uniform hc h hp hb (by norm_num) (by norm_num) hX

#print axioms periodic_pairs
#print axioms periodic_asymptotic
#print axioms periodic_uniform
#print axioms periodic_sharp

end E31
