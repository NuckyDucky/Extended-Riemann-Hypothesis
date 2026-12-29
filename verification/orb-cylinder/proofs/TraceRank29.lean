import DeterminantHeight
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-! A modular correction need not have small rank. Bounding just the
unwrapped real table still gives a quantitative rank obstruction. -/
noncomputable section
namespace FieldTarget.TraceRank29
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mixed (F E : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of (s.piecewise F.row E.row)

theorem expansion (F E : Matrix ι ι ℝ) :
    (F+E).det = ∑ s : Finset ι, (mixed F E s).det := by
  let D := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  exact D.map_add_univ F.row E.row

theorem surviving (F E : Matrix ι ι ℝ) (s : Finset ι)
    (h : (mixed F E s).det ≠ 0) : s.card ≤ F.rank := by
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero h
  have hs : LinearIndependent ℝ (F.submatrix (Subtype.val : s → ι) id).row := by
    have hh := hi.comp (Subtype.val : s → ι) Subtype.val_injective
    have eq : (mixed F E s).row ∘ (Subtype.val : s → ι) =
        (F.submatrix (Subtype.val : s → ι) id).row := by
      funext i j
      simp [mixed,Finset.piecewise]
    rw [eq] at hh
    exact hh
  have he := F.rank_submatrix_le (Subtype.val : s → ι) id
  rw [hs.rank_matrix, Fintype.card_coe] at he
  exact he

def length (F : Matrix ι ι ℝ) (i : ι) := Real.sqrt (∑ j, F i j ^ 2)

theorem rank_budget (F E : Matrix ι ι ℝ) {C e : ℝ} (hc : 1 ≤ C) (he : 0 ≤ e)
    (hf : ∀ i, length F i ≤ e*C) (hr : ∀ i, length E i ≤ e) :
    |(F+E).det| ≤ (2*e)^Fintype.card ι * C^F.rank := by
  have hC : 0 ≤ C := by linarith
  have bound (s : Finset ι) : |(mixed F E s).det| ≤ e^Fintype.card ι * C^F.rank := by
    by_cases hz : (mixed F E s).det = 0
    · rw [hz,abs_zero]
      positivity
    have hs := surviving F E s hz
    refine (DeterminantBudget.hadamard _).trans ?_
    calc
      _ ≤ ∏ i, e*(if i ∈ s then C else 1) := by
        apply Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _)
        intro i _
        by_cases hi : i ∈ s
        · simpa [mixed,length,Finset.piecewise,hi] using hf i
        · simpa [mixed,length,Finset.piecewise,hi] using hr i
      _ = e^Fintype.card ι * C^s.card := by
        rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem s (fun _ => C)]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hs) (by positivity)
  rw [expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun s _ => bound s)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul,mul_pow]
  push_cast
  ring

theorem integer_floor (M : ℕ) (hm : 1 < M) (Z : Matrix ι ι ℤ) :
    1 ≤ |(((1 : Matrix ι ι ℤ) + (M:ℤ) • Z).det : ℝ)| := by
  let : Fact (1 < M) := ⟨hm⟩
  let G : Matrix ι ι ℤ := 1 + (M:ℤ) • Z
  have hmod : G.map (fun x : ℤ => (x : ZMod M)) = 1 := by
    ext i j
    simp only [G,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have hdet : (G.det : ZMod M) = 1 := by rw [Int.cast_det,hmod,Matrix.det_one]
  have hn : G.det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact zero_ne_one hdet
  have habs : (1:ℤ) ≤ |G.det| := by have := abs_pos.mpr hn; omega
  change 1 ≤ |(G.det : ℝ)|
  exact_mod_cast habs

omit [DecidableEq ι] in
theorem row_le (F : Matrix ι ι ℝ) {N C : ℝ} (hn : 0 ≤ N)
    (hc : 0 ≤ C) (hd : (Fintype.card ι : ℝ) ≤ N^2)
    (hf : ∀ i j, |F i j| ≤ C) (i : ι) : length F i ≤ N*C := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hn hc,?_⟩
  calc
    _ ≤ ∑ _j : ι, C^2 := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i j) 2
    _ = (Fintype.card ι : ℝ) * C^2 := by simp
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem modular (F : Matrix ι ι ℝ) (Z : Matrix ι ι ℤ) (M : ℕ) (hm : 1 < M)
    {N C : ℝ} (hn : 0 ≤ N) (hc : 1 ≤ C) (hd : (Fintype.card ι : ℝ) ≤ N^2)
    (hf : ∀ i j, |F i j| ≤ C)
    (he : ∀ i j, |F i j - (if i = j then 1 else 0) - M * (Z i j : ℝ)| ≤ 1/M) :
    1 ≤ (2*(N*(1/(M:ℝ))))^Fintype.card ι * ((M:ℝ)*C)^F.rank := by
  let G : Matrix ι ι ℤ := 1 + (M:ℤ) • Z
  let T : Matrix ι ι ℝ := G.map fun x => (x:ℝ)
  have ht : 1 ≤ |T.det| := by
    unfold T
    rw [← Int.cast_det]
    exact integer_floor M hm Z
  have err (i j : ι) : |(T-F) i j| ≤ 1/(M:ℝ) := by
    have e : (T-F) i j = -(F i j - (if i = j then 1 else 0) - M * (Z i j : ℝ)) := by
      simp only [T,G,Matrix.sub_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      by_cases eq : i = j <;> simp [Matrix.one_apply,eq] <;> ring
    rw [e,abs_neg]
    exact he i j
  have hM : 1 < (M:ℝ) := by exact_mod_cast hm
  have hm' : (M:ℝ) ≠ 0 := by linarith
  have bf (i : ι) : length F i ≤ N*(1/(M:ℝ))*(M*C) := by
    rw [show N*(1/(M:ℝ))*(M*C) = N*C by field_simp]
    exact row_le F hn (by linarith) hd hf i
  have h := rank_budget F (T-F) (one_le_mul_of_one_le_of_one_le hM.le hc)
    (by positivity) bf (row_le _ hn (by positivity) hd err)
  rw [show F + (T-F) = T by abel] at h
  exact ht.trans h

/-- The integer numerator version of the bound, avoiding real division by w. -/
theorem dyadic (F : Matrix ι ι ℝ) (Z : Matrix ι ι ℤ) (w A B : ℕ)
    (hw : 0 < w) (ha : 0 < A)
    (hd : Fintype.card ι ≤ (2^w)^2)
    (hf : ∀ i j, |F i j| ≤ (2:ℝ)^(w*(A+B)))
    (he : ∀ i j, |F i j - (if i = j then 1 else 0) - (2:ℝ)^(w*A) * Z i j| ≤
      1/(2:ℝ)^(w*A)) :
    w*A*Fintype.card ι ≤ (1+w)*Fintype.card ι + (w*A+w*(A+B))*F.rank := by
  have hm : 1 < (2:ℕ)^(w*A) := one_lt_pow₀ (by decide) (Nat.mul_pos hw ha).ne'
  have hc : (1:ℝ) ≤ 2^(w*(A+B)) := one_le_pow₀ (by norm_num)
  have hr := modular F Z _ hm (N := (2:ℝ)^w) (by positivity) hc
    (by exact_mod_cast hd) hf (by simpa using he)
  push_cast at hr
  rw [show 2*((2:ℝ)^w*(1/(2:ℝ)^(w*A))) =
      2^(1+w)/(2:ℝ)^(w*A) by rw [pow_add,pow_one]; ring,
    div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,
    ← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_add] at hr
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hr

def left (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re,-q.imI,-q.imJ,-q.imK]
def right (q : Quaternion ℝ) : Fin 4 → ℝ := ![q.re,q.imI,q.imJ,q.imK]

omit [DecidableEq ι] in
theorem block_rank {κ : Type*} [Fintype κ] (F : Matrix ι ι ℝ)
    (U V : ι → κ → Quaternion ℝ)
    (h : ∀ i j, F i j = ∑ k, (U i k * V j k).re) :
    F.rank ≤ Fintype.card κ * 4 := by
  let P : Matrix ι (κ × Fin 4) ℝ := Matrix.of fun i k => left (U i k.1) k.2
  let Q : Matrix (κ × Fin 4) ι ℝ := Matrix.of fun k j => right (V j k.1) k.2
  have he : F = P * Q := by
    ext i j
    rw [h,Matrix.mul_apply,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [P,Q,left,right,Fin.sum_univ_succ]
    ring
  rw [he]
  simpa using (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)

theorem fourteenth {w A n r : ℕ} (hw : 2 ≤ w) (ha : 2 ≤ A)
    (h : w*A*n ≤ (1+w)*n + (w*A+w*(A+3))*r) : n ≤ 14*r := by
  have h₁ : w*2 ≤ w*A := Nat.mul_le_mul_left w ha
  have h₂ : w*A+w*(A+3)+14*(1+w) ≤ 14*(w*A) := by
    rw [Nat.mul_add]
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1+w ≤ w*A by omega)
  have hp : 0 < k := by omega
  have hb : w*A+w*(A+3) ≤ k*14 := by omega
  have hn : k*n ≤ (w*A+w*(A+3))*r := by
    have e : w*A*n = (1+w)*n + k*n := by rw [hk,Nat.add_mul]
    omega
  have hs := hn.trans (Nat.mul_le_mul_right r hb)
  rw [Nat.mul_assoc] at hs
  exact le_of_mul_le_mul_left hs hp

#print axioms block_rank
#print axioms fourteenth
#print axioms dyadic
#print axioms surviving
#print axioms rank_budget
#print axioms integer_floor
#print axioms modular

/-- Precision can grow arbitrarily without forcing rank above half. -/
def paired (ι : Type*) [DecidableEq ι] (M : ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then
    (if i.2 = j.2 then 1 else if i.2 = 0 then M else 1/M) else 0

def wrap (ι : Type*) [DecidableEq ι] : Matrix (ι × Fin 2) (ι × Fin 2) ℤ :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2 = 0 ∧ j.2 = 1 then 1 else 0

theorem paired_tolerance {M : ℝ} (hm : 1 < M) (i j : ι × Fin 2) :
    |paired ι M i j| ≤ M ∧
    |paired ι M i j - (if i = j then 1 else 0) - M * (wrap ι i j:ℝ)| ≤ 1/M := by
  have hp : 0 < M := by linarith
  have hi : 1/M ≤ M := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have hn : 0 ≤ 1/M := by positivity
  obtain ⟨x,a⟩ := i
  obtain ⟨y,b⟩ := j
  by_cases h : x = y
  · subst y
    fin_cases a <;> fin_cases b <;>
      norm_num [paired,wrap,abs_of_pos hp,abs_of_nonneg hn,hm.le,hi,hn]
    all_goals first | exact hp.le | simpa only [one_div] using hi
  · simp [paired,wrap,h,hp.le]

theorem paired_rank {M : ℝ} (hm : 1 < M) : (paired ι M).rank = Fintype.card ι := by
  have hp : M ≠ 0 := by linarith
  let P : Matrix (ι × Fin 2) ι ℝ :=
    Matrix.of fun i k => if i.1 = k then (if i.2 = 0 then 1 else 1/M) else 0
  let R : Matrix ι (ι × Fin 2) ℝ :=
    Matrix.of fun k j => if k = j.1 then (if j.2 = 0 then 1 else M) else 0
  have e : paired ι M = P * R := by
    ext ⟨x,a⟩ ⟨y,b⟩
    fin_cases a <;> fin_cases b <;>
      by_cases h : x = y <;> simp [paired,P,R,Matrix.mul_apply,h,hp,ite_mul,mul_ite]
  let f : ι → ι × Fin 2 := fun i => (i,0)
  have d : (paired ι M).submatrix f f = 1 := by
    ext i j
    simp [Matrix.one_apply,paired,f]
  apply le_antisymm
  · rw [e]
    exact (Matrix.rank_mul_le_left P R).trans (Matrix.rank_le_card_width P)
  · have h := (paired ι M).rank_submatrix_le f f
    rwa [d,Matrix.rank_one] at h

#print axioms paired_tolerance
#print axioms paired_rank

end FieldTarget.TraceRank29
