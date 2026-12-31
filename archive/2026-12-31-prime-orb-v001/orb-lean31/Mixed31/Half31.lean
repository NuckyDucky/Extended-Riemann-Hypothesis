import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- HalfPair31/HalfPair31.lean -/
noncomputable section
namespace PrimeOrb.HalfPair31
open Polynomial Finset

def P {ι : Type*} (s : Finset ι) (z : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (z i))

variable {ι : Type*} [DecidableEq ι]

private lemma erase_factor {s : Finset ι} (z : ι → ℂ) {i : ι} (hi : i ∈ s) :
    (X - C (z i)) * P (s.erase i) z = P s z :=
  Finset.mul_prod_erase s (fun j => X - C (z j)) hi

private lemma dx (s : Finset ι) (z : ι → ℂ) :
    derivative (P s z) = ∑ j ∈ s, P (s.erase j) z := by
  unfold P
  rw [derivative_prod_finset]
  simp

private lemma euler (Q : ℂ[X]) (d : ℕ) :
    (X * derivative Q).coeff d = (d:ℂ) * Q.coeff d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- The unbalanced formula, with an arbitrary offset a. -/
theorem weighted (s : Finset ι) (z : ι → ℂ) (a : ℂ) (d : ℕ) :
    (∑ j ∈ s, (a+z j) * (P (s.erase j) z).coeff d) =
      a * ((P s z).coeff (d+1) * (d+1)) +
      (d:ℂ) * (P s z).coeff d - s.card * (P s z).coeff d := by
  have h : (∑ j ∈ s, C (a+z j) * P (s.erase j) z) =
      (C a + X) * derivative (P s z) - ∑ _j ∈ s, P s z := by
    rw [dx,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← erase_factor z hj,map_add]
    ring
  have hc := congrArg (fun Q : ℂ[X] => Q.coeff d) h
  simp only [finsetSum_coeff,coeff_C_mul,coeff_sub,add_mul,coeff_add,euler,
    coeff_derivative] at hc
  simpa only [Finset.sum_const,nsmul_eq_mul,add_mul] using hc

theorem half_pair {s : Finset ι} (z : ι → ℂ) {d : ℕ} {i : ι}
    (hs : s.card = 2*(d+1)) (hi : i ∈ s) :
    ((d:ℂ)+1) * (P s z).coeff (d+1) =
      - ∑ j ∈ s.erase i, (z i+z j) * (P ((s.erase i).erase j) z).coeff d := by
  have hc : (s.erase i).card = 2*d+1 := by
    rw [Finset.card_erase_of_mem hi,hs]
    omega
  rw [weighted,hc,← erase_factor z hi,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
  push_cast
  ring

#print axioms weighted
#print axioms half_pair
end PrimeOrb.HalfPair31
end

/- HalfKernel31/HalfKernel31.lean -/
namespace PrimeOrb.HalfKernel31
open Finset Polynomial
noncomputable section
variable {ι : Type*}
def m (s : Finset ι) (z c : ι → ℂ) (l : ℤ) : ℂ := ∑ i ∈ s, c i * (z i)^l

variable {s : Finset ι} {z : ι → ℂ} {d : ℕ} {P : ℂ[X]}

/-- Pair an arbitrary test polynomial with the translated moment sequence. -/
theorem pairing (c : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) :
    ∑ k ∈ range (2*d+1), P.coeff k * m s z c ((k:ℤ)-d) =
      ∑ i ∈ s, c i * (z i)^(-(d:ℤ)) * P.eval (z i) := by
  unfold m
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hp)),Finset.mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [sub_eq_add_neg,zpow_add₀ (hz i hi),zpow_natCast]
  ring

theorem annihilate (c : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0) :
    ∑ k ∈ range (2*d+1), P.coeff k * m s z c ((k:ℤ)-d) = 0 := by
  rw [pairing c hz hp]
  exact sum_eq_zero fun i hi => by rw [he i hi,mul_zero]

variable {c : ι → ℂ}
theorem central (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ l : ℤ, l≠0 → |l| ≤ (d:ℤ) → m s z c l=0) :
    m s z c 0=0 := by
  have e := annihilate c hz hp he
  rw [sum_eq_single_of_mem d (mem_range.mpr (by omega)),sub_self] at e
  · exact (mul_eq_zero.mp e).resolve_left hd
  · intro k hk hkd
    have h := mem_range.mp hk
    rw [hm _ (by omega) (abs_le.mpr (by omega)),mul_zero]

theorem central_pm (hz : ∀ i ∈ s, z i ≠ 0)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ d → m s z c k=0 ∧ m s z c (-(k:ℤ))=0) :
    m s z c 0=0 := by
  apply central hz hp he hd
  intro l hl hb
  have h := abs_le.mp hb
  rcases lt_or_gt_of_ne hl with hn|hn
  · have e : l= -(((-l).toNat:ℕ):ℤ) := by omega
    rw [e]
    exact (hm _ (by omega) (by omega)).2
  · have e : l=(l.toNat:ℤ) := by omega
    rw [e]
    exact (hm _ (by omega) (by omega)).1

/-- The full window even accommodates one extra point. -/
theorem recover (hz : ∀ i ∈ s, z i ≠ 0) (hinj : Set.InjOn z (s : Set ι))
    (hs : s.card ≤ 2*d+1)
    (hm : ∀ l : ℤ, |l| ≤ (d:ℤ) → m s z c l=0) :
    ∀ i ∈ s, c i=0 := by
  classical
  intro i hi
  let Q : ℂ[X] := ∏ j ∈ s.erase i, (X-C (z j))
  have hq : Q.degree ≤ ↑(2*d:ℕ) := by
    apply degree_le_of_natDegree_le
    unfold Q
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (z j))]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    have e := card_erase_add_one hi
    omega
  have hn : Q.eval (z i)≠0 := by
    unfold Q
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr ?_
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr fun e => hne (hinj hj' hi e.symm)
  have eq := pairing c hz hq
  have he : (∑ k ∈ range (2*d+1), Q.coeff k*m s z c ((k:ℤ)-d))=0 := by
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    rw [hm _ (abs_le.mpr (by omega)),mul_zero]
  rw [he,sum_eq_single_of_mem i hi] at eq
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right hn)).resolve_right
      (zpow_ne_zero _ (hz i hi))
  · intro j hj hji
    unfold Q
    rw [eval_prod,prod_eq_zero (mem_erase.mpr ⟨hji,hj⟩) (by simp),mul_zero]

theorem all_zero (hz : ∀ i ∈ s, z i ≠ 0) (hinj : Set.InjOn z (s : Set ι))
    (hs : s.card ≤ 2*d)
    (hp : P.degree ≤ ↑(2*d : ℕ)) (he : ∀ i ∈ s, P.eval (z i)=0)
    (hd : P.coeff d≠0)
    (hm : ∀ l : ℤ, l≠0 → |l| ≤ (d:ℤ) → m s z c l=0) :
    ∀ i ∈ s, c i=0 := by
  apply recover hz hinj (Nat.le_succ_of_le hs)
  intro l hl
  by_cases h : l=0
  · subst l; exact central hz hp he hd hm
  · exact hm l h hl

#print axioms pairing
#print axioms annihilate
#print axioms central
#print axioms central_pm
#print axioms recover
#print axioms all_zero
end

end PrimeOrb.HalfKernel31

/- Mixed31/Half.lean.in -/
noncomputable section
namespace PrimeOrb.Half31
open Finset Polynomial Real PrimeOrb.HalfKernel31 PrimeOrb.HalfPair31
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
set_option maxRecDepth 4200
def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
theorem nonzero (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _
theorem unit (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
theorem add (a b : ℝ) : cis a * cis b = cis (a+b) := by
  simp only [cis,← Complex.exp_add,Complex.ofReal_add,add_mul]
theorem pair (a b : ℝ) :
    cis (-a/2)*cis (-b/2)*(cis a+cis b) = ((2*cos ((a-b)/2):ℝ):ℂ) := by
  rw [mul_add,add,add,add,show -a/2+-b/2+a=(a-b)/2 by ring,
      show -a/2+-b/2+b= -((a-b)/2) by ring]
  unfold cis
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,cos_neg,sin_neg]
  push_cast
  ring

variable {ι : Type*} [DecidableEq ι]
def rot (s : Finset ι) (t : ι → ℝ) := ∏ i ∈ s, cis (-t i/2)
def middle (s : Finset ι) (t : ι → ℝ) (d : ℕ) :=
  (-1:ℂ)^d * rot s t * (P s (fun i => cis (t i))).coeff d

theorem recursion (s : Finset ι) (t : ι → ℝ) {d : ℕ} {i : ι}
    (hs : s.card = 2*(d+1)) (hi : i ∈ s) :
    ((d:ℝ)+1)*(middle s t (d+1)).re =
      ∑ j ∈ s.erase i, 2*cos ((t i-t j)/2)*(middle ((s.erase i).erase j) t d).re := by
  have e : ((d:ℂ)+1)*middle s t (d+1) =
      ∑ j ∈ s.erase i, ((2*cos ((t i-t j)/2):ℝ):ℂ)*middle ((s.erase i).erase j) t d := by
    unfold middle
    rw [mul_left_comm,half_pair _ hs hi,mul_neg,mul_sum,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hr : rot s t = cis (-t i/2)*(cis (-t j/2)*rot ((s.erase i).erase j) t) := by
      unfold rot
      rw [mul_prod_erase _ (fun k => cis (-t k/2)) hj,mul_prod_erase _ (fun k => cis (-t k/2)) hi]
    rw [← pair,hr,pow_succ]
    ring
  have f := congrArg Complex.re e
  simpa only [Complex.re_sum,Complex.mul_re,Complex.add_re,Complex.natCast_re,Complex.one_re,
    Complex.add_im,Complex.natCast_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
    add_zero,zero_mul,sub_zero] using f

theorem central_lower (d : ℕ) (s : Finset ι) (t : ι → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hs : s.card=2*d) (h : ∀ i ∈ s, ∀ j ∈ s, a ≤ cos ((t i-t j)/2)) :
    (Nat.centralBinom d:ℝ)*a^d ≤ (middle s t d).re := by
  induction d generalizing s with
  | zero =>
    have hh : s=∅ := card_eq_zero.mp (by omega)
    simp [hh,middle,P,rot,Nat.centralBinom_zero]
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<s.card)
    have hc : (s.erase i).card = 2*d+1 := by rw [card_erase_of_mem hi,hs]; omega
    have hb : ((d:ℝ)+1)*Nat.centralBinom (d+1)=2*(2*(d:ℝ)+1)*Nat.centralBinom d := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ d
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)+1 by positivity)
    rw [recursion s t hs hi]
    calc
      _ = ∑ _j ∈ s.erase i, 2*a*((Nat.centralBinom d:ℝ)*a^d) := by
        rw [sum_const,hc,nsmul_eq_mul,← mul_assoc,hb,pow_succ]
        push_cast
        ring
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have he : ((s.erase i).erase j).card = 2*d := by rw [card_erase_of_mem hj,hc]; omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h i hi j (mem_of_mem_erase hj)) (by norm_num))
          (ih _ he (fun k hk l hl => h k (mem_of_mem_erase (mem_of_mem_erase hk)) l
            (mem_of_mem_erase (mem_of_mem_erase hl)))) (by positivity)
          (mul_nonneg (by norm_num) (ha.trans (h i hi _ (mem_of_mem_erase hj))))

theorem coefficient (d : ℕ) (s : Finset ι) (t : ι → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hs : s.card=2*d) (h : ∀ i ∈ s, ∀ j ∈ s, a ≤ cos ((t i-t j)/2)) :
    (Nat.centralBinom d:ℝ)*a^d ≤ ‖(P s (fun i => cis (t i))).coeff d‖ := by
  have he := (central_lower d s t a ha hs h).trans (Complex.re_le_norm _)
  simpa [middle,rot,norm_mul,norm_prod,unit] using he

theorem missing (s : Finset ι) (t c : ι → ℝ)
    {d : ℕ} (hs : s.card ≤ 2*d) (arc : ∀ i ∈ s, |t i| ≤ π/3)
    (hm : ∀ l : ℕ, 1 ≤ l → l ≤ d → m s (fun i => cis (t i)) (fun i => (c i:ℂ)) l=0) :
    m s (fun i => cis (t i)) (fun i => (c i:ℂ)) 0=0 := by
  let v := s.disjSum (range (2*d-s.card))
  let a : ι ⊕ ℕ → ℝ := Sum.elim t (fun _ => 0)
  have hv : v.card = 2*d := by unfold v; rw [card_disjSum,card_range]; omega
  have hb : ∀ i ∈ v, |a i| ≤ π/3 := by
    rintro (i|i) hi
    · exact arc _ (inl_mem_disjSum.mp hi)
    · simp only [a,Sum.elim_inr,abs_zero]; positivity
  let Q := P v (fun i => cis (a i))
  have hq : Q.degree ≤ ↑(2*d : ℕ) := by
    apply degree_le_of_natDegree_le
    unfold Q P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [hv]
  have hr (i : ι) (hi : i ∈ s) : Q.eval (cis (t i))=0 := by
    unfold Q P
    rw [eval_prod]
    exact prod_eq_zero (inl_mem_disjSum.mpr hi) (by simp [a])
  have hmid : Q.coeff d≠0 := by
    have he := coefficient d v a (1/2) (by norm_num) hv (by
      intro i hi j hj
      have h : |(a i-a j)/2| ≤ π/3 := by
        obtain ⟨h1,h2⟩ := abs_le.mp (hb i hi)
        obtain ⟨h3,h4⟩ := abs_le.mp (hb j hj)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [← cos_pi_div_three,← cos_abs ((a i-a j)/2)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h)
    exact norm_pos_iff.mp ((mul_pos (by exact_mod_cast Nat.centralBinom_pos d)
      (by positivity)).trans_le he)
  apply central_pm (fun i _ => nonzero (t i)) hq hr hmid
  intro k hk hu
  refine ⟨hm k hk hu,?_⟩
  have ht := congrArg (starRingEnd ℂ) (hm k hk hu)
  simp only [m,map_sum,map_mul,Complex.conj_ofReal,map_zpow₀,map_zero] at ht
  simpa only [m,zpow_neg,← inv_zpow,Complex.inv_eq_conj (unit _)] using ht

/-- No zero-frequency reading is necessary. Real coefficients provide the
negative frequencies. Actual repeated nodes have to be combined first. -/
theorem recover (s : Finset ι) (t c : ι → ℝ)
    {d : ℕ} (hs : s.card ≤ 2*d) (arc : ∀ i ∈ s, |t i| ≤ π/3)
    (hinj : Set.InjOn (fun i => cis (t i)) (s : Set ι))
    (hm : ∀ l : ℕ, 1 ≤ l → l ≤ d → m s (fun i => cis (t i)) (fun i => (c i:ℂ)) l=0) :
    ∀ i ∈ s, c i = 0 := by
  have neg (k : ℕ) (hk : 1≤k) (hu : k≤d) :
      m s (fun i => cis (t i)) (fun i => (c i:ℂ)) (-(k:ℤ))=0 := by
    have ht := congrArg (starRingEnd ℂ) (hm k hk hu)
    simp only [m,map_sum,map_mul,Complex.conj_ofReal,map_zpow₀,map_zero] at ht
    simpa only [m,zpow_neg,← inv_zpow,Complex.inv_eq_conj (unit _)] using ht
  have window : ∀ l : ℤ, |l| ≤ (d:ℤ) → m s (fun i => cis (t i)) (fun i => (c i:ℂ)) l=0 := by
    intro l hl
    obtain ⟨h,h'⟩ := abs_le.mp hl
    rcases lt_trichotomy l 0 with a|a|a
    · rw [show l= -(((-l).toNat:ℕ):ℤ) by omega]
      exact neg _ (by omega) (by omega)
    · rw [a]; exact missing s t c hs arc hm
    · rw [show l=(l.toNat:ℤ) by omega]
      exact hm _ (by omega) (by omega)
  intro i hi
  exact Complex.ofReal_eq_zero.mp (PrimeOrb.HalfKernel31.recover
    (fun i _ => nonzero (t i)) hinj (Nat.le_succ_of_le hs) window i hi)

theorem unique (s : Finset ι) (t c b : ι → ℝ)
    {d : ℕ} (hs : s.card ≤ 2*d) (arc : ∀ i ∈ s, |t i| ≤ π/3)
    (hinj : Set.InjOn (fun i => cis (t i)) (s : Set ι))
    (hm : ∀ l : ℕ, 1 ≤ l → l ≤ d →
      m s (fun i => cis (t i)) (fun i => (c i:ℂ)) l =
      m s (fun i => cis (t i)) (fun i => (b i:ℂ)) l) :
    ∀ i ∈ s, c i=b i := by
  have hz : ∀ l : ℕ, 1 ≤ l → l ≤ d →
       m s (fun i => cis (t i)) (fun i => ((c i-b i:ℝ):ℂ)) l=0 := by
    intro l hl hu
    simpa only [m,Complex.ofReal_sub,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr (hm l hl hu)
  exact fun i hi => sub_eq_zero.mp (recover s t (fun j => c j-b j) hs arc hinj hz i hi)

#print axioms unique
#print axioms recover
#print axioms pair
#print axioms recursion
#print axioms central_lower
#print axioms coefficient
#print axioms missing
end PrimeOrb.Half31
end
