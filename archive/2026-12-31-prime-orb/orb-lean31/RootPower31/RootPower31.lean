import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
open Polynomial
noncomputable section
namespace PrimeOrb.RootSquare
def count (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  (Finset.univ.filter (fun a : K => a^3-a-1=0)).card
def f (K : Type*) [Field K] : K[X] := X^3-X-1
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

lemma deg : (f K).natDegree=3 := by unfold f; compute_degree!
lemma mon : (f K).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one 3 deg.le ?_
  rw [f,coeff_sub,coeff_sub,coeff_X_pow,coeff_X,coeff_one]; norm_num
lemma count_roots : count K = (f K).roots.toFinset.card := by
  unfold count
  congr 1
  ext x
  rw [Multiset.mem_toFinset,mem_roots (mon (K:=K)).ne_zero]
  simp [IsRoot,f]
lemma split_count (hn : (23:K) ≠ 0) (h : (f K).Splits) : count K=3 := by
  have he : (f K).Separable := by
    have e : (18*X-27)*f K + (-6*X^2+9*X+4)*derivative (f K) = C 23 := by
      simp [f,derivative_pow]
      rw [map_ofNat,map_ofNat]
      ring
    refine ⟨C ((23:K)⁻¹)*(18*X-27),C ((23:K)⁻¹)*(-6*X^2+9*X+4),?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,e,← map_mul,inv_mul_cancel₀ hn,map_one]
  rw [count_roots,Multiset.toFinset_card_of_nodup (nodup_roots he),
    splits_iff_card_roots.mp h,deg]

lemma quad {g : K[X]} (hd : g.natDegree=2) (x : K) (hx : g.IsRoot x) : g.Splits := by
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr hx
  have hn : u ≠ 0 := by
    intro he
    simp [hu,he] at hd
  rw [hu,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hd
  rw [hu]
  exact (Splits.of_natDegree_le_one (by simp)).mul (Splits.of_natDegree_le_one (by omega))

lemma factor (x : K) (hx : x^3-x-1=0) :
    ∃ g : K[X], g.natDegree=2 ∧ f K=(X-C x)*g := by
  have h : (f K).IsRoot x := by simpa [IsRoot,f] using hx
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr h
  have hn : g ≠ 0 := by
    intro he
    exact (mon (K:=K)).ne_zero (by simp [hg,he])
  have e := deg (K:=K)
  rw [hg,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at e
  exact ⟨g,by omega,hg⟩

theorem not_two (hn : (23:K) ≠ 0) : count K ≠ 2 := by
  intro h
  have h1 : 1<count K := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨g,hd,hg⟩ := factor a (Finset.mem_filter.mp ha).2
  have e : (f K).eval b = 0 := by simpa [f] using (Finset.mem_filter.mp hb).2
  rw [hg,eval_mul,eval_sub,eval_X,eval_C] at e
  have hg' := quad hd b ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab.symm))
  have s : (f K).Splits := by
    rw [hg]; exact (Splits.of_natDegree_le_one (by simp)).mul hg'
  exact (by decide : (3:ℕ)≠2) ((split_count hn s).symm.trans h)

lemma ramified (hz : (23:K)=0) : count K=2 := by
  have hn : (10:K) ≠ 3 := by
    intro h
    have ho : (1:K)=0 := by linear_combination 33*h - 10*hz
    exact one_ne_zero ho
  have e : (Finset.univ.filter (fun x : K => x^3-x-1=0)) = {10,3} := by
    ext x
    have he : x^3-x-1=(x-10)^2*(x-3) := by linear_combination (x^2-7*x+13)*hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [he]
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,Finset.mem_insert,Finset.mem_singleton]
  rw [count,e,Finset.card_pair hn]
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
theorem count23 : count (ZMod 23)=2 := ramified (by decide)

variable (p : ℕ) [Fact p.Prime]
lemma char_ne (hp : p ≠ 23) : (23 : ZMod p) ≠ 0 := by
  have hn : p.Prime := Fact.out
  have he : ¬ p ∣ 23 := by
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hn (by decide : Nat.Prime 23)).mp h)
  simpa using (mt (CharP.cast_eq_zero_iff (ZMod p) p 23).mp he)
theorem count_ne_two (hp : p ≠ 23) : count (ZMod p) ≠ 2 := not_two (char_ne p hp)

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K] [alg : Algebra (ZMod p) K]
include alg

set_option maxHeartbeats 1200000 in
lemma quadratic_split_even {n : ℕ} (hk : Fintype.card K=p^n) (heven : 2 ∣ n)
    (g : (ZMod p)[X]) (hd : g.natDegree=2) : (g.map (algebraMap (ZMod p) K)).Splits := by
  by_cases h : ∃ x, g.IsRoot x
  · obtain ⟨x,hx⟩ := h
    exact (quad hd x hx).map _
  have hi := irreducible_of_degree_le_three_of_not_isRoot (p:=g) (by rw [hd]; decide) (not_exists.mp h)
  have he := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=n)).mp (by rw [hd]; exact heven)
  rw [Nat.card_eq_fintype_card,ZMod.card,← hk] at he
  exact (FiniteField.splits_X_pow_card_sub_X p (K:=K)).of_dvd
    (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ he)

lemma no_root_power {n : ℕ} (hk : Fintype.card K=p^n) (hn3 : ¬ 3 ∣ n) (h : ¬ 0<count (ZMod p)) : count K=0 := by
  have hi : Irreducible (f (ZMod p)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
    intro x hx
    exact h (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,IsRoot] using hx⟩⟩)
  by_contra hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  have he : aeval x (f (ZMod p)) = 0 := by simpa [f] using (Finset.mem_filter.mp hx).2
  have hd : f (ZMod p) ∣ X ^ Nat.card (ZMod p) ^ n - X := by
    rw [minpoly.eq_of_irreducible_of_monic hi he mon]
    apply minpoly.dvd
    simp [Nat.card_eq_fintype_card,ZMod.card,← hk,FiniteField.pow_card]
  have e := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hd
  rw [deg] at e
  exact hn3 e


lemma ramified_power (hp : p=23) : count K=2 := by
  let i := algebraMap (ZMod p) K
  apply ramified
  have e : (23:ZMod p)=0 := by
    have e := CharP.cast_eq_zero (ZMod p) p
    rw [show (p : ZMod p)=((23:ℕ):ZMod p) from congrArg Nat.cast hp] at e
    simpa using e
  simpa only [map_ofNat,map_zero] using congrArg i e

set_option maxHeartbeats 1200000 in
theorem no_base_root_count {n : ℕ} (hk : Fintype.card K=p^n) (hp : p ≠ 23)
    (h : ¬ 0<count (ZMod p)) : count K=if 3 ∣ n then 3 else 0 := by
  split_ifs with h3
  · let i := algebraMap (ZMod p) K
    have hn : (23:K) ≠ 0 := by
      simpa only [map_ofNat] using ((_root_.map_ne_zero i).mpr (char_ne p hp))
    have hi : Irreducible (f (ZMod p)) := by
      apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
      intro x hx
      exact h (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [f,IsRoot] using hx⟩⟩)
    have he := (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=n)).mp (by rw [deg]; exact h3)
    rw [Nat.card_eq_fintype_card,ZMod.card,← hk] at he
    apply split_count hn
    rw [show f K = (f (ZMod p)).map i by simp [f]]
    have hdiv := Polynomial.map_dvd (algebraMap (ZMod p) K) he
    have hx : (X ^ Fintype.card K - X : (ZMod p)[X]) ≠ 0 :=
      X_pow_sub_X_ne_zero (Fintype.one_lt_card (α:=K))
    exact (FiniteField.splits_X_pow_card_sub_X p (K:=K)).of_dvd
      (Polynomial.map_ne_zero hx) hdiv
  · exact no_root_power p K hk h3 h

theorem power_count {k : ℕ} (hk : Fintype.card K=p^(2*k)) :
    count K = if p=23 then 2 else if 0<count (ZMod p) ∨ 3 ∣ k then 3 else 0 := by
  by_cases hp : p=23
  · rw [ite_eq_left hp]
    exact ramified_power p K hp
  rw [ite_eq_right hp]
  by_cases h : 0<count (ZMod p)
  · rw [ite_eq_left (Or.inl h)]
    let i := algebraMap (ZMod p) K
    have hn : (23:K) ≠ 0 := by
      simpa only [map_ofNat] using ((_root_.map_ne_zero i).mpr (char_ne p hp))
    obtain ⟨x,hx⟩ := Finset.card_pos.mp h
    obtain ⟨g,hd,hg⟩ := factor x (Finset.mem_filter.mp hx).2
    apply split_count hn
    have e : f K = (f (ZMod p)).map i := by simp [f]
    rw [e,hg,Polynomial.map_mul]
    exact (Splits.map (Splits.of_natDegree_le_one (by simp)) i).mul
      (quadratic_split_even p K hk (dvd_mul_right 2 k) g hd)
  · rw [no_base_root_count p K hk hp h]
    have he : 3 ∣ 2*k ↔ 3 ∣ k := by omega
    simp only [he,h,false_or]

theorem defect_iff {k : ℕ} (hk : Fintype.card K=p^(2*k)) :
    (3:ℕ)-count K=1 ↔ p=23 := by
  rw [power_count p K hk]
  by_cases hp : p=23
  · simp [hp]
  · rw [ite_eq_right hp]
    split <;> simp [hp]

omit alg
open scoped Classical in
noncomputable def Npower (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ :=
  letI := Fintype.ofFinite (GaloisField p (2*k))
  count (GaloisField p (2*k))

theorem Npower_eq {k : ℕ} (hk : 0<k) :
    Npower p k = if p=23 then 2 else if 0<count (ZMod p) ∨ 3 ∣ k then 3 else 0 := by
  classical
  letI := Fintype.ofFinite (GaloisField p (2*k))
  exact power_count p (GaloisField p (2*k)) (k:=k)
    (by rw [← Nat.card_eq_fintype_card,GaloisField.card p (2*k) (by omega)])

theorem Npower_defect {k : ℕ} (hk : 0<k) :
    (3:ℕ)-Npower p k=1 ↔ p=23 := by
  rw [Npower_eq p hk]
  by_cases hp : p=23
  · simp [hp]
  · rw [ite_eq_right hp]
    split <;> simp [hp]

#print axioms no_base_root_count
#print axioms ramified_power
#print axioms power_count
#print axioms defect_iff
#print axioms Npower_eq
#print axioms Npower_defect

end PrimeOrb.RootSquare
