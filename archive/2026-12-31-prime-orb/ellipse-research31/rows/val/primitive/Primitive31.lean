import Forced31
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace E31.Forced
open Finset E31.Eps

/-- Prime-by-prime parity over the entire divisor lattice. -/
theorem sum_split_prime (q a : ℕ) (hq : q.Prime) (hc : q.Coprime a) (v : ℕ → ℕ) :
    (∑ e ∈ (q*a).divisors, v e) = (∑ e ∈ a.divisors, v e) + (∑ e ∈ a.divisors, v (q*e)) := by
  rw [hc.divisors_mul, sum_map]
  change (∑ e ∈ (q.divisors ×ˢ a.divisors).attach, v (e.val.1*e.val.2)) = _
  rw [sum_attach _ (fun e : ℕ × ℕ => v (e.1*e.2)),sum_product,hq.divisors]
  simp [hq.ne_one.symm]

/-- A squarefree quotient with no prime factor except p is either 1 or p. -/
private theorem quotient_cases {p l : ℕ} (hl : Squarefree l)
    (h : ∀ q : ℕ, q.Prime → q ∣ l → q = p) : l = 1 ∨ l = p := by
  by_cases he : l = 1
  · exact Or.inl he
  obtain ⟨q,hq,hql⟩ := Nat.exists_prime_and_dvd he
  have eq := h q hq hql
  obtain ⟨r,rfl⟩ := hql
  by_cases hr : r = 1
  · exact Or.inr (by rw [hr,mul_one,eq])
  obtain ⟨s,hs,hsr⟩ := Nat.exists_prime_and_dvd hr
  have es := h s hs (dvd_mul_of_dvd_right hsr q)
  have hcop := Nat.coprime_of_squarefree_mul hl
  rw [es.trans eq.symm] at hsr
  exact False.elim ((hq.coprime_iff_not_dvd.mp hcop) hsr)

/-- Abstract primitive-or-exceptional test. The sum is unweighted,
since the Möbius signs on a squarefree divisor lattice coincide modulo two. -/
theorem parity_fork {p d f : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (v : ℕ → ℕ) (hodd : Odd (∑ e ∈ d.divisors, v e))
    (hz : ∀ e : ℕ, 0 < e → ¬f ∣ e → v e = 0)
    (hl : ∀ q e : ℕ, q.Prime → q ≠ p → 0 < e → f ∣ e → v (q*e) = v e) :
    (f = d ∧ Odd (v d)) ∨ d = f*p := by
  have hfd : f ∣ d := by
    by_contra hn
    have h0 : (∑ e ∈ d.divisors, v e) = 0 :=
      sum_eq_zero fun e he => hz e (Nat.pos_of_mem_divisors he)
        (fun h => hn (h.trans (Nat.dvd_of_mem_divisors he)))
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  obtain ⟨l,rfl⟩ := hfd
  have hf : ∀ q : ℕ, q.Prime → q ∣ l → q = p := by
    intro q hq hql
    by_contra hn
    obtain ⟨r,rfl⟩ := hql
    rw [show f*(q*r) = q*(f*r) by ring] at hs hodd
    have hc := Nat.coprime_of_squarefree_mul hs
    have hcf : f.Coprime q := (hc.coprime_dvd_right (dvd_mul_right f r)).symm
    have he : (∑ e ∈ (f*r).divisors, v (q*e)) = ∑ e ∈ (f*r).divisors, v e := by
      refine sum_congr rfl fun e he => ?_
      have he' := Nat.pos_of_mem_divisors he
      by_cases hfe : f ∣ e
      · exact hl q e hq hn he' hfe
      rw [hz e he' hfe, hz (q*e) (Nat.mul_pos hq.pos he')
        (fun hdv => hfe (hcf.dvd_of_dvd_mul_left hdv))]
    rw [sum_split_prime q (f*r) hq hc,he,Nat.odd_iff] at hodd
    omega
  rcases quotient_cases (Nat.squarefree_mul_iff.mp hs).2.2 hf with h|h
  · subst l
    rw [mul_one] at hd hodd ⊢
    left
    refine ⟨rfl,?_⟩
    rw [sum_eq_single_of_mem f (Nat.mem_divisors_self f hd.ne')
      (fun e he hne => hz e (Nat.pos_of_mem_divisors he)
        (fun hfe => hne (Nat.dvd_antisymm (Nat.dvd_of_mem_divisors he) hfe)))] at hodd
    exact hodd
  · exact Or.inr (by rw [h])

def divisorProduct (d : ℕ) := ∏ e ∈ d.divisors, mn e

private theorem divisor_positive (d : ℕ) : 0 < divisorProduct d :=
  prod_pos fun _ he => mn_pos (Nat.pos_of_mem_divisors he)

theorem divisor_value {d p : ℕ} (hp : p.Prime) :
    multiplicity p (divisorProduct d) = ∑ e ∈ d.divisors, multiplicity p (mn e) := by
  have hg : ∀ e ∈ d.divisors, mn e ≠ 0 :=
    fun e he => (mn_pos (Nat.pos_of_mem_divisors he)).ne'
  rw [divisorProduct,← Nat.factorization_def _ hp,Nat.factorization_prod_apply hg]
  exact sum_congr rfl fun e _ => Nat.factorization_def _ hp

private theorem eps_prod (s : Finset ℕ) :
    epsilon (∏ e ∈ s, mn e) = ∏ e ∈ s, epsilon (mn e) := by
  induction s using Finset.induction_on with
  | empty => simp [epsilon_eq]
  | @insert e s he ih => rw [prod_insert he,prod_insert he,epsilon_mul,ih]

theorem product_sign {d : ℕ} (hd : 0 < d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    epsilon (divisorProduct d) = -1 := by
  rw [divisorProduct,eps_prod,prod_eq_single_of_mem d (Nat.mem_divisors_self d hd.ne')
    (fun e he hne => hg e (Nat.dvd_of_mem_divisors he) hne)]
  exact blocked_sign hb

def ordTwo (p : ℕ) := orderOf (2:ZMod p)

theorem order_dvd (p e : ℕ) : ordTwo p ∣ e ↔ p ∣ mn e := by
  rw [ordTwo,orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_zero_iff,mn,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  exact sub_eq_zero.symm

theorem order_size {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) :
    ordTwo p ∣ p-1 ∧ 0 < ordTwo p ∧ ordTwo p < p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have he := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    have ho := inert_odd hp hi
    rw [Nat.odd_iff,he] at ho
    omega
  have hd : ordTwo p ∣ p-1 := ZMod.orderOf_dvd_card_sub_one hn
  have h1 := hp.one_lt
  have h2 := Nat.le_of_dvd (by omega : 0 < p-1) hd
  have h3 := Nat.pos_of_dvd_of_pos hd (by omega : 0 < p-1)
  exact ⟨hd,h3,by omega⟩

theorem primitive_fork {p d : ℕ} (hd : 0 < d) (hs : Squarefree d)
    (hp : p.Prime) (hi : epsilon p = -1) (hv : Odd (multiplicity p (divisorProduct d))) :
    (ordTwo p = d ∧ Odd (multiplicity p (mn d))) ∨ d = ordTwo p * p := by
  rw [divisor_value hp] at hv
  refine parity_fork hd hs (fun e => multiplicity p (mn e)) hv ?_ ?_
  · intro e _ h
    exact multiplicity_eq_zero_of_not_dvd (mt (order_dvd p e).mpr h)
  · intro q e hq hne he hfe
    rw [mul_comm q e, valuation_lift hp (inert_odd hp hi) he hq.pos ((order_dvd p e).mp hfe)]
    have hn : ¬p ∣ q := fun h => hne (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one).symm
    rw [multiplicity_eq_zero_of_not_dvd hn,add_zero]

/-- The witness is chosen before the represented multiple n. -/
theorem minimal_bad {d : ℕ} (hd : 0 < d) (hs : Squarefree d) (hb : Orbit.blocked d)
    (hg : ∀ e : ℕ, e ∣ d → e ≠ d → epsilon (mn e) = 1) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧
      ((d < p ∧ d ∣ p-1 ∧ Odd (multiplicity p (mn d)) ∧
        ∀ n : ℕ, 0 < n → d ∣ n → represented (mn n) → Odd (multiplicity p (n/d)) ∧ p*d ∣ n)
      ∨ (∃ e : ℕ, 0 < e ∧ e < p ∧ d = e*p ∧ e ∣ p-1 ∧ p ∣ mn e)) := by
  obtain ⟨p,hp,hi,hv⟩ := E31.ValWitness.exists_prime (divisor_positive d) (product_sign hd hb hg)
  obtain ⟨hord,ho,hh⟩ := order_size hp hi
  refine ⟨p,hp,hi,?_⟩
  rcases primitive_fork hd hs hp hi hv with ⟨he,hv'⟩|he
  · rw [he] at hord hh
    exact Or.inl ⟨hh,hord,hv',fun _ hn hdn hr => force hp hi hd hv' hn hdn hr⟩
  · exact Or.inr ⟨_,ho,hh,he,hord,(order_dvd _ _).mp (dvd_refl _)⟩

#print axioms parity_fork
#print axioms divisor_value
#print axioms product_sign
#print axioms order_dvd
#print axioms primitive_fork
#print axioms minimal_bad
end E31.Forced

