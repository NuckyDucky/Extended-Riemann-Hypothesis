import ValWitness31
import Orbit31
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum.Prime

/- Direct geometric variant of Forced31, with the order lemmas of Primitive31.
   The reciprocity and inert_iff proof are adapted from Mass31. -/
noncomputable section
namespace E31.DirectForcing
open Finset FieldTarget.CylinderThesis.Ellipse E31.Eps
local instance factPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
def mn (n : ℕ) : ℕ := 2^n-1
def represented (a : ℕ) : Prop :=
  (∃ x y : ℤ, A (x,y) = a) ∨ (∃ x y : ℤ, B (x,y) = a)

theorem mn_pos {d : ℕ} (hd : 0 < d) : 0 < mn d :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1:ℕ)<2) hd.ne')

theorem mn_cast (d : ℕ) : (mn d : ℤ) = Orbit.M d := by
  unfold mn Orbit.M
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast
  rfl

theorem odd_dvd {p n : ℕ} (ho : Odd (multiplicity p n)) : p ∣ n := by
  by_contra h
  rw [multiplicity_eq_zero_of_not_dvd h] at ho
  exact Nat.not_odd_zero ho

theorem valuation_lift {p d q : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hq : 0 < q) (hv : p ∣ mn d) :
    multiplicity p (mn (d*q)) = multiplicity p (mn d) + multiplicity p q := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have h2 : ¬p ∣ (2:ℕ)^d := by
    intro hh
    have he := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)
    rcases he with ha|ha
    · exact hp.ne_one ha
    · rw [ha] at hp2
      rw [Nat.odd_iff] at hp2; omega
  have h := Nat.multiplicity_pow_sub_pow hp2 h1 hv h2 hq.ne'
  simpa only [mn,pow_mul,one_pow] using h

/-- The missing p must occur in the quotient, including when p already divides d. -/
theorem odd_quotient {p d n : ℕ} (hp : p.Prime) (hp2 : Odd p) (hd : 0 < d)
    (hn : 0 < n) (hdn : d ∣ n) (hv : Odd (multiplicity p (mn d)))
    (he : Even (multiplicity p (mn n))) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n := by
  obtain ⟨q,rfl⟩ := hdn
  have hq : 0 < q := Nat.pos_of_mul_pos_left hn
  rw [valuation_lift hp hp2 hd hq (odd_dvd hv)] at he
  have hodd : Odd (multiplicity p q) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at hv ⊢
    omega
  rw [Nat.mul_div_cancel_left _ hd]
  exact ⟨hodd,by rw [mul_comm p d]; exact Nat.mul_dvd_mul_left d (odd_dvd hodd)⟩

theorem inert_odd {p : ℕ} (hp : p.Prime) (hi : epsilon p = -1) : Odd p := by
  apply hp.odd_of_ne_two
  rintro rfl
  change (E31.Eps.diff 2 : ℝ) = -1 at hi
  norm_num [E31.Eps.diff,pref,table] at hi

theorem reciprocity {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) :
    legendreSym p (-23) = legendreSym 23 p := by
  have hp : p.Prime := Fact.out
  have hRec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) h2
  simp only [Nat.cast_ofNat] at hRec
  rw [legendreSym.at_neg h2, hRec, ZMod.χ₄_eq_neg_one_pow (hp.mod_two_eq_one_iff_ne_two.mpr h2)]
  norm_num only [show 23 / 2 = 11 by decide, pow_mul, show (-1 : ℤ) ^ 11 = -1 by decide]
  rw [← mul_assoc, ← mul_pow]
  simp

theorem inert_iff (p : ℕ) [NeZero p] :
    Inert (p : ℤ) ↔ ¬ IsSquare ((-23 : ℤ) : ZMod p) := by
  constructor
  · rintro hi ⟨x,hx⟩
    apply hi x.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val, pow_two, ← hx]
    simp
  · intro h t ht
    apply h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, pow_two] at ht
    exact ⟨(t : ZMod p), by rw [Int.cast_neg, ← eq_neg_of_add_eq_zero_left ht]⟩

theorem powers_missing {p : ℤ} (hp : Prime p) (h2 : ¬p ∣ 2) (hi : Inert p)
    (a : ℤ) (ha : ¬p ∣ a) (j : ℕ) : Orbit.missing (p^(2*j+1)*a) := by
  induction j with
  | zero =>
    rw [show 2*0+1 = 1 by decide,pow_one,Orbit.missing,(inert_counts hp h2 hi a).1,
      (inert_counts hp h2 hi a).2,(overlap_count p hp.ne_zero A (A_scale p) a).2 ha,
      (overlap_count p hp.ne_zero B (B_scale p) a).2 ha]
    simp
  | succ j ih =>
    rw [show p^(2*(j+1)+1)*a = p*(p*(p^(2*j+1)*a)) by ring,Orbit.missing,
      (inert_counts hp h2 hi _).1,(inert_counts hp h2 hi _).2,
      (overlap_count p hp.ne_zero A (A_scale p) _).1,
      (overlap_count p hp.ne_zero B (B_scale p) _).1]
    exact ih

theorem missing_of_odd {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (ho : Odd (multiplicity p a)) : reps A a = 0 ∧ reps B a = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : p ≠ 2 := fun he => by
    have h := inert_odd hp hi
    rw [Nat.odd_iff,he] at h
    omega
  have h2 : ¬(p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact hn (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  have hit : Inert (p:ℤ) := by
    rw [epsilon_eq,← reciprocity hn] at hi
    apply (inert_iff p).mpr
    apply (legendreSym.eq_neg_one_iff p).mp
    exact_mod_cast hi
  have hnd : ¬(p:ℤ) ∣ ((ordCompl[p] a : ℕ):ℤ) := by
    exact_mod_cast Nat.not_dvd_ordCompl hp ha.ne'
  obtain ⟨j,hj⟩ := ho
  have he := Nat.ordProj_mul_ordCompl_eq_self a p
  change p^(a.factorization p) * (ordCompl[p] a) = a at he
  conv_lhs at he => lhs; rhs; rw [Nat.factorization_def _ hp,hj]
  have he' : (p:ℤ)^(2*j+1)*((ordCompl[p] a : ℕ):ℤ) = (a:ℤ) := by exact_mod_cast he
  have h := powers_missing (Nat.prime_iff_prime_int.mp hp) h2 hit _ hnd j
  rw [he'] at h
  exact h

theorem inert_even {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hi : epsilon p = -1)
    (hr : represented a) : Even (multiplicity p a) := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨hA,hB⟩ := missing_of_odd ha hp hi ho
  rcases hr with ⟨x,y,h⟩ | ⟨x,y,h⟩
  · have hc : 0 < (shell A a).ncard := (Set.ncard_pos (finA a)).mpr ⟨(x,y),h⟩
    unfold reps at hA
    omega
  · have hc : 0 < (shell B a).ncard := (Set.ncard_pos (finB a)).mpr ⟨(x,y),h⟩
    unfold reps at hB
    omega

theorem force {p d n : ℕ} (hp : p.Prime) (hi : epsilon p = -1)
    (hd : 0 < d) (hv : Odd (multiplicity p (mn d)))
    (hn : 0 < n) (hdn : d ∣ n) (hr : represented (mn n)) :
    Odd (multiplicity p (n/d)) ∧ p*d ∣ n :=
  odd_quotient hp (inert_odd hp hi) hd hn hdn hv (inert_even (mn_pos hn) hp hi hr)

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

private theorem geometric11 (l : ℕ) :
    ∃ s : ℕ, mn (11*l) = mn 11*s ∧ s%23 = l%23 := by
  induction l with
  | zero => exact ⟨0,by norm_num [mn],by decide⟩
  | succ l ih =>
    obtain ⟨s,hs,he⟩ := ih
    refine ⟨2048*s+1,?_,by omega⟩
    unfold mn at hs ⊢
    rw [Nat.mul_succ,pow_add]
    have h1 : 0 < (2:ℕ)^(11*l) := by positivity
    norm_num at hs ⊢
    omega

private theorem eps_congr {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : m%23 = n%23) : epsilon m = epsilon n := by
  change (E31.Eps.diff m:ℝ) = (E31.Eps.diff n:ℝ)
  have he' : (m-1)%23 = (n-1)%23 := by omega
  simp only [E31.Eps.diff,pref,he,he']

private theorem valuation_mul {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (a*b) = multiplicity p a + multiplicity p b := by
  rw [← Nat.factorization_def _ hp, Nat.factorization_mul ha.ne' hb.ne',
    ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp]
  rfl

/-- An inert divisor l other than 89 of n/11 forces a strictly larger one. -/
theorem next_inert {l q : ℕ} (hl : l.Prime) (hi : epsilon l = -1)
    (hne : l ≠ 89) (hq : 0 < q) (hlq : l ∣ q) (hr : represented (mn (11*q))) :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ p ≠ 89 ∧ p ∣ q ∧ l < p := by
  obtain ⟨s,hs,he⟩ := geometric11 l
  have hd : 0 < 11*l := Nat.mul_pos (by decide) hl.pos
  have hs0 : 0 < s := Nat.pos_of_mul_pos_left (by rw [← hs]; exact mn_pos hd)
  obtain ⟨p,hp,hpi,hv⟩ := E31.ValWitness.exists_prime hs0 ((eps_congr hs0 hl.pos he).trans hi)
  have hval : multiplicity p (mn (11*l)) = multiplicity p (mn 11) + multiplicity p s := by
    rw [hs,valuation_mul hp (mn_pos (by decide)) hs0]
  have hnd : ¬ p ∣ mn 11 := by
    intro hpd
    rw [valuation_lift hp (inert_odd hp hpi) (by decide) hl.pos hpd] at hval
    have hpl : p ∣ l := odd_dvd (by rwa [Nat.add_left_cancel hval])
    have hpeq := ((Nat.dvd_prime hl).mp hpl).resolve_left hp.ne_one
    subst p
    rw [show mn 11 = 23*89 by decide] at hpd
    rcases hl.dvd_mul.mp hpd with h|h
    · have h23 := ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp h).resolve_left hl.ne_one
      rw [h23] at hi
      change (E31.Eps.diff 23:ℝ) = -1 at hi
      norm_num [E31.Eps.diff,pref,table] at hi
    · exact hne (((Nat.dvd_prime (by decide : Nat.Prime 89)).mp h).resolve_left hl.ne_one)
  have hval' : Odd (multiplicity p (mn (11*l))) := by
    rwa [hval,multiplicity_eq_zero_of_not_dvd hnd,zero_add]
  have hpq : p ∣ q := by
    have hpn := (force hp hpi hd hval' (Nat.mul_pos (by decide) hq)
      (Nat.mul_dvd_mul_left 11 hlq) hr).2
    rw [show p*(11*l) = 11*(p*l) by ring,Nat.mul_dvd_mul_iff_left (by decide)] at hpn
    exact dvd_trans (dvd_mul_right p l) hpn
  have horder := (order_dvd p (11*l)).mpr (odd_dvd hval')
  have hlord : l ∣ ordTwo p := by
    by_contra hn
    have hcop := (hl.coprime_iff_not_dvd.mpr hn).symm
    exact hnd ((order_dvd p 11).mp (hcop.dvd_of_dvd_mul_right horder))
  obtain ⟨_,hf,hlt⟩ := order_size hp hpi
  refine ⟨p,hp,hpi,?_,hpq,(Nat.le_of_dvd hf hlord).trans_lt hlt⟩
  rintro rfl
  exact hnd (by decide)

theorem only89 {l q : ℕ} (hl : l.Prime) (hi : epsilon l = -1)
    (hq : 0 < q) (hlq : l ∣ q) (hr : represented (mn (11*q))) : l = 89 := by
  classical
  by_contra hn
  let T := q.primeFactors.filter fun p => epsilon p = -1 ∧ p ≠ 89
  have ht : l ∈ T := mem_filter.mpr ⟨hl.mem_primeFactors hlq hq.ne', hi,hn⟩
  obtain ⟨r,hrt,hmax⟩ := T.exists_max_image id ⟨_,ht⟩
  obtain ⟨hrq,hri,hrn⟩ := mem_filter.mp hrt
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hrq
  obtain ⟨p,hp,hpi,hne,hpd,hlt⟩ := next_inert hrp hri hrn hq hrd hr
  exact (not_lt_of_ge (hmax p (mem_filter.mpr ⟨hp.mem_primeFactors hpd hq.ne',hpi,hne⟩))) hlt

/-- A factor suggested by the Cunningham table, checked here without primality. -/
def factor979 : ℕ := 7883576248112389199

set_option maxRecDepth 5000 in
theorem factor_check :
    factor979 ∣ mn 979 ∧ Nat.Coprime factor979 (mn 979/factor979) ∧
    ¬89 ∣ factor979 ∧ factor979%23 = 19 := by
  decide +kernel

theorem witness979 :
    ∃ p : ℕ, p.Prime ∧ epsilon p = -1 ∧ p ≠ 89 ∧ Odd (multiplicity p (mn 979)) := by
  obtain ⟨hd,hc,hn,hm⟩ := factor_check
  have hpos : 0 < factor979 := by decide
  have hsign : epsilon factor979 = -1 := by
    rw [eps_congr hpos (by decide : 0 < 19) (by simpa using hm)]
    change (E31.Eps.diff 19:ℝ) = -1
    norm_num [E31.Eps.diff,pref,table]
  obtain ⟨p,hp,hi,hv⟩ := E31.ValWitness.exists_prime hpos hsign
  have hpd := odd_dvd hv
  have hn' : ¬p ∣ mn 979/factor979 := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hpd)
  have he := Nat.mul_div_cancel' hd
  have hq : 0 < mn 979/factor979 := Nat.pos_of_mul_pos_left (by rw [he]; exact mn_pos (by decide))
  refine ⟨p,hp,hi,fun hh => hn (hh ▸ hpd),?_⟩
  have h := valuation_mul hp hpos hq
  rw [he,multiplicity_eq_zero_of_not_dvd hn',add_zero] at h
  rwa [h]

private theorem one_val (p d : ℕ) (h : p ∣ mn d) (h2 : ¬p^2 ∣ mn d) :
    Odd (multiplicity p (mn d)) := by
  have hv : multiplicity p (mn d) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using h) h2
  rw [hv]
  exact odd_one

theorem no_eleven {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬ 11 ∣ n := by
  rintro ⟨q,rfl⟩
  have hq := Nat.pos_of_mul_pos_left hn
  have h89 : epsilon 89 = -1 := by
    change (E31.Eps.diff 89:ℝ) = -1
    norm_num [E31.Eps.diff,pref,table]
  have hdiv := (force (by decide : Nat.Prime 89) h89 (by decide : 0 < 11)
    (one_val _ _ (by decide) (by decide)) hn (dvd_mul_right _ _) hr).2
  rw [show 89*11 = 979 by decide] at hdiv
  obtain ⟨p,hp,hi,hne,hv⟩ := witness979
  have he := (force hp hi (by decide : 0 < 979) hv hn hdiv hr).2
  rw [show p*979 = 11*(p*89) by ring,Nat.mul_dvd_mul_iff_left (by decide)] at he
  exact hne (only89 hp hi hq (dvd_trans (dvd_mul_right p 89) he) hr)

theorem no_four {n : ℕ} (hn : 0 < n) (hr : represented (mn n)) : ¬ 4 ∣ n := by
  intro hd
  have h5 : epsilon 5 = -1 := by
    change (E31.Eps.diff 5:ℝ) = -1
    norm_num [E31.Eps.diff,pref,table]
  have h11 : epsilon 11 = -1 := by
    change (E31.Eps.diff 11:ℝ) = -1
    norm_num [E31.Eps.diff,pref,table]
  have h20 := (force (by decide : Nat.Prime 5) h5 (by decide : 0 < 4)
    (one_val _ _ (by decide) (by decide)) hn hd hr).2
  have h10 : 10 ∣ n := dvd_trans (by decide : 10 ∣ 5*4) h20
  have h110 := (force (by decide : Nat.Prime 11) h11 (by decide : 0 < 10)
    (one_val _ _ (by decide) (by decide)) hn h10 hr).2
  exact no_eleven hn hr (dvd_trans (dvd_mul_right _ _) h110)

theorem exclusions {n : ℕ} (hn : 0 < n)
    (h : ∃ x y : ℤ, x^2+x*y+6*y^2 = (2:ℤ)^n-1 ∨ 2*x^2+x*y+3*y^2 = (2:ℤ)^n-1) :
    ¬11 ∣ n ∧ ¬4 ∣ n ∧ ¬22 ∣ n := by
  have hr : represented (mn n) := by
    obtain ⟨x,y,hx|hy⟩ := h
    · exact Or.inl ⟨x,y,by rw [mn_cast]; exact hx⟩
    · exact Or.inr ⟨x,y,by rw [mn_cast]; exact hy⟩
  exact ⟨no_eleven hn hr,no_four hn hr,fun h22 => no_eleven hn hr (dvd_trans (by decide : 11 ∣ 22) h22)⟩

#print axioms exclusions
#print axioms next_inert
#print axioms only89
#print axioms factor_check
#print axioms witness979
#print axioms no_eleven
#print axioms no_four
#print axioms powers_missing
#print axioms inert_even
#print axioms force
end E31.DirectForcing


