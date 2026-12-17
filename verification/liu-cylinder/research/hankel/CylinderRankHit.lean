import CylinderRankEuler

/-! At a rational prime the untruncated Euler series has exactly the
old degree-one multiplicity. This calculation also covers ramification. -/
noncomputable section
namespace FieldTarget.RankPaint
open Newton Finset
open scoped Classical Polynomial

variable (L : Type) [Field L] [NumberField L]

theorem prime_hit (p : Nat.Primes) (v : Sites L) :
    integerAt L v = p.val ↔ v.1.1 = p ∧ degree L v.1 = 1 ∧ v.2 = 0 := by
  rw [integerAt,p.property.pow_eq_iff]
  constructor
  · rintro ⟨h,h₁⟩
    have hk := Nat.eq_one_of_mul_eq_one_right h₁
    have hd := Nat.eq_one_of_mul_eq_one_left h₁
    exact ⟨Subtype.ext h,by omega,by omega⟩
  · rintro ⟨h,h₁,h₂⟩
    exact ⟨congrArg Subtype.val h,by rw [h₁,h₂]⟩

def hit (p : Nat.Primes) (v : Sites L) : ℝ := if integerAt L v = p.val then 1 else 0

theorem hit_sum (p : Nat.Primes) : HasSum (hit L p) (singles L p : ℝ) := by
  let e : RationalPrimeFiber L p ↪ Sites L :=
    ⟨fun x => (⟨p,x⟩,0),by intro x y h; simpa using h⟩
  have hh : HasSum (hit L p) (∑ v ∈ univ.map e, hit L p v) := by
    apply hasSum_sum_of_ne_finset_zero
    rintro ⟨⟨q,x⟩,k⟩ hv
    rw [hit]
    split
    · next h =>
      obtain ⟨he,_,hk⟩ := (prime_hit L p _).mp h
      change q = p at he
      change k = 0 at hk
      subst q k
      exact (hv (mem_map.mpr ⟨x,mem_univ _,rfl⟩)).elim
    · rfl
  rw [sum_map] at hh
  rw [singles,Nat.cast_sum]
  refine (show (∑ i : RationalPrimeFiber L p, hit L p (e i)) =
    ∑ i : RationalPrimeFiber L p, ((if degree L ⟨p,i⟩ = 1 then 1 else 0 : ℕ):ℝ) from ?_) ▸ hh
  refine sum_congr rfl fun i _ => ?_
  change hit L p (⟨p,i⟩,0) = _
  simp [hit,prime_hit]

theorem prime_factor {p : Nat.Primes} {v : Sites L} (h : integerAt L v = p.val)
    (a : ℝ) {t : ℕ} (ht : 0 < t) :
    Newton.mass L a (sitesEquiv L v) * (siteRate L v)^(6*t-1) = (amplitude a t p)^2 := by
  have he : siteRate L v = logp p := by rw [log_integer,h]; rfl
  obtain ⟨hp,hd,hk⟩ := (prime_hit L p v).mp h
  have hm : Newton.mass L a (sitesEquiv L v) = logp p * Real.exp (-a * logp p) := by
    change Real.log (DedekindZetaZeroFree.Odlyzko.primeIdealNorm L
      (rationalPrimeFiberEquiv L v.1)) * Real.exp (-a * siteRate L v) = _
    rw [site_norm,he,hd,hp,Nat.cast_one,one_mul]
  rw [hm,he,amplitude,site,mul_pow,← pow_mul,
    show Real.exp (-a * logp p / 2)^2 = Real.exp (-a * logp p) by
      rw [pow_two,← Real.exp_add]; congr 1; ring]
  have hpow : logp p * logp p ^ (6*t-1) = logp p ^ (3*t*2) := by
    rw [← pow_succ',show 6*t-1+1 = 3*t*2 by omega]
  rw [← hpow]; ring

end FieldTarget.RankPaint
open FieldTarget.RankPaint
#print axioms hit_sum
#print axioms prime_factor
