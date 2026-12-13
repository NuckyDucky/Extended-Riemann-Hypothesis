import PacketBridge
import CylinderPrimePowerInversion

namespace CylinderBand.Sieve
open ArithmeticFunction FieldTarget Finset PrimeHorn CylinderWeilTrace

noncomputable section

abbrev G := RootPerm × ZMod 12
def four (f : G → ℝ) (g : G) (k : ℕ) :=
  f (g^k) - (if 2 ∣ k then f ((g^2)^(k/2)) else 0) -
    (if 3 ∣ k then f ((g^3)^(k/3)) else 0) +
    (if 6 ∣ k then f ((g^6)^(k/6)) else 0)

theorem coprime (k : ℕ) : k.Coprime 6 ↔ ¬ 2 ∣ k ∧ ¬ 3 ∣ k := by
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right]
  exact and_congr
    ⟨fun h => h₂.coprime_iff_not_dvd.mp h.symm, fun h => (h₂.coprime_iff_not_dvd.mpr h).symm⟩
    ⟨fun h => h₃.coprime_iff_not_dvd.mp h.symm, fun h => (h₃.coprime_iff_not_dvd.mpr h).symm⟩

theorem four_eq (f : G → ℝ) (g : G) (k : ℕ) :
    four f g k = if k.Coprime 6 then f (g^k) else 0 := by
  have h (d : ℕ) (hd : d ∣ k) : (g^d)^(k/d) = g^k := by
    rw [← pow_mul,Nat.mul_div_cancel' hd]
  have h6 : 6 ∣ k ↔ 2 ∣ k ∧ 3 ∣ k := by omega
  unfold four
  by_cases h2 : 2 ∣ k <;> by_cases h3 : 3 ∣ k <;> simp [h6,coprime,h2,h3]
  · rw [h 2 h2,h 3 h3,h 6 (h6.mpr ⟨h2,h3⟩)]
    ring
  · rw [h 2 h2]
  · rw [h 3 h3]

theorem fifth_or_later (f : G → ℝ) (g : G) {k : ℕ} (hk : k ≠ 1) (h : four f g k ≠ 0) :
    5 ≤ k := by
  rw [four_eq] at h
  have hc : k.Coprime 6 := by by_contra hn; simp [hn] at h
  rw [coprime] at hc
  omega

/-- Orientations need a power action at the divisor. This works for every
real observable, including noncentral ones. -/
theorem oriented_inversion (f : G → ℝ) (g : G) (k : ℕ) :
    (∑ d ∈ k.divisors with d.Coprime 6, (moebius d : ℝ) * four f (g^d) (k/d)) =
      if k = 1 then f g else 0 := by
  by_cases hk : k.Coprime 6
  · have hf : k.divisors.filter (·.Coprime 6) = k.divisors :=
      filter_true_of_mem fun d hd => hk.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [hf]
    have hs : (∑ d ∈ k.divisors, moebius d) = if k = 1 then 1 else 0 := by
      have h := congrArg (fun a : ArithmeticFunction ℤ => a k) moebius_mul_coe_zeta
      simpa only [coe_mul_zeta_apply, one_apply] using h
    calc
      _ = ∑ d ∈ k.divisors, (moebius d : ℝ) * f (g^k) := by
        refine sum_congr rfl fun d hd => ?_
        have hdvd := Nat.dvd_of_mem_divisors hd
        have hq := hk.of_dvd_left (Nat.div_dvd_of_dvd hdvd)
        rw [four_eq,ite_eq_left hq,← pow_mul,Nat.mul_div_cancel' hdvd]
      _ = _ := by
        rw [← sum_mul,← Int.cast_sum,hs]
        by_cases h : k=1 <;> simp [h]
  · have hne : k ≠ 1 := by intro h; subst k; exact hk (by decide)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd,hcop⟩ := mem_filter.mp hd
    have hq : ¬ (k/d).Coprime 6 := fun h => hk (by
      rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      exact Nat.coprime_mul_iff_left.mpr ⟨hcop,h⟩)
    rw [four_eq,ite_eq_right hq,mul_zero]

def paint (g : G) : Label :=
  (g.2.val,if -(s3StandardTrace g.1 : ℝ) = -2 then .identity else
    if -(s3StandardTrace g.1 : ℝ) = 0 then .swap else .turn)

theorem fst_power (g : G) (d : ℕ) : (g^d).1 = g.1^d := rfl
theorem snd_power (g : G) (d : ℕ) : (g^d).2 = g.2^d := rfl

theorem sixth (g : G) (hr : g.2^2=1) : g^6=1 := by
  have h (q : RootPerm) : q^6=1 := by
    have h6 : Nat.card RootPerm = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; rfl
    rw [← h6]; exact pow_card_eq_one'
  exact Prod.ext (h g.1) (show g.2^6=1 by rw [show (6:ℕ)=2*3 by decide,pow_mul,hr,one_pow])

theorem fifth_turn : ∀ q : RootPerm, q^5=q⁻¹ ∧ s3StandardTrace (q^5)=s3StandardTrace q := by
  intro q
  have hs : q^6 = 1 := congrArg Prod.fst (sixth (q,1) (by simp))
  have hi : q^5 = q⁻¹ := by
    apply mul_right_cancel (show q^5 * q = q⁻¹ * q from ?_)
    rw [inv_mul_cancel,← pow_succ]
    exact hs
  refine ⟨hi,?_⟩
  rw [hi]
  have hf (i : Fin 3) : q⁻¹ i = i ↔ q i = i := by
    change q.symm i = i ↔ _
    rw [Equiv.symm_apply_eq,eq_comm]
  unfold s3StandardTrace
  refine congrArg (fun u : Finset (Fin 3) => (u.card : ℤ) - 1) ?_
  ext i
  simp only [mem_filter,hf]

theorem class_stable (g : G) (hr : g.2^2=1) {k : ℕ} (hk : k.Coprime 6) :
    paint (g^k) = paint g := by
  have h := (coprime k).mp hk
  have hm : k%6=1 ∨ k%6=5 := by omega
  rw [pow_eq_pow_mod k (sixth g hr)]
  rcases hm with he|he
  · rw [he,pow_one]
  rw [he]
  have h5 : g.2^5 = g.2 := by
    rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,hr,one_pow,one_mul]
  simp only [paint,fst_power,snd_power,(fifth_turn g.1).2,h5]

theorem four_class (f : Label → ℝ) (g : G) (hr : g.2^2=1) (k : ℕ) :
    four (f ∘ paint) g k = if k.Coprime 6 then f (paint g) else 0 := by
  rw [four_eq]
  split
  · rename_i h; simp only [Function.comp_apply,class_stable g hr h]
  · rfl

theorem class_inversion (f : Label → ℝ) (g : G) (hr : g.2^2=1) (k : ℕ) :
    (∑ d ∈ k.divisors with d.Coprime 6, (moebius d : ℝ) * four (f ∘ paint) g (k/d)) =
      if k=1 then f (paint g) else 0 := by
  refine Eq.trans ?_ (oriented_inversion (f ∘ paint) g k)
  refine sum_congr rfl fun d hd => ?_
  have hc := (mem_filter.mp hd).2
  have hp : (g^d).2^2=1 := by rw [snd_power,← pow_mul,mul_comm,pow_mul,hr,one_pow]
  rw [four_class f g hr,four_class f _ hp,class_stable g hr hc]

def atPrime (P : PlaceChoices) (p : ℕ) : G := (sexticStep P p,p)
theorem prime_paint (P : PlaceChoices) {p : ℕ} (hp : p.Prime) (he : p ≠ 23) :
    paint (atPrime P p) = paintAt P p := by
  simp only [paint,atPrime,paintAt,kindAt,signedPrimeCoefficient,ite_eq_left (And.intro hp he),
    decodedPrimeTrace,readStep_on_path,ZMod.val_natCast]
  rfl

theorem power_agreement (g : G) (hr : g.2^2=1) (k : ℕ) :
    four (fun x => (powerMark x.1 x.2 1 : ℝ)) g k =
      (siftedPowerMark g.1 g.2 k : ℝ) := by
  rw [four_eq,siftedPowerMark_eq g.1 g.2 hr]
  split
  · rename_i hc
    have hm : k%6 = 1 ∨ k%6 = 5 := by have := (coprime k).mp hc; omega
    rw [pow_eq_pow_mod k (sixth g hr)]
    rcases hm with h|h
    · rw [h,pow_one]
    have h5 : g.2^5=g.2 := by
      rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,hr,one_pow,one_mul]
    simp only [h,powerMark,pow_one,fst_power,snd_power,(fifth_turn g.1).2,h5]
  · simp

end
end CylinderBand.Sieve
#print axioms CylinderBand.Sieve.coprime
#print axioms CylinderBand.Sieve.four_eq
#print axioms CylinderBand.Sieve.fifth_or_later
#print axioms CylinderBand.Sieve.oriented_inversion
#print axioms CylinderBand.Sieve.fst_power
#print axioms CylinderBand.Sieve.snd_power
#print axioms CylinderBand.Sieve.sixth
#print axioms CylinderBand.Sieve.fifth_turn
#print axioms CylinderBand.Sieve.class_stable
#print axioms CylinderBand.Sieve.four_class
#print axioms CylinderBand.Sieve.class_inversion
#print axioms CylinderBand.Sieve.prime_paint
#print axioms CylinderBand.Sieve.power_agreement
