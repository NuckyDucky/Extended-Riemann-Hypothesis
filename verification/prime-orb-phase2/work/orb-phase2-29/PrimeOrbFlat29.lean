import PrimeOrbFlow29

/-!
# Approximation by actual polygons at bounded height

The width condition holds on the full web. There is no order restriction
on the terminal alphabet and no demand for a decoding tree. The algebra
of sums and scales adapts OpenAI math, Tensor/Diagonal/PatchStraighten,
Apache-2.0, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace PrimeOrb
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Patch Patch.Polygon Crossing

variable {N w s k C B H n d : ℕ} {P : Polygon N w s}

/-- Every output is still an integer web. One height controls both
states and local weights. Each exponent is also bounded. -/
def Flat (P : Polygon N w s) (k n d H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → Polygon N w s) (e : I → ℤ),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (Q i).Small H ∧ Noncrossing ((Q i).web.Fat k) ∧
      Flow k P.web.cost (Q i).web.cost ∧ |e i| ≤ (↑(H*w) : ℤ)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ))

/-- The softer variant forgets the moves and allows completely arbitrary
real coefficients. Each site must respect the original incidence bound. -/
def Loose (P : Polygon N w s) (k n d H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → Polygon N w s) (a : I → ℝ),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (Q i).Small H ∧ Noncrossing ((Q i).web.Fat k) ∧
      ∀ j, (Q i).web.cost (inc j) ≤ P.web.cost (inc j)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, a i * ((Q i).eval x : ℝ))

namespace Flat

theorem loose (h : Flat P k n d H) : Loose P k n d H := by
  obtain ⟨I,fin,Q,e,hc,ht,ha⟩ := h
  exact ⟨I,fin,Q,fun i => 2^(e i),hc,
    fun i => ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1.load⟩,ha⟩

theorem size (h : P.Small C) (le : C ≤ H) : P.Small H :=
  ⟨h.card.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le)),
    fun z => (h.weight z).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ le)),
    h.load⟩

theorem single (h : P.Small H) (plan : Noncrossing (P.web.Fat k)) : Flat P k n d H := by
  refine ⟨Unit,inferInstance,fun _ => P,fun _ => 0,?_,?_,?_⟩
  · rw [Fintype.card_unit]
    exact Nat.two_pow_pos d
  · exact fun _ => ⟨h,plan,.refl _,by rw [abs_zero]; exact Int.ofNat_nonneg _⟩
  · intro x
    simpa using Almost.refl n (P.eval x)

theorem more {d' : ℕ} (h : Flat P k n d H) (le : d ≤ d') : Flat P k n d' H := by
  obtain ⟨I,fin,Q,e,hc,ht,ha⟩ := h
  exact ⟨I,fin,Q,e,hc.trans (Nat.pow_le_pow_right (by decide) le),ht,ha⟩

theorem combine {m d₁ d₂ r cap H' : ℕ}
    (e : Fin r → ℤ) (he : ∀ i, |e i| ≤ cap)
    (Q : Fin r → Polygon N w s) (hf : ∀ i, Flow k P.web.cost (Q i).web.cost)
    (ha : ∀ i, Flat (Q i) k m d₂ H)
    (hp : ∀ x, Almost (n+1) (P.eval x)
      (∑ i, (2:ℝ)^(e i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d) (hm : cap + (d₁ + (n+1)) ≤ m)
    (hH : H ≤ H') (hcH : cap+H*w ≤ H'*w) :
    Flat P k n d H' := by
  choose I fin R g hc ht a using ha
  let u (p : Sigma I) := R p.1 p.2
  let l (p : Sigma I) := e p.1 + g p.1 p.2
  refine ⟨_,inferInstance,u,l,?_,?_,fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · rintro ⟨i,j⟩
    obtain ⟨small,nc,moves,cost⟩ := ht i j
    refine ⟨size small hH,nc,(hf i).trans moves,?_⟩
    exact (abs_add_le (e i) (g i j)).trans ((add_le_add (he i) cost).trans
      (by exact_mod_cast hcH))
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    refine Almost.sum (fun i => ?_) (k := d₁) (by simpa) le_rfl
    simp only [u,l,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc, ← Finset.mul_sum]
    have hb := abs_le.mp (he i)
    exact (a i x).scale ((Above.pow _).mono hb.1) ((Below.pow _).mono hb.2) hm

theorem replace (spot : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    {r prec n m d d₁ d₂ H' : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+4*B+4) → Q.energy + 2*k ≤ P.energy → Flat Q k m d₂ H)
    (hr : r ≤ 2^d₁) (hd : d₁+d₂ ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ prec)
    (hm : B*k + (d₁ + (n+1)) ≤ m)
    (hH : H ≤ H') (hcH : B*k+H*w ≤ H'*w) :
    Flat P k n d H' := by
  choose Q hQ he moves eq using fun i => spot.child_flow (t i) (FieldTarget.AxisTables.capacity (t i)) hk hP (ht i)
  refine combine (fun i => (t i).e) (fun i => (ht i).1) Q moves
    (fun i => ih _ (hQ i) (he i)) ?_ hr hd hm hH hcH
  intro x
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^(C*w) := by
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int hb) hp

end Flat
end PrimeOrb
end

#print axioms PrimeOrb.Flat.loose
#print axioms PrimeOrb.Flat.single
#print axioms PrimeOrb.Flat.combine
#print axioms PrimeOrb.Flat.replace
