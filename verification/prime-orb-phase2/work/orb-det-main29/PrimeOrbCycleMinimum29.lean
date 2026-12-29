import PrimeOrbCycleArea29

/-!
# Exact minimum of the positive oriented response on the cycle

The two marks need only kill the other columns. In particular we do not
suppose either is a full separator in the lower bound. For attainment we
take one diagonal unit mark and the solution with initial value one.
-/
noncomputable section
namespace PrimeOrb.Cycle
open Finset FieldTarget FieldTarget.CylinderTest FieldTarget.AxisTables
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing
open PrimeOrb.Triangle PrimeOrb.ResponseArea
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
variable {w C : ℕ}

def stepSize (w : ℕ) : ℤ := A w ^ (w+2) - 1

theorem step_value (w : ℕ) : stepSize w = 2^(2*(w-1)*(w+2)) - (1:ℤ) := by
  rw [stepSize,A,Chain.A,← pow_mul]

theorem step_pos (hw : 3 ≤ w) : 0 < stepSize w := by
  have h : 1 < A w := one_lt_pow₀ (by decide : (1:ℤ)<2) (by omega : 2*(w-1) ≠ 0)
  exact sub_pos.mpr (one_lt_pow₀ h (by omega : w+2 ≠ 0))

theorem divides (hw : 3 ≤ w) {p : Fin (w+2)} {f g : Quad w → ℤ}
    (hf : masks C (family w) p f) (hg : masks C (family w) p g) :
    stepSize w ∣ det (family w p) f g := by
  refine ⟨g (P hw p) * pairing f target - f (P hw p) * pairing g target, ?_⟩
  rw [det, response hw hf, response hw hg, stepSize]
  ring

theorem anchor (hw : 3 ≤ w) (p : Fin (w+2)) (C : ℕ) {j : ℤ}
    (hj : |j| ≤ 2^(C*w)) :
    ∃ g, masks C (family w) p g ∧ pairing g (read (family w p)) = 0 ∧ pairing g target = j := by
  let u : Label w := ⟨1, by have := Minor.card_le hw; omega⟩
  let q : Quad w := ((u,0),(u,0))
  let g : Quad w → ℤ := fun x => if x = q then j else 0
  have away (i : Fin (w+2)) : g (P hw i) = 0 := by
    have ne : P hw i ≠ q := fun h => (by decide : (0:ℕ) ≠ 1)
      (congrArg (fun x : Quad w => x.2.1.val) h)
    exact ite_eq_right ne
  have kill (i : Fin (w+2)) : pairing g (read (family w i)) = 0 := by
    rw [paired hw, away, away, mul_zero, sub_zero]
  refine ⟨g,⟨fun x => ?_,fun i _ => kill i⟩, kill p, ?_⟩
  · unfold g
    split
    · exact hj
    · rw [abs_zero]; positivity
  · simp only [pairing,g,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp [target,q]

theorem normalized (hw : 3 ≤ w) (p : Fin (w+2)) (hc : 2*w ≤ C) :
    ∃ f, masks C (family w) p f ∧ pairing f (read (family w p)) = -stepSize w := by
  have size : 2*(w-1)*(w+1) ≤ C*w := by
    have h := Nat.mul_le_mul_right w hc
    have e : w-1+1 = w := by omega
    generalize w-1 = j at e ⊢
    rw [← e] at h ⊢
    nlinarith
  let f : Quad w → ℤ := fun x =>
    if h : x.1.1.val < w+2 ∧ x.1.2=0 ∧ x.2.1=0 ∧ x.2.2=0
    then A w ^ ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val else 0
  have eval (n : Fin (w+2)) : f (P hw (p+n)) = A w ^ n.val := by
    simp [f,P,Chain.P]
  have hf : masks C (family w) p f := by
    constructor
    · intro x
      unfold f
      split
      · next h =>
          rw [A,Chain.A,← pow_mul,abs_of_nonneg (by positivity)]
          apply pow_le_pow_right₀ (by decide)
          exact (Nat.mul_le_mul_left _ (show ((⟨x.1.1.val,h.1⟩ : Fin (w+2)) - p).val ≤ w+1
            by omega)).trans size
      · rw [abs_zero]; positivity
    · intro j ne
      obtain ⟨i,hi⟩ := Fin.exists_succ_eq_of_ne_zero (sub_ne_zero.mpr ne)
      have he : j = p + i.succ := by rw [hi, add_sub_cancel]
      have back : p + i.succ - 1 = p + i.castSucc := by
        rw [← Fin.coeSucc_eq_succ, ← add_assoc, add_sub_cancel_right]
      rw [he,paired hw,back,eval,eval,Fin.val_succ,Fin.val_castSucc,pow_succ',sub_self]
  have base : f (P hw p) = 1 := by simpa using eval 0
  refine ⟨f,hf,?_⟩
  rw [response hw hf,base,mul_one,stepSize,neg_sub]

theorem multiples (hw : 3 ≤ w) (p : Fin (w+2)) (hc : 2*w ≤ C) {j : ℤ}
    (hj : |j| ≤ 2^(C*w)) :
    ∃ g f, masks C (family w) p g ∧ masks C (family w) p f ∧
      det (family w p) g f = stepSize w * j ∧
      ∀ σ τ, exchange (scan (family w p) g σ) (scan (family w p) f τ) =
        2 * ((stepSize w * j : ℤ) : ℝ) := by
  obtain ⟨g,hg,kill,hit⟩ := anchor hw p C hj
  obtain ⟨f,hf,see⟩ := normalized hw p hc
  have eq : det (family w p) g f = stepSize w * j := by
    rw [det,kill,hit,see]
    ring
  exact ⟨g,f,hg,hf,eq,fun σ τ => by rw [exchange_det,eq]⟩

theorem least (hw : 3 ≤ w) (p : Fin (w+2)) (hc : 2*w ≤ C) :
    IsLeast {d : ℤ | 0 < d ∧ ∃ f g, masks C (family w) p f ∧ masks C (family w) p g ∧
      det (family w p) f g = d} (stepSize w) := by
  constructor
  · have hj : |(1:ℤ)| ≤ 2^(C*w) := by rw [abs_one]; exact one_le_pow₀ (by decide)
    obtain ⟨g,f,hg,hf,eq,_⟩ := multiples hw p hc hj
    exact ⟨step_pos hw,g,f,hg,hf,eq.trans (mul_one _)⟩
  · rintro d ⟨hd,f,g,hf,hg,rfl⟩
    exact Int.le_of_dvd hd (divides hw hf hg)

end PrimeOrb.Cycle
end

#print axioms PrimeOrb.Cycle.step_value
#print axioms PrimeOrb.Cycle.divides
#print axioms PrimeOrb.Cycle.multiples
#print axioms PrimeOrb.Cycle.least

