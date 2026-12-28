import WidthHard
import WidthPNT

/-! ## Prime counting at the two shell endpoints -/
noncomputable section
namespace OrbArithmetic.Peak
open Filter Real Finset NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open OrbArithmetic.Points OrbArithmetic.Sharp OrbArithmetic.Varying
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option linter.concreteInstances false

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {sa : ScaleParams} {s : Scale q sa}

open OrbArithmetic.Sampling

lemma edge (s : Scale q sa) (hq : q.Prime) :
    s.X/s.b ≤ s.b*s.X/q ∧ ∀ p : Nat.Primes, (p.val:ℝ) ≠ s.b*s.X := by
  obtain ⟨F,hf,hb,hz,hd⟩ := parameters s hq
  have q0 := zero_lt_one.trans F.qreal
  have ge : F.Z ≤ F.D := by
    rw [F.tiles]
    exact Nat.le_mul_of_pos_left _ (pow_pos F.qpos _)
  have he : s.b*s.X = (F.q:ℝ)*F.D := by rw [← high_eq];exact_mod_cast hd.symm
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  constructor
  · have ex : s.X/s.b = (F.Z:ℝ) := by rw [hz,← low_eq];field_simp
    rw [ex,he,← hf,mul_div_cancel_left₀ _ q0.ne']
    exact_mod_cast ge
  · intro p e
    rw [he] at e
    have eq : p.val = F.q*F.D := by exact_mod_cast e
    have dvd : F.q ∣ p.val := eq.symm ▸ dvd_mul_right F.q F.D
    rcases (Nat.dvd_prime p.property).mp dvd with a|a
    · exact F.q1.ne' a
    · exact (F.big.trans F.span).ne (a.trans eq)

lemma span_total (s : Scale q sa) : (span s).card ≤ primeTotal (s.b*s.X) := by
  have sub : (span s).image (fun p : Nat.Primes => p.val) ⊆ Nat.primesLE ⌊s.b*s.X⌋₊ := by
    intro p h
    obtain ⟨r,hp,rfl⟩ := mem_image.mp h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((mem_span s).mp hp).2.le,r.property⟩
  have e := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (fun p : Nat.Primes => p.val)
    from Nat.Primes.coe_nat_injective),Nat.primesLE_card_eq_primeCounting] at e
  exact e

lemma shell_total (s : Scale q sa) (hq : q.Prime) :
    primeTotal (s.b*s.X) ≤ primeTotal (s.b*s.X/q) + (shell s).card := by
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have b : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have sub : Nat.primesLE ⌊s.b*s.X⌋₊ ⊆
      Nat.primesLE ⌊s.b*s.X/q⌋₊ ∪ (shell s).image (fun p : Nat.Primes => p.val) := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    apply mem_union.mpr
    rcases le_or_gt (p:ℝ) (s.b*s.X/q) with h|h
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,pr⟩)
    have pp := (Nat.le_floor_iff (mul_pos b s.X_pos).le).mp le
    obtain ⟨lo,ne⟩ := edge s hq
    exact Or.inr (mem_image.mpr ⟨⟨p,pr⟩,mem_filter.mpr
      ⟨(mem_span s).mpr ⟨lo.trans h.le,pp.lt_of_ne (ne ⟨p,pr⟩)⟩,(div_lt_iff₀ q0).mp h⟩,rfl⟩)
  have c := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_image_le (s:=shell s) (f:=(fun p : Nat.Primes => p.val))) _))
  simpa only [primeTotal,Nat.primesLE_card_eq_primeCounting] using c

#print axioms span_total
#print axioms shell_total
end OrbArithmetic.Peak
