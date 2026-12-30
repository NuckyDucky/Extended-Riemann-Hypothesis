import TurnCells
import WindingRead
import WindingPrice

/-!
# The second representation number and the signed cylinder

For a prime above 23 the second ellipse has two opposite representations
or none. We prove the count directly from OrbWinding.shells. Compare the
joint count in FieldTarget.CylinderThesis.Ellipse.prime_decomposition.
Combining the count with the cubic test identifies the weight on every
regular core, including its multiplicity.
-/

noncomputable section
namespace PrimeOrb.TurnPaint
open FieldTarget FieldTarget.CylinderThesis.Ellipse
open AggregateReceiver OrbWinding.Price
open SuperZetaResearch.Discriminant23SplitMass
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open Filter Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
local notation "K₀" => Discriminant23GaloisField

theorem opposite_pair {p : ℕ} (hp : p.Prime) (hn : 23 < p) (a b : ℤ)
    (hab : (p : ℤ) = 2*a^2+a*b+3*b^2) :
    shell B p = {(a,b),(-a,-b)} := by
  letI : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  ext ⟨x,y⟩
  simp only [shell, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  change 2*x^2+x*y+3*y^2 = (p:ℤ) ↔ _
  constructor
  · intro he
    have h₂ : OrbWinding.Q (-2*y) (x+y) = 2*(p:ℤ) := by
      unfold OrbWinding.Q
      linear_combination 2*he
    have hd : (p:ℤ) ∣ OrbWinding.Q (-2*y) (x+y) := ⟨2,by rw [h₂,mul_comm]⟩
    have hs := OrbWinding.shells ho a b hab (-2*y) (x+y) hd (by omega) h₂.le
    rcases hs.2.2.2.mp h₂ with h|h
    · left; constructor <;> omega
    · right; constructor <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hab.symm
    · rw [hab]; ring

theorem count_B {p : ℕ} (hp : p.Prime) (hn : 23 < p) :
    reps B p = if Plane23.Patch23.Missing p then 2 else 0 := by
  by_cases h : Plane23.Patch23.Missing p
  · obtain ⟨a,b,he⟩ := (missing_iff_form p hp hn).mp h
    have ne : (a,b) ≠ (-a,-b) := by
      intro eq
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      rw [ha,hb] at he
      norm_num at he
      omega
    rw [if_pos h,reps,opposite_pair hp hn a b he,Set.ncard_pair ne]
    norm_num
  · have hz : shell B p = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨a,b⟩ he
      exact h ((missing_iff_form p hp hn).mpr ⟨a,b,Eq.symm
        (show 2*a^2+a*b+3*b^2 = (p:ℤ) from he)⟩)
    rw [if_neg h,reps,hz]
    simp

def paint (p : Nat.Primes) : ℝ := (3/2 : ℝ) * (reps B p.val : ℝ) * dLog p

theorem paint_shell (p : Nat.Primes) (hp : 23 < p.val) :
    paint p = 6 * shellWeight p := by
  rw [paint,count_B p.property hp,shellWeight]
  by_cases h : Plane23.Patch23.Missing p.val
  · rw [if_pos h,if_pos ((missing_iff_shell p.val p.property hp).mp h)]
    push_cast
    ring
  · rw [if_neg h,if_neg (mt (missing_iff_shell p.val p.property hp).mpr h)]
    simp

theorem paint_average (p : Nat.Primes) (hp : 23 < p.val) :
    paint p = 6 * derivedAverage K₀ p := by
  rw [derived_shell p hp,paint_shell p hp]

theorem volume_paint (p : Nat.Primes) (hp : 23 < p.val) :
    Paper.volumeWeight p.val = paint p := by
  rw [Paper.volumeWeight_eq p hp.ne',paint_average p hp,
      Paper.turn_prime p hp.ne' (Paper.label p) rfl,Paper.defect_eq]
  ring

variable {q : ℕ} {P : ScaleParams}

/-- The lower endpoint of the entire slab already excludes the ramified prime. -/
theorem core_gt {s : Scale q P} {u : ℝ} (hu : u ∈ s.H.carrier) {p : Nat.Primes}
    (hp : p ∈ s.core.primes (u / s.X)) : 23 < p.val := by
  have e : s.m^2 * s.b^98 ≤ p.val := by exact_mod_cast Pullback.lower hu hp
  have lb : 2^5 ≤ s.b^98 :=
    (Nat.pow_le_pow_left s.b_ge 5).trans (Nat.pow_le_pow_right s.b_pos (by decide))
  have h : 2^5 ≤ p.val := lb.trans ((Nat.le_mul_of_pos_left _ (pow_pos s.m_pos 2)).trans e)
  omega

theorem volume_band (s : Scale q P) (u : ℝ) (hu : u ∈ s.H.carrier) :
    Paper.volumeMass s u = s.core.weight (u/s.X) paint :=
  Finset.sum_congr rfl fun p hp => volume_paint p (core_gt hu hp)

theorem turn_band (s : Scale q P) (u : ℝ) (hu : u ∈ s.H.carrier) :
    Paper.turnMass s u = s.core.weight (u/s.X) paint :=
  (Paper.volumeMass_eq s u hu).symm.trans (volume_band s u hu)

/-- One base precedes all fixed regularity parameters. -/
theorem receiver_paint : AggregateNoExcess K₀ ↔
    ∃ q : ℕ, 1 < q ∧ ∀ P : ScaleParams, ∀ᶠ s in Scale.large q P,
      ∃ u ∈ s.H.carrier, s.core.weight (u/s.X) paint <
        Real.log q + 6 * (s.b : ℝ) / s.m := by
  unfold AggregateNoExcess
  rw [discriminant23_galois_field_finrank]
  refine exists_congr fun q => and_congr_right fun _ => forall_congr' fun P => ?_
  apply Filter.eventually_congr
  filter_upwards with s
  rw [BandExcess]
  push Not
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [show Xval s.b s.m = s.X from rfl, ← turn_band s u hu, Paper.turn_band s u hu,
    mul_div_assoc]
  norm_num
  constructor <;> intro hi <;> linarith

end PrimeOrb.TurnPaint
end

#print axioms PrimeOrb.TurnPaint.opposite_pair
#print axioms PrimeOrb.TurnPaint.count_B
#print axioms PrimeOrb.TurnPaint.paint_shell
#print axioms PrimeOrb.TurnPaint.paint_average
#print axioms PrimeOrb.TurnPaint.volume_paint
#print axioms PrimeOrb.TurnPaint.core_gt
#print axioms PrimeOrb.TurnPaint.volume_band
#print axioms PrimeOrb.TurnPaint.turn_band
#print axioms PrimeOrb.TurnPaint.receiver_paint
