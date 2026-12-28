import OrbDense
import OrbJoin

/-!
# The integer test against the rational ticket

I use the mask normalization from OpenAI math, Schanuel/TensorPrice,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The count follows RootedPrice.direct. The annihilator goes straight
from a cylinder list to a rational dual vector. The modular approximation
is still used earlier in the construction of the separating widths.
-/
noncomputable section
namespace PrimeOrb.Direct
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice
open WireGeometry Diagonal Crossing Filter FieldTarget FieldTarget.AxisTables
open scoped Classical Pointwise
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {C D w : ℕ}

/-- At this width, the ticket would have to ignore an admissible
integer test. Reindexing is a permutation of the middle two sites. -/
theorem ticket (ok : CylinderTest.Tests C D w) (c b : ℝ)
    (ht : ((C*w:ℕ):ℝ) ≤ c) (hc : b ≤ ((w/D:ℕ):ℝ)) :
    ¬ DualBound (Words alphabet w) c b ((cross 1).obj ^ w) := by
  intro dual
  let I := (cross w).X
  let e : I ≃ CylinderTest.Quad w :=
    Equiv.prodProdProdComm (Label w) (Label w) (Label w) (Label w)
  obtain ⟨W,card,mem,test⟩ := dual I (cross w).lay (cross w).val (pair_pow _ _ _ _ _).symm
  have bound : W.card ≤ 2 ^ (w/D) := by
    have hx := card.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc)
    rw [Real.rpow_natCast] at hx
    exact_mod_cast hx
  choose t bin cols using fun v : W => tables (mem v v.2)
  let σ := (Fintype.equivFin (↥W)).symm
  obtain ⟨f,small,zero,pos⟩ := ok _ (fun j => t (σ j))
    (by rw [Fintype.card_coe]; exact bound) (fun j => bin _)
  have short (x : I) : ShortEntry c (f (e x) : ℚ) := by
    apply ShortEntry.int
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht)
    rw [Real.rpow_natCast]
    exact_mod_cast small (e x)
  have ann (v) (hv : v ∈ W) : ∑ x : I, (f (e x) : ℚ) * v x = 0 := by
    let j : W := ⟨v,hv⟩
    obtain ⟨k,eq⟩ := σ.surjective j
    have z := zero k
    change ∑ x, f x * CylinderTest.read (t (σ k)) x = 0 at z
    rw [eq, ← e.sum_comp (fun x => f x * CylinderTest.read (t j) x)] at z
    have val : v = fun x => (CylinderTest.read (t j) (e x) : ℚ) := funext (cols j)
    rw [val]
    dsimp only
    exact_mod_cast z
  have y : (cross w).val = fun x => (CylinderTest.target (e x) : ℚ) := by
    funext x
    change wire _ ℚ x.1 * wire _ ℚ x.2 = _
    by_cases h : x.1.1 = x.1.2 <;>
      simp [wire, CylinderTest.target, e, Equiv.prodProdProdComm, h]
  have cancel := test _ short ann
  rw [y] at cancel
  dsimp only at cancel
  apply pos
  rw [← e.sum_comp (fun x => f x * CylinderTest.target x)]
  exact_mod_cast cancel

theorem denied (hD : 0 < D) (hw : 2*D ≤ w) (ok : CylinderTest.Tests C D w) :
    ¬ DualBound (Words alphabet w) (((C+1:ℕ):ℝ)*w)
      (((2*D:ℕ):ℝ)⁻¹*w) ((cross 1).obj ^ w) := by
  apply ticket ok
  · rw [Nat.cast_mul]
    gcongr
    exact Nat.le_succ _
  · have bound : w ≤ (w/D) * (2*D) := by
      have h₁ := Nat.mod_lt w hD
      have h₂ := Nat.mod_add_div w D
      rw [mul_left_comm, Nat.mul_comm (w / D)]
      omega
    have d : (0 : ℝ) < ((2*D:ℕ):ℝ) := by positivity
    rw [inv_mul_le_iff₀ d, mul_comm]
    exact_mod_cast bound

theorem cannot_buy (s : CylinderTest.Separation) :
    ¬ AsymptoticSpan (cross 1).obj stock := by
  obtain ⟨C,D,hD,h⟩ := s
  intro buy
  obtain ⟨B,_,hb,late⟩ := buy.mask live receives ((C+1:ℕ):ℝ) (by positivity)
    (((2*D:ℕ):ℝ)⁻¹) (by positivity)
  obtain ⟨w,ok,hw,dual⟩ := (h.and_eventually ((eventually_ge_atTop (2*D)).and late)).exists
  rw [one_mul, zero_add] at dual
  apply denied hD hw ok
  intro X _ L T eq
  obtain ⟨W,card,mem,test⟩ := dual X L T eq
  exact ⟨W,card,fun v h => words_mono hb (mem v h),test⟩

theorem separation : CylinderTest.Separation := by
  obtain ⟨C,D,hD,h⟩ := Dense.intervals 7 (show 100 < 101 by decide)
  refine ⟨C,D,hD,?_⟩
  intro away
  obtain ⟨u,hu⟩ := eventually_atTop.mp away
  unfold Bands.Intervals at h
  obtain ⟨Y,hit,late⟩ := (h.and (eventually_ge_atTop u)).exists
  obtain ⟨q,lo,_,ok⟩ := hit
  exact hu q (late.trans lo) (ok q le_rfl (Nat.le_mul_of_pos_left _ (by decide)))

theorem failure : Four.Failure := fun h => cannot_buy separation (h.buy rfl)

theorem square : Four.Square := Four.failure_iff_square.mp failure

theorem pair : type_of% (@OrbArithmetic.price_pair) := Four.pair (Four.of_failure failure)

theorem statement : _root_.ExtendedRiemannHypothesis.Statement := Four.of_order_failure failure

end PrimeOrb.Direct
end
#print axioms PrimeOrb.Direct.ticket
#print axioms PrimeOrb.Direct.denied
#print axioms PrimeOrb.Direct.cannot_buy
#print axioms PrimeOrb.Direct.separation
#print axioms PrimeOrb.Direct.failure
#print axioms PrimeOrb.Direct.square
#print axioms PrimeOrb.Direct.pair
#print axioms PrimeOrb.Direct.statement
