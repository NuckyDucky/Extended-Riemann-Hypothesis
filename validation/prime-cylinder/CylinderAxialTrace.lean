import PrimeHornCoordinates
import PrimeHornFlip829

namespace PrimeHorn.AxialTrace
noncomputable section
open scoped Quaternion

/-- The three inputs are axial offsets in triangle radii. The complex value
is the dashed curve before projection by the screen camera. -/
def trace (a b c : ℍ[ℝ]) : ℂ := scalarPhase a.imI b.imI c.imI

theorem recover_offsets (a b c : ℝ) (h : a+b+c=0) :
    let z := scalarPhase a b c
    ((-z.re+Real.sqrt 3*z.im)/2, (-z.re-Real.sqrt 3*z.im)/2, z.re) = (a,b,c) := by
  dsimp [scalarPhase]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  congr 1
  · linear_combination -(1/2)*h + ((a-b)/6)*hs
  · congr 1
    linear_combination -(1/2)*h - ((a-b)/6)*hs

/-- For each ordering of the three labels, a swap runs out and returns along
one fixed direction in the complex plane. -/
theorem swap_trace (a b c : ℍ[ℝ]) (ha : a.imI=0) (hb : b.imI=0) (hc : c.imI=0)
    (θ : ℝ) : trace (paint (swapRotor θ) a) (paint (swapRotor θ) b)
      (paint (swapRotor θ) c) = (Real.sin θ:ℂ) * scalarPhase a.imK b.imK c.imK := by
  rw [trace, swap_axial θ a ha, swap_axial θ b hb, swap_axial θ c hc]
  apply Complex.ext <;>
    simp only [scalarPhase, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring

/-- A turn about the rail keeps every initially transverse corner transverse. -/
theorem rail_turn_zero (w t : ℝ) (a b c : ℍ[ℝ]) (ha : a.re=0 ∧ a.imI=0)
    (hb : b.re=0 ∧ b.imI=0) (hc : c.re=0 ∧ c.imI=0) :
    trace (paint ⟨w,t,0,0⟩ a) (paint ⟨w,t,0,0⟩ b) (paint ⟨w,t,0,0⟩ c) = 0 := by
  apply Complex.ext <;> simp [trace, paint, scalarPhase, ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- B stays on the hinge. A goes forward and C goes backward at 827.
Swapping A and C at the start gives the opposite direction at 839. -/
def direction : ℂ := ⟨-(Real.sqrt 3/2),1/2⟩

theorem opposite_directions (θ : ℝ) :
    trace (paint (swapRotor θ) cornerB) (paint (swapRotor θ) cornerA)
      (paint (swapRotor θ) cornerC) = (Real.sin θ:ℂ)*direction ∧
    trace (paint (swapRotor θ) cornerC) (paint (swapRotor θ) cornerA)
      (paint (swapRotor θ) cornerB) = -(Real.sin θ:ℂ)*direction := by
  rw [swap_trace _ _ _ rfl rfl rfl, swap_trace _ _ _ rfl rfl rfl]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have first : scalarPhase cornerB.imK cornerA.imK cornerC.imK = direction := by
    apply Complex.ext <;> dsimp [cornerA, cornerB, cornerC, scalarPhase, direction]
    nlinarith
  have second : scalarPhase cornerC.imK cornerA.imK cornerB.imK = -direction := by
    apply Complex.ext <;> dsimp [cornerA, cornerB, cornerC, scalarPhase, direction] <;> nlinarith
  rw [first, second, mul_neg, neg_mul]
  exact ⟨rfl,rfl⟩

/-- The two nonconstant pieces of the displayed trace, before the camera.
The sign conventions use the incoming slots certified below. -/
def segment821 (x : ℝ) : ℂ :=
  if 825 < x ∧ x < 828 then (Real.sin (Real.pi*(x-825)/3):ℂ)*direction
  else if 834 < x ∧ x < 846 then -(Real.sin (Real.pi*(x-834)/12):ℂ)*direction
  else 0

theorem crests_and_crossing :
    segment821 (1653/2) = direction ∧ segment821 829 = 0 ∧ segment821 840 = -direction := by
  have h₁ : (825 : ℝ) < 1653/2 ∧ (1653 : ℝ)/2 < 828 := by norm_num
  have h₂ : ¬ ((825 : ℝ) < 829 ∧ (829 : ℝ) < 828) := by norm_num
  have h₃ : ¬ ((834 : ℝ) < 829 ∧ (829 : ℝ) < 846) := by norm_num
  have h₄ : ¬ ((825 : ℝ) < 840 ∧ (840 : ℝ) < 828) := by norm_num
  have h₅ : (834 : ℝ) < 840 ∧ (840 : ℝ) < 846 := by norm_num
  simp only [segment821, ite_eq_left h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, ite_eq_left h₅,
    show Real.pi*(1653/2-825)/3 = Real.pi/2 by ring,
    show Real.pi*(840-834)/12 = Real.pi/2 by ring, Real.sin_pi_div_two,
    Complex.ofReal_one, one_mul, neg_one_mul, and_self]

/-- The normalized rate is constant whenever there is no score event inside
a rotation cell. Its value then cancels out of the normalized angle. -/
theorem angle_on_constant_cell (l r x rate : ℝ) (h : l < r) (hr : 0 < rate) :
    (Real.pi * rate / (rate*(r-l))) * (x-l) = Real.pi*(x-l)/(r-l) := by
  field_simp [hr.ne', (sub_pos.mpr h).ne']

end

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem marked_segment :
    railCells 821 853 = [(821,821,822),(823,822,825),(827,825,828),(829,828,834),
      (839,834,846),(853,846,853)] ∧
    ([821,823,827,829,839,853] : List ℕ).map cubicMove =
      [.fixed, .reverseTurn, .swap, .fixed, .swap, .fixed] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem incoming_slots : slotsBefore 827 = [1,0,2] ∧ slotsBefore 839 = [2,0,1] := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
theorem score_events : events 821 853 = [823,829] := by decide +kernel

open SuperZetaResearch.LiuComparison in
/-- The same axial reading occurs on opposite sides of an actual sign change.
A prime at p enters the half-open box only once the cutoff exceeds p. -/
theorem same_trace_opposite_scores :
    segment821 829 = segment821 830 ∧ 0 < exactTraceReading (Real.log 829) ∧
    exactTraceReading (Real.log 830) < 0 := by
  refine ⟨by norm_num [segment821], Flip829.exact_reading_flips_at_829.1 _ ⟨?_,le_rfl⟩,
    Flip829.exact_reading_flips_at_829.2 _ ⟨?_,?_⟩⟩
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · exact Real.log_lt_log (by norm_num) (by norm_num)
  · exact Real.log_le_log (by norm_num) (by norm_num)

end PrimeHorn.AxialTrace
#print axioms PrimeHorn.AxialTrace.recover_offsets
#print axioms PrimeHorn.AxialTrace.swap_trace
#print axioms PrimeHorn.AxialTrace.rail_turn_zero
#print axioms PrimeHorn.AxialTrace.opposite_directions
#print axioms PrimeHorn.AxialTrace.crests_and_crossing
#print axioms PrimeHorn.AxialTrace.angle_on_constant_cell
#print axioms PrimeHorn.AxialTrace.marked_segment
#print axioms PrimeHorn.AxialTrace.incoming_slots
#print axioms PrimeHorn.AxialTrace.score_events
#print axioms PrimeHorn.AxialTrace.same_trace_opposite_scores
