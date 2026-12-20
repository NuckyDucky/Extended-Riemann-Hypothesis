import PaintCubic

/-!
Two visits to the line e + 2c = 0. For d = 0 the j,k coordinates
are the chord errors from the paper. At d = 1 the i coordinate is a
second copy of c, representing the inverse three-cycle.
-/
noncomputable section
namespace FieldTarget.Spire.Orders.Crossings

def point (d t : ℝ) : Quaternion ℝ := ⟨0,d*t,-2*t,t⟩
def quad (d t u : ℝ) : Quaternion ℝ :=
  ⟨(5+d^2)*(t^2+u^2-t*u),0,0,0⟩
def turn (d t u : ℝ) := (5+d^2)*t*u*(u-t)

/-- The vertices are 0, point d t, point d u, 0. Swapping t,u
reverses the traversal, including the signs of the edge increments. -/
def tour (N : ℕ) (d t u : ℝ) :=
  three N (point d t) (point d (u-t)) (point d (-u))

theorem no_area (t u : ℝ) : (-2*t)*u-t*(-2*u) = 0 := by ring

theorem sum_zero (d t u : ℝ) :
    point d t + point d (u-t) + point d (-u) = 0 := by
  apply Quaternion.ext <;> simp [point] <;> ring

theorem second (d t u : ℝ) :
    point d t * point d (u-t) + (point d t + point d (u-t)) * point d (-u) =
      quad d t u := by
  apply Quaternion.ext <;> simp [point,quad] <;> ring

theorem third (d t u : ℝ) :
    point d t * point d (u-t) * point d (-u) = point d (turn d t u) := by
  apply Quaternion.ext <;> simp [point,turn] <;> ring

theorem formula (N : ℕ) (d t u : ℝ) :
    tour N d t u = 1 + term N 2 (quad d t u) + term N 3 (point d (turn d t u)) := by
  rw [tour, three_formula, sum_zero, (term_zero_iff N 1 0).mpr (Or.inr rfl),
    add_zero, second, third]

theorem first_two (N : ℕ) (h : N ≤ 3) (d t u : ℝ) :
    tour N d t u = 1 + term N 2 (quad d t u) := by
  rw [formula, (term_zero_iff N 3 _).mpr (Or.inl h), add_zero]

theorem third_sign (d t u : ℝ) :
    (tour 4 d t u 0 3).imK = turn d t u ∧
    (tour 4 d u t 0 3).imK = -turn d t u := by
  rw [tour,tour,third_entry,third_entry,third,third]
  constructor
  · rfl
  · change turn d u t = -turn d t u
    unfold turn
    ring

theorem turn_pos (d : ℝ) {t u : ℝ} (h : 0 < t) (hu : t < u) : 0 < turn d t u := by
  have h₁ : 0 < u := h.trans hu
  have h₂ : 0 < u-t := sub_pos.mpr hu
  unfold turn
  positivity

theorem first_difference (N : ℕ) (d : ℝ) {t u : ℝ} (h : 0 < t) (hu : t < u) :
    tour N d t u = tour N d u t ↔ N ≤ 3 := by
  have eq : quad d t u = quad d u t := by
    have hr : t^2+u^2-t*u = u^2+t^2-u*t := by ring
    unfold quad
    rw [hr]
  rw [formula, formula, eq, add_right_inj]
  constructor
  · intro hc
    have hz : term N 3 (point d (turn d t u) + point d (turn d t u)) = 0 := by
      have hr : point d (turn d u t) = -point d (turn d t u) := by
        apply Quaternion.ext <;> simp [point, turn] <;> ring
      rw [term_add]
      calc
        _ = term N 3 (point d (turn d t u)) + term N 3 (point d (turn d u t)) :=
          congrArg (fun a => term N 3 (point d (turn d t u)) + a) hc
        _ = 0 := by rw [← term_add,hr,add_neg_cancel,(term_zero_iff N 3 0).mpr (Or.inr rfl)]
    exact ((term_zero_iff ..).mp hz).resolve_right (by
      intro he
      have hh := congrArg QuaternionAlgebra.imK he
      change turn d t u + turn d t u = (0:ℝ) at hh
      linarith [turn_pos d h hu])
  · intro hn
    rw [(term_zero_iff N 3 _).mpr (Or.inl hn), (term_zero_iff N 3 _).mpr (Or.inl hn)]

theorem from_marks (d x y : ℝ) :
    (tour 4 d (x/6) (y/6) 0 3).imK = (5+d^2)*x*y*(y-x)/216 := by
  rw [(third_sign ..).1, turn]
  ring


/-- Even keeping all orders, the two outward increments can trade
places on this line. This preserves the orientation of the tour. -/
theorem exchange (N : ℕ) (d t u : ℝ) :
    tour N d t u = tour N d (u-t) u := by
  have h : t^2+u^2-t*u = (u-t)^2+u^2-(u-t)*u := by ring
  have h' : turn d t u = turn d (u-t) u := by unfold turn; ring
  rw [formula,formula,h']
  unfold quad
  rw [h]

/-- The tour through order three has exactly this ambiguity. -/
theorem recover {t u v z : ℝ} (d : ℝ) (ht : 0 < t) (hu : t < u)
    (hv : 0 < v) (hz : v < z) :
    tour 4 d t u = tour 4 d v z ↔ u = z ∧ (t = v ∨ t + v = u) := by
  constructor
  · intro he
    have hc := congrArg (fun f : RingN 4 => (f 0 3).imK) he
    change (tour 4 d t u 0 3).imK = (tour 4 d v z 0 3).imK at hc
    rw [(third_sign ..).1, (third_sign ..).1] at hc
    have hq := congrArg (fun f : RingN 4 => (f 0 2).re) he
    change (tour 4 d t u 0 2).re = (tour 4 d v z 0 2).re at hq
    rw [formula,formula] at hq
    simp only [term, Matrix.add_apply, Matrix.of_apply] at hq
    have pq : (5+d^2)*(t^2+u^2-t*u) = (5+d^2)*(v^2+z^2-v*z) := by
      simpa [quad] using hq
    have hne : 5+d^2 ≠ 0 := by positivity
    have eq := mul_left_cancel₀ hne pq
    have cu : t*u*(u-t) = v*z*(z-v) := by
      apply mul_left_cancel₀ hne
      unfold turn at hc
      linear_combination hc
    have fac : (u-z)*(t*(u-t)+u*z+z^2) = 0 := by
      linear_combination cu + z * eq
    have hp : 0 < u := ht.trans hu
    have hp' : 0 < z := hv.trans hz
    have hgap : 0 < u-t := sub_pos.mpr hu
    have positive : 0 < t*(u-t)+u*z+z^2 := by positivity
    have same : u = z := sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right positive.ne')
    subst z
    have q : (t-v)*(t+v-u) = 0 := by linear_combination eq
    exact ⟨rfl, (mul_eq_zero.mp q).imp sub_eq_zero.mp sub_eq_zero.mp⟩
  · rintro ⟨rfl,h|h⟩
    · rw [h]
    · have : v = u-t := by linarith
      rw [this, ← exchange]

/-- Keeping one comparison of the outward steps removes the ambiguity.
The tie uses the same convention on both sides. -/
theorem one_bit {t u v z : ℝ} (d : ℝ) (ht : 0 < t) (hu : t < u)
    (hv : 0 < v) (hz : v < z)
    (he : tour 4 d t u = tour 4 d v z)
    (bit : t ≤ u-t ↔ v ≤ z-v) : t = v ∧ u = z := by
  obtain ⟨rfl, h⟩ := (recover d ht hu hv hz).mp he
  refine ⟨?_, rfl⟩
  rcases h with h|h
  · exact h
  · by_cases ha : t ≤ u-t
    · have hb := bit.mp ha
      linarith
    · have hb := mt bit.mpr ha
      linarith

/-- Two distinct walks that agree for every nilpotence order. -/
theorem example_pair (N : ℕ) (d : ℝ) : tour N d 1 3 = tour N d 2 3 := by
  have h := exchange N d 1 3
  norm_num at h
  exact h

#print axioms one_bit
#print axioms example_pair
#print axioms exchange
#print axioms recover
#print axioms no_area
#print axioms formula
#print axioms first_two
#print axioms third_sign
#print axioms turn_pos
#print axioms first_difference
#print axioms from_marks
end FieldTarget.Spire.Orders.Crossings
