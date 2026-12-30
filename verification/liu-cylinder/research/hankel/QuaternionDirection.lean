import Mathlib

/-! Window positions and directions may both vary. Keep the sign and the
frame at the position where the measurement was taken. -/
noncomputable section
namespace QuaternionDirection

abbrev H := Quaternion ℝ

/-- Any Hamilton reading has a large component, with its sign recorded. -/
theorem large_component (z : H) :
    Quaternion.normSq z ≤ 4 * z.re^2 ∨
    Quaternion.normSq z ≤ 4 * z.imI^2 ∨
    Quaternion.normSq z ≤ 4 * z.imJ^2 ∨
    Quaternion.normSq z ≤ 4 * z.imK^2 := by
  rw [Quaternion.normSq_def']
  by_contra! h
  linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- A registered right multiplier can be chosen anew at each position. -/
def unmark (z f : H) := z * f⁻¹

theorem restore (z : H) {f : H} (hf : f ≠ 0) : unmark (z*f) f = z := by
  rw [unmark, mul_assoc, mul_inv_cancel₀ hf, mul_one]

/-- Identity, turn, inverse turn. The coordinates are centered. -/
def traceQ (x y : ℝ) : H := ⟨0,x,y,y⟩
def ray (a b c : ℝ) : H := ⟨0,a,b,c⟩
def read (z f : H) (a b c : ℝ) := -((unmark z f) * ray a b c).re

/-- Positive directions have total weight one. They include the three axes. -/
def Large (z f : H) (δ : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ δ ≤ read z f a b c

theorem project (x y : ℝ) {f : H} (hf : f ≠ 0) (a b c : ℝ) :
    read (traceQ x y * f) f a b c = a*x + (b+c)*y := by
  rw [read,restore _ hf]
  simp [traceQ,ray]
  ring

theorem directions (x y δ : ℝ) {f : H} (hf : f ≠ 0) :
    Large (traceQ x y * f) f δ ↔ δ ≤ x ∨ δ ≤ y := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h,high⟩
    rw [project x y hf] at high
    have bound : a*x + (b+c)*y ≤ max x y := calc
      _ ≤ a * max x y + (b+c) * max x y := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (add_nonneg hb hc))
      _ = _ := by rw [← add_mul,← add_assoc,h,one_mul]
    exact le_max_iff.mp (high.trans bound)
  · rintro (hx|hy)
    · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by norm_num,by simpa [project x y hf] using hx⟩
    · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by norm_num,by simpa [project x y hf] using hy⟩

def contrast (x y : ℝ) := 2*(y-x)
def common (x y : ℝ) := x+2*y

theorem invert (x y : ℝ) :
    (common x y - contrast x y)/3 = x ∧ (2*common x y + contrast x y)/6 = y := by
  unfold common contrast
  constructor <;> ring

theorem strict_pass (x y : ℝ) :
    x < 0 ∧ y < 0 ↔ common x y < contrast x y ∧ contrast x y < -2*common x y := by
  unfold common contrast
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

variable {ι : Type*} {T : Set ι} {x y : ι → ℝ} {f : ι → H} {δ : ℝ}

/-- The directional witness is local to the window position. -/
def Moving (T : Set ι) (x y : ι → ℝ) (f : ι → H) (δ : ℝ) : Prop :=
  ∀ t ∈ T, Large (traceQ (x t) (y t) * f t) (f t) δ

theorem moving_iff (hf : ∀ t ∈ T, f t ≠ 0) :
    Moving T x y f δ ↔ ∀ t ∈ T, δ ≤ x t ∨ δ ≤ y t :=
  forall_congr' fun t => forall_congr' fun ht => directions _ _ _ (hf t ht)

/-- The exact cost of changing labels, including both strict deficits. -/
theorem switch_witness (hf : ∀ t ∈ T, f t ≠ 0)
    (high : Moving T x y f δ) (hd : 0 ≤ δ)
    {s t : ι} (hs : s ∈ T) (ht : t ∈ T) (a : x s < 0) (b : y t < 0) :
    2*δ < contrast (x s) (y s) ∧ contrast (x t) (y t) < -(2*δ) ∧
    4*δ - 2*(x s + y t) ≤ contrast (x s) (y s) - contrast (x t) (y t) := by
  have h := (moving_iff hf).mp high
  have u := (h s hs).resolve_left (not_le.mpr (a.trans_le hd))
  have v := (h t ht).resolve_right (not_le.mpr (b.trans_le hd))
  unfold contrast
  exact ⟨by linarith,by linarith,by linarith⟩

theorem reverse_moving (hf : ∀ t ∈ T, f t ≠ 0)
    (high : Moving T x y f δ) (hd : 0 ≤ δ)
    (small : ∀ s ∈ T, ∀ t ∈ T, contrast (x s) (y s) - contrast (x t) (y t) ≤ 4*δ) :
    (∀ s ∈ T, 0 ≤ x s) ∨ (∀ t ∈ T, 0 ≤ y t) := by
  by_contra! h
  obtain ⟨⟨s,hs,a⟩,t,ht,b⟩ := h
  have w := switch_witness hf high hd hs ht a b
  linarith only [small s hs t ht,w.1,w.2.1]

/-- A two-position model shows why switching needs to be tracked.
The excess above 4δ can be arbitrarily small, with no fixed winner. -/
theorem sharp {ε : ℝ} (he : 0 < ε) (hd : 0 ≤ δ) :
    let x : Bool → ℝ := fun i => if i then δ else -ε
    let y : Bool → ℝ := fun i => if i then -ε else δ
    Moving Set.univ x y (fun _ => 1) δ ∧ x false < 0 ∧ y true < 0 ∧
    contrast (x false) (y false) - contrast (x true) (y true) = 4*δ+4*ε ∧
    ∀ s t, contrast (x s) (y s) - contrast (x t) (y t) ≤ 4*δ+4*ε := by
  intro x y
  refine ⟨(moving_iff (f := fun _ => 1) (fun _ _ => one_ne_zero)).mpr ?_,
    neg_lt_zero.mpr he,neg_lt_zero.mpr he,?_,?_⟩
  · intro i _
    cases i <;> simp [x,y]
  · simp [x,y,contrast]
    ring
  · intro s t
    cases s <;> cases t <;> simp [x,y,contrast] <;> linarith

#print axioms large_component
#print axioms restore
#print axioms project
#print axioms directions
#print axioms invert
#print axioms strict_pass
#print axioms moving_iff
#print axioms switch_witness
#print axioms reverse_moving
#print axioms sharp
end QuaternionDirection
