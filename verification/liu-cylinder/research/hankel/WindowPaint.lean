import LocalPaint

/-!
Four samples of the two coordinates suffice for the signed prime-power
mass of a whole interval. The two ends may taper across occupied gaps.
-/
noncomputable section
set_option autoImplicit false
namespace FieldTarget.Spire.Orders.WindowPaint
open FieldTarget.Spire.Orders.Polygon PrimePairArea LocalPaint
open FieldTarget.Spire.Second.ThreeLabels
open FieldTarget.CylinderThesis.Ellipse S3Windows

def difference (a b c d : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f b - f a)/(b-a) - (f d - f c)/(d-c)

def window (a b c d v : ℝ) : ℝ :=
  if v ≤ a then 0 else if v < b then (v-a)/(b-a)
  else if v ≤ c then 1 else if v < d then (d-v)/(d-c) else 0

def measure (a b c d : ℝ) (p : ℝ → Pt) : ℝ :=
  (walk lin 0 [p a, ((b-a)⁻¹,(b-a)⁻¹), p b, 0,
    p c, (-(d-c)⁻¹,-(d-c)⁻¹), p d] 0 2).imI

theorem four_points (a b c d : ℝ) (p : ℝ → Pt) :
    2 * measure a b c d p = difference a b c d (fun s => readMark (p s)) := by
  rw [measure,linear_polygon,(entries ..).1]
  simp [scal,along,area,det,readMark,difference]
  ring

theorem adjacent (a b c d e f : ℝ) (p : ℝ → Pt) :
    measure a b c d p + measure c d e f p = measure a b e f p := by
  have x := four_points a b c d p
  have y := four_points c d e f p
  have z := four_points a b e f p
  unfold difference at x y z
  linarith only [x,y,z]

theorem single {a b c : ℝ} (ha : a < b) (hb : b < c) (p : ℝ → Pt) :
    (b-a)*(c-b)*measure a b b c p = LocalPaint.probe a b c p := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_left_comm, four_points,LocalPaint.three,difference]
  field_simp

theorem test {a b c d : ℝ} (ha : a < b) (hb : b ≤ c) (hc : c < d) (v : ℝ) :
    difference a b c d (tent v) = window a b c d v := by
  have hbc := hb.trans hc.le
  have hac := ha.le.trans hb
  unfold difference window tent
  by_cases h : v ≤ a
  · rw [ite_eq_left h,min_eq_right h,min_eq_right (h.trans ha.le),
        min_eq_right (h.trans hac),min_eq_right (h.trans (ha.le.trans hbc))]
    field_simp
    ring
  rw [ite_eq_right h,min_eq_left (le_of_not_ge h)]
  by_cases j : v < b
  · rw [ite_eq_left j,min_eq_right j.le,min_eq_right (j.le.trans hb),
        min_eq_right (j.le.trans hbc)]
    field_simp
    ring
  rw [ite_eq_right j,min_eq_left (le_of_not_gt j)]
  by_cases k : v ≤ c
  · rw [ite_eq_left k,min_eq_right k,min_eq_right (k.trans hc.le)]
    field_simp
    ring
  rw [ite_eq_right k,min_eq_left (le_of_not_ge k)]
  by_cases t : v < d
  · rw [ite_eq_left t,min_eq_right t.le]
    field_simp
    ring
  rw [ite_eq_right t,min_eq_left (le_of_not_gt t)]
  field_simp
  ring

variable {ι : Type*} (S : Finset ι)

theorem integrate {a b c d : ℝ} (ha : a < b) (hb : b ≤ c) (hc : c < d)
    (f : ℝ → ℝ) (v z : ι → ℝ)
    (hf : ∀ t, f t = ∑ i ∈ S, z i * tent (v i) t) :
    difference a b c d f = ∑ i ∈ S, z i * window a b c d (v i) := by
  rw [difference,hf,hf,hf,hf,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      Finset.sum_div,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← test ha hb hc,difference]
  ring

theorem prime_mass {a b c d : ℝ} (ha : a < b) (hb : b ≤ c) (hc : c < d)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23) :
    2 * measure a b c d (curve S p k v w B₀) =
      ∑ i ∈ S, ink p k w i * window a b c d (v i) := by
  rw [four_points]
  apply integrate S ha hb hc
  intro s
  have hm := prime_window S p k (fun i => w i*tent (v i) s) (B₀ s) hp h
  rw [read_signed] at hm
  simp only [curve,readMark]
  rw [hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ink
  ring

theorem interior {a b c d : ℝ} (ha : a < b) (hb : b ≤ c) (hc : c < d)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23)
    (clear : ∀ i ∈ S, v i ≤ a ∨ (b ≤ v i ∧ v i ≤ c) ∨ d ≤ v i) :
    2 * measure a b c d (curve S p k v w B₀) =
      ∑ i ∈ S with b ≤ v i ∧ v i ≤ c, ink p k w i := by
  rw [prime_mass S ha hb hc p k v w B₀ hp h,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold window
  rcases clear i hi with u | ⟨u,t⟩ | u
  · have j := u.trans_lt ha
    rw [ite_eq_left u, ite_eq_right (fun y => j.not_ge y.1),mul_zero]
  · rw [ite_eq_right (ha.trans_le u).not_ge,ite_eq_right (not_lt.mpr u),ite_eq_left t,
        ite_eq_left (And.intro u t),mul_one]
  · have j := hc.trans_le u
    rw [ite_eq_right ((ha.trans_le hb).trans j).not_ge,
        ite_eq_right (not_lt.mpr (hb.trans j.le)),ite_eq_right j.not_ge,ite_eq_right (not_lt.mpr u),
        ite_eq_right (fun y => j.not_ge y.2),mul_zero]

/-- The two end ordinates recover the sum when all positions lie in
[b,c]. The endpoints 0 and 1 of the tent family contribute nothing. -/
def ends (b c : ℝ) (p : ℝ → Pt) : ℝ :=
  (walk lin 0 [(b⁻¹,b⁻¹), p b, 0, ((1-c)⁻¹,(1-c)⁻¹), p c] 0 2).imI

theorem two_points (b c : ℝ) (f : ℝ → Pt) :
    2 * ends b c f = readMark (f b)/b + readMark (f c)/(1-c) := by
  rw [ends,linear_polygon,(entries ..).1]
  simp [scal,along,area,det,readMark]
  ring

theorem sum_from_ends {b c : ℝ} (hb : 0 < b) (hc : c < 1)
    (f : ℝ → ℝ) (v z : ι → ℝ)
    (inside : ∀ i ∈ S, b ≤ v i ∧ v i ≤ c)
    (hf : ∀ t, f t = ∑ i ∈ S, z i * tent (v i) t) :
    f b/b + f c/(1-c) = ∑ i ∈ S, z i := by
  rw [hf,hf,Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h,j⟩ := inside i hi
  unfold tent
  rw [min_eq_left h,min_eq_right j]
  field_simp
  ring

theorem all_powers {b c : ℝ} (hb : 0 < b) (hc : c < 1)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23)
    (inside : ∀ i ∈ S, b ≤ v i ∧ v i ≤ c) :
    2 * ends b c (curve S p k v w B₀) = ∑ i ∈ S, ink p k w i := by
  rw [two_points]
  refine sum_from_ends S hb hc (fun s => readMark (curve S p k v w B₀ s))
    v (ink p k w) inside ?_
  intro s
  have hm := prime_window S p k (fun i => w i*tent (v i) s) (B₀ s) hp h
  rw [read_signed] at hm
  simp only [curve,readMark]
  rw [hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ink
  ring

theorem error {b c ε : ℝ} (hb : 0 < b) (hc : c < 1)
    (f g : ℝ → Pt) (h : |readMark (f b) - readMark (g b)| ≤ ε)
    (k : |readMark (f c) - readMark (g c)| ≤ ε) :
    |2 * ends b c f - 2 * ends b c g| ≤ ε/b + ε/(1-c) := by
  rw [two_points,two_points, add_sub_add_comm,← sub_div,← sub_div]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_div,abs_of_pos hb, abs_of_pos (sub_pos.mpr hc)]
  exact add_le_add (div_le_div_of_nonneg_right h hb.le)
    (div_le_div_of_nonneg_right k (sub_nonneg.mpr hc.le))

/-- The comparison with the even coordinate holds for the same weights
and centre on each of the two input ordinates. -/
theorem upper {b c : ℝ} (hb : 0 < b) (hc : c < 1)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (inside : ∀ i ∈ S, b ≤ v i ∧ v i ≤ c) (budget : ℝ) :
    let f := curve S p k v w B₀
    (∑ i ∈ S, w i*(corrected A (p i) (k i) : ℝ)/4) ≤ budget ↔
      ((f b).1 + 2*(f b).2)/b + ((f c).1 + 2*(f c).2)/(1-c) ≤
        2 * ends b c f + 3*(budget - (B₀ b/b + B₀ c/(1-c))) := by
  intro f
  have he := sum_from_ends S hb hc (fun s => (f s).1 + B₀ s)
    v (fun i => w i*(corrected A (p i) (k i) : ℝ)/4) inside (by
      intro s
      simp only [f,curve,sub_add_cancel]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
  rw [two_points]
  unfold readMark
  rw [← he]
  simp only [add_div,sub_div,mul_div_assoc]
  constructor <;> intro h₀ <;> linarith only [h₀]

/-- The sampling positions can be chosen from the scales and the two
endpoints alone. Strict inequalities exclude integers at the endpoints. -/
def leftGap (X H r : ℝ) := ((⌊r*X⌋ : ℝ) + 1 - r*X)/(r*H)
def rightGap (X H r : ℝ) := (r*(X+H) - ((⌈r*(X+H)⌉ : ℝ) - 1))/(r*H)

theorem gaps {X H r : ℝ} (hH : 0 < H) (hr : 0 < r) :
    0 < leftGap X H r ∧ 0 < rightGap X H r := by
  exact ⟨div_pos (sub_pos.mpr (Int.lt_floor_add_one _)) (mul_pos hr hH),
    div_pos (sub_pos.mpr (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))) (mul_pos hr hH)⟩

theorem grid {X H r : ℝ} (hH : 0 < H) (hr : 0 < r) (n : ℕ)
    (left : r*X < n) (right : (n:ℝ) < r*(X+H)) :
    leftGap X H r ≤ (n-r*X)/(r*H) ∧ (n-r*X)/(r*H) ≤ 1-rightGap X H r := by
  have hl : ⌊r*X⌋ < (n:ℤ) := by exact_mod_cast (Int.floor_le _).trans_lt left
  have hu : (n:ℤ) < ⌈r*(X+H)⌉ := by exact_mod_cast right.trans_le (Int.le_ceil _)
  have a : (⌊r*X⌋ : ℝ)+1 ≤ n := by
    exact_mod_cast (show ⌊r*X⌋+1 ≤ (n:ℤ) by omega)
  have z : (n:ℝ) ≤ (⌈r*(X+H)⌉ : ℝ)-1 := by
    exact_mod_cast (show (n:ℤ) ≤ ⌈r*(X+H)⌉-1 by omega)
  constructor
  · exact div_le_div_of_nonneg_right (sub_le_sub_right a _) (mul_pos hr hH).le
  · rw [rightGap, le_sub_iff_add_le, ← add_div, div_le_iff₀ (mul_pos hr hH)]
    linarith only [z]

/-- Positions on the progression n = residue + step*j admit a tighter
bracket. This includes every odd prime power when step = 2, residue = 1. -/
theorem progression {X H r step residue n : ℝ}
    (hH : 0 < H) (hr : 0 < r) (hs : 0 < step)
    (shape : ∃ j : ℕ, n = residue + step*j)
    (left : r*X < n) (right : n < r*(X+H)) :
    let Y := (r*X-residue)/step
    let L := r*H/step
    leftGap Y L 1 ≤ (n-r*X)/(r*H) ∧ (n-r*X)/(r*H) ≤ 1-rightGap Y L 1 := by
  intro Y L
  obtain ⟨j,hj⟩ := shape
  have hl : 1*Y < j := by
    unfold Y
    rw [one_mul,div_lt_iff₀ hs]
    linarith only [left,hj]
  have hu : (j:ℝ) < 1*(Y+L) := by
    unfold Y L
    rw [one_mul,← add_div,lt_div_iff₀ hs]
    linarith only [right,hj]
  have hz : ((j:ℝ)-1*Y)/(1*L) = (n-r*X)/(r*H) := by
    unfold Y L
    rw [hj]
    field_simp
    ring
  rw [← hz]
  exact grid (div_pos (mul_pos hr hH) hs) one_pos j hl hu

theorem odd_power {X H r : ℝ} (hH : 0 < H) (hr : 0 < r)
    {p : ℕ} (hp : Nat.Prime p) (h₂ : p ≠ 2) (m : ℕ)
    (left : r*X < (p^m:ℕ)) (right : ((p^m:ℕ):ℝ) < r*(X+H)) :
    let Y := (r*X-1)/2
    let L := r*H/2
    leftGap Y L 1 ≤ ((p^m:ℕ)-r*X)/(r*H) ∧
      ((p^m:ℕ)-r*X)/(r*H) ≤ 1-rightGap Y L 1 := by
  apply progression (residue:=1) hH hr (by norm_num : (0:ℝ) < 2) _ left right
  obtain ⟨j,hj⟩ := (hp.odd_of_ne_two h₂).pow (n:=m)
  exact ⟨j,by exact_mod_cast (show p^m = 1+2*j by omega)⟩

variable (T : Finset ℝ) (ne : T.Nonempty) (X H : ℝ)
def first := min (1/2:ℝ) (T.inf' ne (leftGap X H))
def last := 1 - min (1/2:ℝ) (T.inf' ne (rightGap X H))

theorem inner (hH : 0 < H) (ht : ∀ r ∈ T, 0 < r) :
    0 < first T ne X H ∧ first T ne X H ≤ last T ne X H ∧ last T ne X H < 1 := by
  unfold first last
  refine ⟨lt_min (by norm_num) ((Finset.lt_inf'_iff ne).mpr (fun r hr =>
    (gaps hH (ht r hr)).1)),?_,sub_lt_self _ (lt_min (by norm_num)
      ((Finset.lt_inf'_iff ne).mpr (fun r hr => (gaps hH (ht r hr)).2)))⟩
  have a := min_le_left (1/2:ℝ) (T.inf' ne (leftGap X H))
  have z := min_le_left (1/2:ℝ) (T.inf' ne (rightGap X H))
  linarith only [a,z]

theorem bracket (hH : 0 < H) (ht : ∀ r ∈ T, 0 < r) {r : ℝ} (hr : r ∈ T) (n : ℕ)
    (left : r*X < n) (right : (n:ℝ) < r*(X+H)) :
    first T ne X H ≤ (n-r*X)/(r*H) ∧ (n-r*X)/(r*H) ≤ last T ne X H := by
  obtain ⟨h,j⟩ := grid hH (ht r hr) n left right
  exact ⟨(min_le_right _ _).trans ((Finset.inf'_le (leftGap X H) hr).trans h),
    j.trans (sub_le_sub_left ((min_le_right _ _).trans
      (Finset.inf'_le (rightGap X H) hr)) _)⟩

theorem preset (hH : 0 < H) (ht : ∀ r ∈ T, 0 < r)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23)
    (positions : ∀ i ∈ S, ∃ r ∈ T, let n : ℕ := p i ^ (k i + 1)
      r*X < n ∧ (n:ℝ) < r*(X+H) ∧ v i = (n-r*X)/(r*H)) :
    2 * ends (first T ne X H) (last T ne X H) (curve S p k v w B₀) =
      ∑ i ∈ S, ink p k w i := by
  obtain ⟨hb,_,hc⟩ := inner T ne X H hH ht
  apply all_powers S hb hc p k v w B₀ hp h
  intro i hi
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := positions i hi
  rw [h₃]
  exact bracket T ne X H hH ht hr _ h₁ h₂

#print axioms progression
#print axioms odd_power
#print axioms gaps
#print axioms grid
#print axioms inner
#print axioms bracket
#print axioms preset

#print axioms two_points
#print axioms sum_from_ends
#print axioms all_powers
#print axioms error
#print axioms upper

#print axioms four_points
#print axioms adjacent
#print axioms single
#print axioms test
#print axioms integrate
#print axioms prime_mass
#print axioms interior

end FieldTarget.Spire.Orders.WindowPaint
