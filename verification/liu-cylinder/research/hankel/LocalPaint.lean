import ThreeLabels
import PolygonPaint
import PrimePairArea
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
A signed prime-power sum in a single quaternion coefficient.
The two points on the diagonal depend only on the chosen three abscissae.
-/
noncomputable section
set_option autoImplicit false
namespace FieldTarget.Spire.Orders.LocalPaint
open FieldTarget.Spire.Orders.Polygon PrimePairArea
open FieldTarget.Spire.Second.ThreeLabels
open FieldTarget.CylinderThesis.Ellipse S3Windows

def readMark (p : Pt) : ℝ := 2*(p.2-p.1)

/-- The two control points have sizes right gap and negative left gap.
The walk returns to the origin. We read its quadratic i coefficient. -/
def probe (a b c : ℝ) (p : ℝ → Pt) : ℝ :=
  (walk lin 0 [p a,(c-b,c-b),p b,(a-b,a-b),p c] 0 2).imI

theorem three (a b c : ℝ) (p : ℝ → Pt) :
    2*probe a b c p = (c-b)*(readMark (p b)-readMark (p a)) -
      (b-a)*(readMark (p c)-readMark (p b)) := by
  rw [probe,linear_polygon,(entries ..).1]
  simp [scal,along,area,det,readMark]
  ring

theorem shift (a b c : ℝ) (p : ℝ → Pt) (f : ℝ → ℝ) :
    probe a b c (fun s => ((p s).1+f s,(p s).2+f s)) = probe a b c p := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [three,three]
  simp only [readMark]
  ring

def localWeight (a b c v : ℝ) :=
  if v ≤ a then 0 else if v ≤ b then (c-b)*(v-a)
  else if v < c then (b-a)*(c-v) else 0

theorem tent_probe {a b c : ℝ} (h : a < b) (j : b < c) (v : ℝ) :
    (c-b)*(tent v b-tent v a)-(b-a)*(tent v c-tent v b) =
    localWeight a b c v := by
  unfold tent localWeight
  by_cases hv : v ≤ a
  · rw [ite_eq_left hv,min_eq_right (hv.trans h.le),min_eq_right hv,
      min_eq_right ((hv.trans h.le).trans j.le)]
    ring
  rw [ite_eq_right hv,min_eq_left (le_of_not_ge hv)]
  by_cases hb : v ≤ b
  · rw [ite_eq_left hb,min_eq_right hb,min_eq_right (hb.trans j.le)]
    ring
  rw [ite_eq_right hb,min_eq_left (le_of_not_ge hb)]
  by_cases hc : v < c
  · rw [ite_eq_left hc,min_eq_right hc.le]
    ring
  rw [ite_eq_right hc,min_eq_left (le_of_not_gt hc)]
  ring

variable {ι : Type*} (S : Finset ι)

theorem weighted {a b c : ℝ} (h : a < b) (j : b < c)
    (p : ℝ → Pt) (v z : ι → ℝ)
    (hp : ∀ s, readMark (p s) = ∑ i ∈ S, z i*tent (v i) s) :
    2*probe a b c p = ∑ i ∈ S, z i*localWeight a b c (v i) := by
  rw [three,hp,hp,hp,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tent_probe h j]
  ring

def curve (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ) (s : ℝ) : Pt :=
  ((∑ i ∈ S, (w i*tent (v i) s)*(corrected A (p i) (k i) : ℝ)/4) - B₀ s,
   (∑ i ∈ S, (w i*tent (v i) s)*(corrected B (p i) (k i) : ℝ)/4) - B₀ s)

def ink (p k : ι → ℕ) (w : ι → ℝ) (i : ι) :=
  w i * (S3Windows.paint (power (byCylinder (p i)) (k i+1)) : ℝ)

theorem prime_probe {a b c : ℝ} (ha : a < b) (hb : b < c)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23) :
    2*probe a b c (curve S p k v w B₀) =
      ∑ i ∈ S, ink p k w i * localWeight a b c (v i) := by
  apply weighted S ha hb
  intro s
  have hm := prime_window S p k (fun i => w i*tent (v i) s) (B₀ s) hp h
  rw [read_signed] at hm
  simp only [curve,readMark]
  rw [hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ink
  ring

theorem isolate {a b c : ℝ} (ha : a < b) (hb : b < c)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23)
    (i : ι) (hi : i ∈ S) (hv : v i = b)
    (gap : ∀ j ∈ S, j ≠ i → v j ≤ a ∨ c ≤ v j) :
    2*probe a b c (curve S p k v w B₀) =
      (b-a)*(c-b)*ink p k w i := by
  rw [prime_probe S ha hb p k v w B₀ hp h,Finset.sum_eq_single_of_mem i hi]
  · rw [hv,localWeight,ite_eq_right (not_le_of_gt ha),ite_eq_left le_rfl]
    ring
  intro j hmem hne
  unfold localWeight
  rcases gap j hmem hne with hx|hx
  · rw [ite_eq_left hx,mul_zero]
  · rw [ite_eq_right (not_le_of_gt ((ha.trans hb).trans_le hx)),
      ite_eq_right (not_le_of_gt (hb.trans_le hx)),ite_eq_right (not_lt_of_ge hx),mul_zero]

/-- The physical location before rescaling to the observation interval.
The index d is 11-j and e is 0 or 1 for the two translated rows. -/
def location (p m d e : ℕ) :=
  (p:ℚ)^m * (41/39:ℚ)^(2*d) * (221/200:ℚ)^e

theorem unit_at {p n : ℕ} (h : ¬p ∣ n) : padicValRat p (n:ℚ) = 0 := by
  rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd h]
  rfl

theorem scales :
    padicValRat 2 (41/39) = 0 ∧ padicValRat 2 (221/200) = -3 ∧
    padicValRat 3 (41/39) = -1 ∧ padicValRat 3 (221/200) = 0 := by
  have h₂ : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p:=2) (by decide)
  have h₃ : padicValRat 3 3 = 1 := by simpa using padicValRat.self (p:=3) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · rw [padicValRat.div (by norm_num) (by norm_num)]
    norm_num [show padicValRat 2 41 = 0 by simpa using unit_at (p:=2) (n:=41) (by decide),
      show padicValRat 2 39 = 0 by simpa using unit_at (p:=2) (n:=39) (by decide)]
  · rw [show (200:ℚ) = 2^3*25 by norm_num,
      padicValRat.div (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num),padicValRat.pow,h₂]
    norm_num [show padicValRat 2 221 = 0 by simpa using unit_at (p:=2) (n:=221) (by decide),
      show padicValRat 2 25 = 0 by simpa using unit_at (p:=2) (n:=25) (by decide)]
  · rw [show (39:ℚ) = 3*13 by norm_num,
      padicValRat.div (by norm_num) (by norm_num),
      padicValRat.mul (by norm_num) (by norm_num),h₃]
    norm_num [show padicValRat 3 41 = 0 by simpa using unit_at (p:=3) (n:=41) (by decide),
      show padicValRat 3 13 = 0 by simpa using unit_at (p:=3) (n:=13) (by decide)]
  · rw [padicValRat.div (by norm_num) (by norm_num)]
    norm_num [show padicValRat 3 221 = 0 by simpa using unit_at (p:=3) (n:=221) (by decide),
      show padicValRat 3 200 = 0 by simpa using unit_at (p:=3) (n:=200) (by decide)]

theorem location_code {p : ℕ} (hp : p.Prime) (hl : 3 < p) (m d e : ℕ) :
    padicValRat 2 (location p m d e) = -3*(e : ℤ) ∧
    padicValRat 3 (location p m d e) = -2*(d : ℤ) := by
  have h₂ : ¬2 ∣ p := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_two hp]; omega
  have h₃ : ¬3 ∣ p := by rw [Nat.prime_dvd_prime_iff_eq Nat.prime_three hp]; omega
  have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  obtain ⟨u,v,w,x⟩ := scales
  unfold location
  constructor
  · rw [padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity),padicValRat.pow,
      padicValRat.pow,padicValRat.pow,unit_at h₂,u,v]
    ring
  · rw [padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity),padicValRat.pow,
      padicValRat.pow,padicValRat.pow,unit_at h₃,w,x]
    push_cast
    ring

theorem no_collision {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 3 < p) (g : 3 < q)
    {m n d e i j : ℕ} (hm : 0 < m)
    (same : location p m d e = location q n i j) :
    p = q ∧ m = n ∧ d = i ∧ e = j := by
  obtain ⟨a,b⟩ := location_code hp h m d e
  obtain ⟨u,v⟩ := location_code hq g n i j
  rw [same] at a b
  have hd : d = i := by omega
  have he : e = j := by omega
  subst i
  subst j
  unfold location at same
  have eq : (p:ℚ)^m = (q:ℚ)^n :=
    mul_right_cancel₀ (by positivity : (41/39:ℚ)^(2*d) ≠ 0)
      (mul_right_cancel₀ (by positivity : (221/200:ℚ)^e ≠ 0) same)
  have : Fact p.Prime := ⟨hp⟩
  have hpow := congrArg (padicValRat p) eq
  rw [padicValRat.pow,padicValRat.pow,padicValRat.self hp.one_lt] at hpow
  have hq' : p = q := by
    by_contra hne
    have hn : ¬p ∣ q := fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)
    rw [unit_at hn,mul_zero,mul_one] at hpow
    omega
  subst q
  rw [padicValRat.self hp.one_lt] at hpow
  exact ⟨rfl,by omega,rfl,rfl⟩

theorem offset {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : 3 < p) (g : 3 < q)
    {m n d e i j : ℕ} (hm : 0 < m) (X H : ℚ) (hH : H ≠ 0)
    (same : (location p m d e-X)/H = (location q n i j-X)/H) :
    p = q ∧ m = n ∧ d = i ∧ e = j := by
  exact no_collision hp hq h g hm (sub_left_inj.mp ((div_left_inj₀ hH).mp same))

/-- For a nonzero individual weight the signed coefficient determines
the powered mark. This holds for either sign of the weight. -/
theorem decode_mark {a b c : ℝ} (ha : a < b) (hb : b < c)
    (p k : ι → ℕ) (v w : ι → ℝ) (B₀ : ℝ → ℝ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (h : ∀ i ∈ S, p i ≠ 23)
    (i : ι) (hi : i ∈ S) (hv : v i = b) (hw : w i ≠ 0)
    (gap : ∀ j ∈ S, j ≠ i → v j ≤ a ∨ c ≤ v j) :
    (2*probe a b c (curve S p k v w B₀))/((b-a)*(c-b)*w i) =
      (S3Windows.paint (power (byCylinder (p i)) (k i+1)) : ℝ) := by
  rw [isolate S ha hb p k v w B₀ hp h i hi hv gap,ink,
    div_eq_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha.ne')
      (sub_ne_zero.mpr hb.ne')) hw)]
  ring

#print axioms decode_mark
#print axioms three
#print axioms shift
#print axioms tent_probe
#print axioms weighted
#print axioms prime_probe
#print axioms isolate
#print axioms unit_at
#print axioms scales
#print axioms location_code
#print axioms no_collision
#print axioms offset

end FieldTarget.Spire.Orders.LocalPaint
