import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic

namespace CylinderCounterexampleLines

/-- Outer dual degree selects the prime layer. The inner dual degree carries paint. -/
def layer (a b : ℝ) : DualNumber (DualNumber ℝ) := ⟨1,⟨a,b⟩⟩

theorem layer_mul (a b c d : ℝ) : layer a b * layer c d = layer (a+c) (b+d) := by
  apply TrivSqZeroExt.ext
  · change (1 : DualNumber ℝ)*1=1
    simp
  · rw [DualNumber.snd_mul]
    let pack (x y : ℝ) : DualNumber ℝ := ⟨x,y⟩
    change (1 : DualNumber ℝ) * pack c d + pack a b * 1 = pack (a+c) (b+d)
    simp only [one_mul,mul_one]
    exact TrivSqZeroExt.ext (add_comm c a) (add_comm d b)

theorem local_inverse (a b : ℝ) : layer (-a) (-b) * layer a b = 1 := by
  rw [layer_mul]
  simp only [neg_add_cancel]
  rfl

theorem prime_layer_product (v : List (ℝ × ℝ)) :
    (v.map (fun e => layer e.1 e.2)).prod =
      layer (v.map Prod.fst).sum (v.map Prod.snd).sum := by
  induction v with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,layer_mul]

/-- An identity and two identical turns have the same product in either order. -/
theorem end_products {G : Type*} [Monoid G] (t : G) :
    (1 * t * t, t * t * 1) = (t^2, t^2) := by simp [pow_two]

def triple (u v f : ℝ) := 8*(u+v-2*f)

/-- The variables are the logarithms of three distinct ordered primes. -/
theorem opposite_scores {l m r : ℝ} (hl : l < m) (hr : m < r) :
    0 < triple m r l ∧ triple l m r < 0 := by
  unfold triple
  constructor <;> linarith

theorem triple_span {l r u v f : ℝ} (hu : u ∈ Set.Icc l r)
    (hv : v ∈ Set.Icc l r) (hf : f ∈ Set.Icc l r) :
    |triple u v f| ≤ 16*(r-l) := by
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨vl,vr⟩ := hv
  obtain ⟨fl,fr⟩ := hf
  rw [abs_le]; unfold triple
  constructor <;> linarith

/-- (Signed score, log span) for each complete matched group. -/
theorem sum_span (groups : List (ℝ × ℝ))
    (hg : ∀ g ∈ groups, |g.1| ≤ 16*g.2) :
    |(groups.map Prod.fst).sum| ≤ 16*(groups.map Prod.snd).sum := by
  induction groups with
  | nil => simp
  | cons g gs ih =>
    have h := hg g (by simp)
    have t := ih (fun p hp => hg p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons,List.sum_cons]
    linarith [abs_add_le g.1 (gs.map Prod.fst).sum]

/-- K controls total matched log span relative to shell width. E bounds
unmatched prime mass. The conclusion is in Step 5's own height units. -/
theorem shell_bound (groups : List (ℝ × ℝ)) (x K residual E : ℝ) (hx : 0 < x)
    (hg : ∀ g ∈ groups, |g.1| ≤ 16*g.2)
    (hspan : (groups.map Prod.snd).sum ≤ K*Real.log 2) (he : |residual| ≤ E) :
    |((groups.map Prod.fst).sum + residual) / Real.sqrt x| ≤
      (16*K*Real.log 2+E)/Real.sqrt x := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg x)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.2 hx).le
  linarith [abs_add_le (groups.map Prod.fst).sum residual, sum_span groups hg]

/-- Both logarithm bounds use only field operations on the positive inputs. -/
theorem log_ratio_bounds {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (n - d) / n ≤ Real.log (n / d) ∧ Real.log (n / d) ≤ (n - d) / d := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hd hn)
    rw [Real.log_div hd.ne' hn.ne'] at h
    rw [sub_div, div_self hn.ne', Real.log_div hn.ne' hd.ne']
    linarith
  · rw [sub_div, div_self hd.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hn hd)

/-- Width of the rational enclosure for the logarithm of a positive ratio. -/
theorem log_ratio_bound_width {n d : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (n - d) / d - (n - d) / n = (n - d)^2 / (n * d) := by
  field_simp [hn.ne', hd.ne']

/-- The signed score of two turns at `p, q` and one fixed prime at `r`. -/
theorem triple_log_eq {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    triple (Real.log p) (Real.log q) (Real.log r) =
      8 * Real.log (p * q / r^2) := by
  rw [Real.log_div (mul_ne_zero hp.ne' hq.ne') (pow_ne_zero _ hr.ne'),
    Real.log_mul hp.ne' hq.ne', Real.log_pow]
  norm_num [triple]

/-- The two assignments of the fixed slot can have identical forward and reverse
    products, yet their signed scores have opposite signs. -/
theorem reversible_frame_collision {G : Type*} [Monoid G] (t : G)
    {l m r : ℝ} (hl : l < m) (hr : m < r) :
    (([1, t, t] : List G).prod, ([1, t, t] : List G).reverse.prod) =
      (([t, t, 1] : List G).prod, ([t, t, 1] : List G).reverse.prod) ∧
    0 < triple m r l ∧ triple l m r < 0 := by
  exact ⟨by simp, opposite_scores hl hr⟩

end CylinderCounterexampleLines

#print axioms CylinderCounterexampleLines.end_products
#print axioms CylinderCounterexampleLines.opposite_scores
#print axioms CylinderCounterexampleLines.triple_span
#print axioms CylinderCounterexampleLines.sum_span
#print axioms CylinderCounterexampleLines.shell_bound
#print axioms CylinderCounterexampleLines.layer_mul
#print axioms CylinderCounterexampleLines.local_inverse
#print axioms CylinderCounterexampleLines.prime_layer_product
#print axioms CylinderCounterexampleLines.log_ratio_bounds
#print axioms CylinderCounterexampleLines.log_ratio_bound_width
#print axioms CylinderCounterexampleLines.triple_log_eq
#print axioms CylinderCounterexampleLines.reversible_frame_collision
