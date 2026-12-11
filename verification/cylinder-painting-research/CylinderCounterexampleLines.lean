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

end CylinderCounterexampleLines

#print axioms CylinderCounterexampleLines.end_products
#print axioms CylinderCounterexampleLines.opposite_scores
#print axioms CylinderCounterexampleLines.triple_span
#print axioms CylinderCounterexampleLines.sum_span
#print axioms CylinderCounterexampleLines.shell_bound
#print axioms CylinderCounterexampleLines.layer_mul
#print axioms CylinderCounterexampleLines.local_inverse
#print axioms CylinderCounterexampleLines.prime_layer_product
