import Reverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open Finset
noncomputable section
namespace OrbWeights30
variable {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
def mass := ∑ i ∈ s, w i
def fit := (∑ i ∈ s, w i * z i) / mass s w
def loss (t : ℝ) := ∑ i ∈ s, w i * (z i - t)^2
def rho (t : ℝ) := (∑ i ∈ s, w i * |z i - t|) / mass s w
def p (t : ℝ) := ∑ i ∈ s, √(w i) * (|√(w i)*(z i-t)| + √(w i)*(z i-t))/2
def n (t : ℝ) := ∑ i ∈ s, √(w i) * (|√(w i)*(z i-t)| - √(w i)*(z i-t))/2

theorem moments (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (t : ℝ) :
    p s w z t - n s w z t = mass s w * (fit s w z - t) ∧
    p s w z t + n s w z t = mass s w * rho s w z t := by
  unfold p n fit rho
  rw [mul_sub,mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hm.ne']
  unfold mass
  rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  constructor
  · refine sum_congr rfl (fun i hi => ?_)
    have h := Real.sq_sqrt (hw i hi)
    linear_combination (z i - t)*h
  · refine sum_congr rfl (fun i hi => ?_)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have h := Real.sq_sqrt (hw i hi)
    linear_combination |z i - t| * h

theorem rho_lower (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (t : ℝ) :
    |fit s w z - t| ≤ rho s w z t := by
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
  unfold fit rho
  rw [mul_sub,mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hm.ne']
  unfold mass
  rw [sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun i hi => by rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)])

theorem square_lower (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (t : ℝ) :
    mass s w * rho s w z t ^ 2 ≤ loss s w z t := by
  let r := rho s w z t
  have h : mass s w * r = ∑ i ∈ s, w i * |z i - t| := mul_div_cancel₀ _ hm.ne'
  have hl : 0 ≤ loss s w z t - (2*r)*(∑ i ∈ s, w i * |z i - t|) + mass s w * r^2 := by
    unfold loss mass
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,← sum_add_distrib]
    refine sum_nonneg (fun i hi => ?_)
    have he := mul_nonneg (hw i hi) (sq_nonneg (|z i - t| - r))
    rw [sub_sq,sq_abs] at he
    linarith only [he]
  rw [← h] at hl
  change mass s w * r^2 ≤ _
  linarith only [hl]

theorem shift_upper (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (b t : ℝ) :
    rho s w z t ≤ |b-t| + √(loss s w z b / mass s w) := by
  have hr : rho s w z b ≤ √(loss s w z b / mass s w) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hm, mul_comm]
    exact square_lower s w z hw hm b
  apply le_trans _ (add_le_add (le_refl |b-t|) hr)
  unfold rho
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  unfold mass
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun i hi => ?_)
  have he := mul_le_mul_of_nonneg_left (abs_sub_le (z i) b t) (hw i hi)
  linarith only [he]

def K (a b : Finset ι) := (fit a w z-fit b w z) *
  (rho a w z ((fit a w z+fit b w z)/2) + rho b w z ((fit a w z+fit b w z)/2))

theorem kj (a b : Finset ι) (hw : ∀ i, 0 ≤ w i) (ha : 0 < mass a w) (hb : 0 < mass b w) :
    (fit a w z - fit b w z)^2 ≤ |K w z a b| := by
  let x := fit a w z
  let y := fit b w z
  let t := (x+y)/2
  have h := rho_lower a w z (fun i _ => hw i) ha t
  have k := rho_lower b w z (fun i _ => hw i) hb t
  have hl : |x-y| ≤ rho a w z t + rho b w z t := by
    have htri := abs_sub_le x t y
    rw [abs_sub_comm t y] at htri
    exact htri.trans (add_le_add h k)
  unfold K
  rw [abs_mul,← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg _)

theorem group_squares (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (b u : ℝ)
    (hr : ∀ i ∈ s, u ≤ |z i-b| ∧ |z i-b| ≤ 2*u) :
    loss s w z b ≤ (9/8)*mass s w*(rho s w z b)^2 := by
  let r := rho s w z b
  have h : mass s w * r = ∑ i ∈ s, w i * |z i - b| := mul_div_cancel₀ _ hm.ne'
  calc
    _ ≤ 3*u*(∑ i ∈ s, w i * |z i - b|) - 2*u^2 * mass s w := by
      unfold loss mass
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum (fun i hi => ?_)
      obtain ⟨hl,hu⟩ := hr i hi
      have hp := mul_nonneg (hw i hi) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      have hs : |z i-b|^2 = (z i-b)^2 := sq_abs _
      linarith only [hp, congrArg (fun x => w i*x) hs]
    _ ≤ _ := by
      rw [← h]
      change _ ≤ (9/8)*mass s w*r^2
      linarith only [mul_nonneg hm.le (sq_nonneg (u-3*r/4))]


theorem avg_gap (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w)
    (b u : ℝ) (hg : (∀ i ∈ s, u ≤ z i-b ∧ z i-b ≤ 2*u) ∨
      (∀ i ∈ s, u ≤ b-z i ∧ b-z i ≤ 2*u)) :
    rho s w z b = |fit s w z-b| ∧
    rho s w z ((fit s w z+b)/2) = |fit s w z-b|/2 := by
  have hs (t : ℝ) : ∑ i ∈ s, w i*(z i-t) = mass s w*(fit s w z-t) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    unfold fit
    rw [mul_div_cancel₀ _ hm.ne']
    rfl
  have hp (t : ℝ) (h : ∀ i ∈ s, t ≤ z i) : rho s w z t = fit s w z-t := by
    unfold rho
    apply (div_eq_iff hm.ne').mpr
    rw [mul_comm,← hs]
    exact sum_congr rfl (fun i hi => by rw [abs_of_nonneg (sub_nonneg.mpr (h i hi))])
  have hn (t : ℝ) (h : ∀ i ∈ s, z i ≤ t) : rho s w z t = -(fit s w z-t) := by
    unfold rho
    apply (div_eq_iff hm.ne').mpr
    rw [mul_comm,mul_neg,← hs,← sum_neg_distrib]
    exact sum_congr rfl (fun i hi => by rw [abs_of_nonpos (sub_nonpos.mpr (h i hi)),mul_neg])
  rcases hg with h|h
  · have hl : mass s w*u ≤ mass s w*(fit s w z-b) := by
      rw [← hs]; unfold mass; rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).1 (hw i hi))
    have hu : mass s w*(fit s w z-b) ≤ mass s w*(2*u) := by
      rw [← hs]; unfold mass; rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi).2 (hw i hi))
    have hl' := le_of_mul_le_mul_left hl hm
    have hu' := le_of_mul_le_mul_left hu hm
    rw [hp b (fun i hi => by linarith [(h i hi).1]), hp _ (fun i hi => by linarith [(h i hi).1]),
        abs_of_nonneg (by linarith : 0 ≤ fit s w z-b)]
    exact ⟨rfl,by ring⟩
  · have hl : mass s w*(-(2*u)) ≤ mass s w*(fit s w z-b) := by
      rw [← hs]; unfold mass; rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (by linarith [(h i hi).2]) (hw i hi))
    have hu : mass s w*(fit s w z-b) ≤ mass s w*(-u) := by
      rw [← hs]; unfold mass; rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (by linarith [(h i hi).1]) (hw i hi))
    have hl' := le_of_mul_le_mul_left hl hm
    have hu' := le_of_mul_le_mul_left hu hm
    rw [hn b (fun i hi => by linarith [(h i hi).1]), hn _ (fun i hi => by linarith [(h i hi).1]),
        abs_of_nonpos (by linarith : fit s w z-b ≤ 0)]
    exact ⟨rfl,by ring⟩

#print axioms avg_gap

theorem group_est (hw : ∀ i, 0 ≤ w i) (hm : 0 < mass s w)
    (b : Finset ι) (hb : 0 < mass b w) (u : ℝ)
    (hg : (∀ i ∈ s, u ≤ z i-fit b w z ∧ z i-fit b w z ≤ 2*u) ∨
      (∀ i ∈ s, u ≤ fit b w z-z i ∧ fit b w z-z i ≤ 2*u)) :
    loss s w z (fit b w z) ≤ 9/8 * (mass s w * |K w z s b|) ∧
    mass s w * |K w z s b| ≤ loss s w z (fit b w z) +
      mass s w * |fit s w z-fit b w z| * √(loss b w z (fit b w z) / mass b w) := by
  have hw' : ∀ i ∈ s, 0 ≤ w i := fun i _ => hw i
  obtain ⟨hr,ht⟩ := avg_gap s w z hw' hm (fit b w z) u hg
  have hrange : ∀ i ∈ s, u ≤ |z i-fit b w z| ∧ |z i-fit b w z| ≤ 2*u := by
    intro i hi
    rcases hg with h|h
    · obtain ⟨h1,h2⟩ := h i hi
      rw [abs_of_nonneg (by linarith : 0 ≤ z i - fit b w z)]
      exact ⟨h1,h2⟩
    · obtain ⟨h1,h2⟩ := h i hi
      rw [abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ fit b w z-z i)]
      exact ⟨h1,h2⟩
  constructor
  · have hl := group_squares s w z hw' hm _ _ hrange
    rw [hr,sq_abs,mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (kj w z s b hw hm hb) hm.le) (by norm_num))
  let a := fit s w z
  let c := fit b w z
  let t := (a+c)/2
  have hu := shift_upper b w z (fun i _ => hw i) hb c t
  have he : |c-t| = |a-c|/2 := by
    rw [show c-t = -(a-c)/2 by unfold t; ring, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [he] at hu
  have hj := square_lower s w z hw' hm c
  rw [hr] at hj
  have hnn := rho_lower b w z (fun i _ => hw i) hb t
  unfold K
  rw [abs_mul,ht,abs_of_nonneg (add_nonneg (by positivity)
    ((abs_nonneg _).trans hnn))]
  change mass s w * (|a-c| * (|a-c|/2 + rho b w z t)) ≤ loss s w z c +
    mass s w * |a-c| * √(loss b w z c / mass b w)
  change mass s w * |a-c|^2 ≤ loss s w z c at hj
  linarith only [hj,mul_le_mul_of_nonneg_left hu (mul_nonneg hm.le (abs_nonneg (a-c)))]
#print axioms group_est

theorem groups (hw : ∀ i, 0 ≤ w i) (b : Finset ι) (hb : 0 < mass b w)
    (G : Finset (Finset ι)) (D : Finset ι) (τ : ℝ)
    (partition : ∀ f : ι → ℝ, ∑ i ∈ s, f i = (∑ g ∈ G, ∑ i ∈ g, f i) + ∑ i ∈ D, f i)
    (small : ∀ i ∈ D, |z i-fit b w z| ≤ τ)
    (pos : ∀ g ∈ G, 0 < mass g w)
    (dyadic : ∀ g ∈ G, ∃ u, (∀ i ∈ g, u ≤ z i-fit b w z ∧ z i-fit b w z ≤ 2*u) ∨
      (∀ i ∈ g, u ≤ fit b w z-z i ∧ fit b w z-z i ≤ 2*u)) :
    let T := ∑ g ∈ G, mass g w * |K w z g b|
    let L := loss s w z (fit b w z)
    L ≤ 9/8*T + mass s w * τ^2 ∧
      T ≤ L + √(L * mass s w * loss b w z (fit b w z) / mass b w) := by
  intro T L
  let c := fit b w z
  let a := fun g => mass g w * |fit g w z-c|
  let V := loss b w z c / mass b w
  have lp (g : Finset ι) : 0 ≤ loss g w z c := sum_nonneg
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have vp : 0 ≤ V := div_nonneg (lp b) hb.le
  have hs : mass s w = (∑ g ∈ G, mass g w) + mass D w := partition w
  have hv : L = (∑ g ∈ G, loss g w z c) + loss D w z c := partition _
  have vs : (∑ g ∈ G, loss g w z c) ≤ L := by rw [hv]; exact le_add_of_nonneg_right (lp D)
  have ms : (∑ g ∈ G, mass g w) ≤ mass s w := by
    rw [hs]; exact le_add_of_nonneg_right (sum_nonneg (fun i _ => hw i))
  have hm : 0 ≤ mass D w := sum_nonneg (fun i _ => hw i)
  have mm : 0 ≤ ∑ g ∈ G, mass g w := sum_nonneg (fun g hg => (pos g hg).le)
  constructor
  · rw [hv]
    apply add_le_add
    · unfold T
      rw [mul_sum]
      refine sum_le_sum (fun g hg => ?_)
      obtain ⟨u,hu⟩ := dyadic g hg
      exact (group_est g w z hw (pos g hg) b hb u hu).1
    · apply le_trans _ (mul_le_mul_of_nonneg_right
        (show mass D w ≤ mass s w by rw [hs]; exact le_add_of_nonneg_left mm) (sq_nonneg τ))
      unfold loss mass
      rw [sum_mul]
      refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i))
      simpa [c] using pow_le_pow_left₀ (abs_nonneg _) (small i hi) 2
  have cs : (∑ g ∈ G, a g)^2 ≤ (∑ g ∈ G, loss g w z c) * ∑ g ∈ G, mass g w := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul G (fun g _ => lp g) (fun g hg => (pos g hg).le)
    intro g hg
    have x := rho_lower g w z (fun i _ => hw i) (pos g hg) c
    have j := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) x 2) (pos g hg).le).trans
      (square_lower g w z (fun i _ => hw i) (pos g hg) c)
    unfold a
    exact (show (mass g w * |fit g w z-c|)^2 =
      (mass g w*|fit g w z-c|^2)*mass g w by ring).le.trans
      (mul_le_mul_of_nonneg_right j (pos g hg).le)
  have hcs := cs.trans (mul_le_mul vs ms mm (lp s))
  calc
    T ≤ (∑ g ∈ G, loss g w z c) + (∑ g ∈ G, a g) * √V := by
      rw [sum_mul,← sum_add_distrib]
      refine sum_le_sum (fun g hg => ?_)
      obtain ⟨u,hu⟩ := dyadic g hg
      exact (group_est g w z hw (pos g hg) b hb u hu).2
    _ ≤ _ := by
      apply add_le_add vs
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,Real.sq_sqrt vp]
      apply (mul_le_mul_of_nonneg_right hcs vp).trans
      unfold V c
      rw [← mul_div_assoc]
#print axioms groups


open OrbReverse30
def blocks (t : ℝ) := s.toList.map (fun i =>
  tile (√(w i)) (√(w i)*(z i-t)) (Real.sqrt_nonneg _))

theorem actual (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < mass s w) (t : ℝ) :
    P (blocks s w z t) - N (blocks s w z t) = mass s w * (fit s w z - t) ∧
    P (blocks s w z t) + N (blocks s w z t) = mass s w * rho s w z t := by
  have hp : P (blocks s w z t) = p s w z t := by
    unfold P blocks
    rw [List.map_map,Finset.sum_map_toList]
    rfl
  have hn : N (blocks s w z t) = n s w z t := by
    unfold N blocks
    rw [List.map_map,Finset.sum_map_toList]
    rfl
  rw [hp,hn]
  exact moments s w z hw hm t

theorem comparison (a b : Finset ι) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 < mass a w) (hb : 0 < mass b w) :
    let t := (fit a w z + fit b w z)/2
    let W := OrbReverse30.prod (blocks a w z t)
    let Z := OrbReverse30.prod (blocks b w z t)
    ((W * Z).coeff 4 - (Z * W).coeff 4).imI / (√3*mass a w*mass b w) = K w z a b := by
  intro t W Z
  have hs := actual a w z (fun i _ => hw i) ha t
  have ht := actual b w z (fun i _ => hw i) hb t
  exact midpoint _ _ _ _ _ _ _ _ ha hb hs.1 ht.1 hs.2 ht.2
#print axioms actual
#print axioms comparison

#print axioms moments
#print axioms rho_lower
#print axioms square_lower
#print axioms shift_upper
#print axioms kj
#print axioms group_squares

theorem singleton_K (i j : ι) (hi : 0 < w i) (hj : 0 < w j) :
    |K w z {i} {j}| = (z i-z j)^2 := by
  have f (k : ι) (hk : 0 < w k) : fit {k} w z = z k := by
    simp [fit,mass,hk.ne']
  have r (k : ι) (hk : 0 < w k) (t : ℝ) : rho {k} w z t = |z k-t| := by
    simp [rho,mass,hk.ne']
  unfold K
  rw [f i hi,f j hj,r i hi,r j hj]
  rw [show z i-(z i+z j)/2 = (z i-z j)/2 by ring,
      show z j-(z i+z j)/2 = -((z i-z j)/2) by ring,
      abs_neg, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ |z i-z j|/2+|z i-z j|/2)]
  rw [show |z i-z j|/2+|z i-z j|/2 = |z i-z j| by ring,← pow_two,sq_abs]

theorem sign_K (a b : Finset ι) (hw : ∀ i, 0 ≤ w i)
    (ha : 0 < mass a w) (hb : 0 < mass b w) :
    (0 < K w z a b ↔ fit b w z < fit a w z) ∧
    (K w z a b < 0 ↔ fit a w z < fit b w z) := by
  let x := fit a w z
  let y := fit b w z
  let t := (x+y)/2
  let m := rho a w z t + rho b w z t
  have h : |x-y| ≤ m := by
    have h1 := abs_sub_le x t y
    rw [abs_sub_comm t y] at h1
    exact h1.trans (add_le_add (rho_lower a w z (fun i _ => hw i) ha t)
      (rho_lower b w z (fun i _ => hw i) hb t))
  change (0 < (x-y)*m ↔ y < x) ∧ ((x-y)*m < 0 ↔ x < y)
  rcases lt_trichotomy x y with h1|h1|h1
  · have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr h1) ((abs_pos.mpr (sub_ne_zero.mpr h1.ne)).trans_le h)
    exact ⟨iff_of_false (not_lt.mpr hneg.le) (not_lt.mpr h1.le),iff_of_true hneg h1⟩
  · simp [h1]
  · have hpos := mul_pos (sub_pos.mpr h1) ((abs_pos.mpr (sub_ne_zero.mpr h1.ne')).trans_le h)
    exact ⟨iff_of_true hpos h1,iff_of_false (not_lt.mpr hpos.le) (not_lt.mpr h1.le)⟩

#print axioms singleton_K
#print axioms sign_K
end OrbWeights30
