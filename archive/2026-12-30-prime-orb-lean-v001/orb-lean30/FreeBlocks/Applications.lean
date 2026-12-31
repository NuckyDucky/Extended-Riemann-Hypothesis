import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace OrbJoint
open Finset Filter
open scoped Classical Topology
set_option maxHeartbeats 1150000

def logistic (t : ℝ) := 1/(1+Real.exp (-t))
def uniform (u t : ℝ) := min 1 (max 0 (1/2+t/(2*u)))
def F (q u t : ℝ) := q * logistic t + (1-q)*uniform u t
def mid {M : ℕ} (i : Fin M) : ℝ := ((i.val:ℝ)+1/2)/M

theorem logStrict : StrictMono logistic := by
  intro x y h
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (by linarith : -y < -x)) _)

theorem monotone {u q : ℝ} (hu : 0 < u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Monotone (F q u) := by
  intro x y h
  exact add_le_add (mul_le_mul_of_nonneg_left (logStrict.monotone h) hq)
    (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (max_le_max le_rfl (add_le_add_right
        (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*u)) _))) (by linarith))

theorem bounds {u q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    0 ≤ F q u t ∧ F q u t ≤ 1 := by
  have h : 0 ≤ 1-q := by linarith
  have hlo : 0 ≤ uniform u t := le_min zero_le_one (le_max_left _ _)
  have hhi : uniform u t ≤ 1 := min_le_left _ _
  have he : logistic t ≤ 1 := div_le_self zero_le_one (by linarith [Real.exp_pos (-t)])
  exact ⟨add_nonneg (mul_nonneg hq (by unfold logistic; positivity)) (mul_nonneg h hlo),
    (add_le_add (mul_le_mul_of_nonneg_left he hq)
      (mul_le_mul_of_nonneg_left hhi h)).trans_eq (by ring)⟩

/-- One unit of rounding loss on either side, independent of the mixture. -/
theorem hit_count {M : ℕ} (hM : 0 < M) (t : Fin M → ℝ) (f : ℝ → ℝ)
    (hf : Monotone f) (ht : ∀ i, f (t i) = mid i)
    {a b : ℝ} (ha : 0 ≤ f a) (hb : f b ≤ 1) :
    (M:ℝ)*(f b-f a) ≤ ((univ.filter (fun i => a ≤ t i ∧ t i ≤ b)).card:ℝ)+2 := by
  let X := univ.filter fun i => t i < a
  let Y := univ.filter fun i => b < t i
  let Z := univ.filter fun i => a ≤ t i ∧ t i ≤ b
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hx : (X.card:ℝ) ≤ M*f a+1 := by
    have h : X.card ≤ (range (⌊(M:ℝ)*f a⌋₊+1)).card := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i hi
      have g := hf (mem_filter.mp hi).2.le
      rw [ht,mid,div_le_iff₀ hm] at g
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by nlinarith)))
    rw [card_range] at h
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _)
  have hy : (Y.card:ℝ) ≤ M*(1-f b)+1 := by
    have h : Y.card ≤ (range (⌊(M:ℝ)*(1-f b)⌋₊+1)).card := by
      apply card_le_card_of_injOn (fun i : Fin M => M-1-i.val)
      · intro i hi
        have g := hf (mem_filter.mp hi).2.le
        rw [ht,mid,le_div_iff₀ hm] at g
        refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
        rw [Nat.cast_sub (by omega : i.val ≤ M-1),Nat.cast_sub hM,Nat.cast_one]
        nlinarith
      · intro i _ j _ h
        exact Fin.ext (by dsimp at h; omega)
    rw [card_range] at h
    have : 0 ≤ 1-f b := by linarith
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _)
  have h : M ≤ X.card + Y.card + Z.card := by
    have sub : (univ : Finset (Fin M)) ⊆ X ∪ Y ∪ Z := by
      intro i _
      simp only [X,Y,Z,mem_union,mem_filter,mem_univ,true_and]
      rcases lt_or_ge (t i) a with e|e
      · exact Or.inl (Or.inl e)
      rcases lt_or_ge b (t i) with g|g
      · exact Or.inl (Or.inr g)
      exact Or.inr ⟨e,g⟩
    simpa using (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hh : (M:ℝ) ≤ X.card + (Y.card:ℝ) + Z.card := by exact_mod_cast h
  change _ ≤ (Z.card:ℝ)+2
  linarith

theorem center {u q : ℝ} (hu : 1 ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q*u ≤ 8*u^2*(F q u (1/u) - F q u 0) := by
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-(1/u)) ≤ 1-1/u/2 := by
    rw [Real.exp_neg,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < 1/u+1)]
    have h : 1/u ≤ 1 := div_le_self zero_le_one hu
    nlinarith [show 0 ≤ 1/u by positivity]
  have hl : 1/2+1/u/8 ≤ logistic (1/u) := by
    rw [logistic,le_div_iff₀ (by positivity : 0 < 1+Real.exp (-(1/u)))]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/u),sq_nonneg (1/u)]
  have hx : uniform u 0 ≤ uniform u (1/u) := by
    unfold uniform; gcongr; positivity
  have z : logistic 0 = 1/2 := by norm_num [logistic]
  have H : q*(1/u/8) ≤ F q u (1/u) - F q u 0 := by
    unfold F
    rw [z]
    nlinarith [mul_le_mul_of_nonneg_left hl hq,
      mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-q)]
  calc
    q*u = 8*u^2*(q*(1/u/8)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)

#print axioms hit_count
#print axioms center


def u (k : ℕ) := (Real.sqrt 2)^k
theorem up (k : ℕ) : 1 ≤ u k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ Real.sqrt 2)
theorem up0 (k : ℕ) : 0 < u k := one_pos.trans_le (up k)
theorem sq_u (k : ℕ) : (u k)^2 = ((2^k : ℕ):ℝ) := by
  rw [u,← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_cast

theorem tends : Tendsto u atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_sqrt_two)

theorem tail (n : ℕ) : Summable fun k : ℕ => (k:ℝ)^n / u k := by
  have h : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
  simpa only [u,inv_pow,div_eq_mul_inv] using summable_pow_mul_geometric_of_norm_lt_one n h

theorem fixed {a b : ℝ} (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      2 < ((2^k : ℕ):ℝ)*(F q (u k) b - F q (u k) a) := by
  have hp := sub_pos.mpr (logStrict hab)
  have hg := sub_pos.mpr hab
  filter_upwards [tends.eventually (eventually_gt_atTop (2/(logistic b-logistic a))),
    tends.eventually (eventually_gt_atTop (4/(b-a))),
    tends.eventually (eventually_ge_atTop (-a)),tends.eventually (eventually_ge_atTop b)]
    with k h1 h2 ha hb q hq hq'
  have pu := up0 k
  rw [← sq_u]
  have e (x : ℝ) (hx : a ≤ x) (hy : x ≤ b) : uniform (u k) x = 1/2+x/(2*u k) := by
    have lo : -1/2 ≤ x/(2*u k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hi : x/(2*u k) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [uniform,max_eq_right (by linarith : 0 ≤ 1/2+x/(2*u k)),min_eq_right (by linarith)]
  unfold F
  rw [e a le_rfl hab.le,e b hab.le le_rfl]
  have H : 2 < (u k)^2*(logistic b-logistic a) :=
    (div_lt_iff₀ hp).mp (h1.trans_le (by nlinarith [up k]))
  have G : 2 < (u k)^2*(b/(2*u k)-a/(2*u k)) := by
    rw [show (u k)^2*(b/(2*u k)-a/(2*u k)) = u k*(b-a)/2 by field_simp <;> ring]
    linarith [(div_lt_iff₀ hg).mp h2]
  have U := lt_min H G
  have V := mul_le_mul_of_nonneg_left (min_le_left ((u k)^2*(logistic b-logistic a))
    ((u k)^2*(b/(2*u k)-a/(2*u k)))) hq
  have W := mul_le_mul_of_nonneg_left (min_le_right ((u k)^2*(logistic b-logistic a))
    ((u k)^2*(b/(2*u k)-a/(2*u k)))) (sub_nonneg.mpr hq')
  linarith only [V,W,U]

abbrev Slot := Σ k : ℕ, Fin (2^k)
def N (j : Slot) := ((2^j.1 : ℕ):ℝ) + j.2.val
structure Data where
  q : ℕ → ℝ
  qlo : ∀ k, 0 ≤ q k
  qhi : ∀ k, q k ≤ 1
  t : Slot → ℝ
  quant : ∀ k (i : Fin (2^k)), F (q k) (u k) (t ⟨k,i⟩) = mid i
  primes : Slot → Finset ℕ
  read : Slot → Finset ℕ → ℂ
  W : Slot → Finset ℕ → ℝ
  E : Slot → Finset ℕ → ℝ
  wn : ∀ j J, 0 ≤ W j J
  en : ∀ j J, 0 ≤ E j J
  ε : Slot → ℝ
  ep : ∀ j, 0 ≤ ε j

namespace Data
variable (D : Data)
def c (j : Slot) := ‖D.read j (D.primes j)‖
def b (j : Slot) := Real.sqrt (1/4 + D.t j ^ 2)
def den (j : Slot) := Real.sqrt (N j) * D.b j
def bill (j : Slot) := D.c j/D.den j + D.c j ^ 2/(D.b j ^ 2 * Real.sqrt (N j))
def good (j : Slot) (J : Finset ℕ) :=
  J ⊆ D.primes j ∧ ‖D.read j (D.primes j) - D.read j J‖ ≤ D.ε j

def simultaneous :=
  ∃ J : Slot → Finset ℕ, (∀ j, D.good j (J j)) ∧
    Summable (fun j => D.W j (J j)) ∧ Summable (fun j => D.E j (J j))

theorem sample {a b : ℝ} (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, ∃ i : Fin (2^k), a ≤ D.t ⟨k,i⟩ ∧ D.t ⟨k,i⟩ ≤ b := by
  filter_upwards [fixed hab] with k hk
  have h := hit_count (by positivity : 0 < 2^k) (fun i => D.t ⟨k,i⟩) _
    (monotone (up0 k) (D.qlo k) (D.qhi k)) (D.quant k)
    (bounds (D.qlo k) (D.qhi k) a).1 (bounds (D.qlo k) (D.qhi k) b).2
  have h' := (hk _ (D.qlo k) (D.qhi k)).trans_le h
  by_contra! bad
  have emp : (univ.filter (fun i : Fin (2^k) => a ≤ D.t ⟨k,i⟩ ∧ D.t ⟨k,i⟩ ≤ b)) = ∅ := by
    ext i
    simpa using bad i
  rw [emp,card_empty,Nat.cast_zero] at h'
  linarith

theorem central (k : ℕ) :
    D.q k * u k ≤ 8*(((univ.filter (fun i : Fin (2^k) =>
      0 ≤ D.t ⟨k,i⟩ ∧ D.t ⟨k,i⟩ ≤ 1/u k)).card:ℝ)+2) := by
  have H := center (up k) (D.qlo k) (D.qhi k)
  rw [sq_u,mul_assoc] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (hit_count (by positivity : 0 < 2^k) (fun i => D.t ⟨k,i⟩) _
      (monotone (up0 k) (D.qlo k) (D.qhi k)) (D.quant k)
      (bounds (D.qlo k) (D.qhi k) 0).1 (bounds (D.qlo k) (D.qhi k) (1/u k)).2)
    (by norm_num))

theorem central_den (k : ℕ) (i : Fin (2^k)) (h : 0 ≤ D.t ⟨k,i⟩ ∧ D.t ⟨k,i⟩ ≤ 1/u k) :
    D.den ⟨k,i⟩ ≤ 4*u k := by
  have h' := h.2.trans (div_le_self zero_le_one (up k))
  have pu := up0 k
  have hN : Real.sqrt (N ⟨k,i⟩) ≤ 2*u k := by
    rw [Real.sqrt_le_iff]
    have hi : (i.val:ℝ) < ((2^k:ℕ):ℝ) := by exact_mod_cast i.isLt
    simp only [N]
    exact ⟨by positivity, by nlinarith [sq_u k, Nat.cast_nonneg (α:=ℝ) i.val]⟩
  have hB : D.b ⟨k,i⟩ ≤ 2 := by
    rw [b,Real.sqrt_le_iff]; constructor <;> nlinarith [h.1]
  exact (mul_le_mul hN hB (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms sample
#print axioms central


def block (a : Slot → ℝ) (k : ℕ) := ∑ i : Fin (2^k), a ⟨k,i⟩

theorem series {a : Slot → ℝ} (ha : ∀ j, 0 ≤ a j) :
    Summable a ↔ Summable (block a) := by
  rw [summable_sigma_of_nonneg ha]
  simp only [tsum_fintype]
  exact and_iff_right (fun x => (hasSum_fintype _).summable)

/-- These are per-window analytic and local construction inputs. The lower estimate
    applies to every admissible subset. No summability or counting is assumed. -/
structure Inputs (CL : Prop) (C : ℝ) : Prop where
  positive : 0 < C
  transfer : ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k), ∀ J, D.good ⟨k,i⟩ J →
    D.c ⟨k,i⟩ - D.ε ⟨k,i⟩ ≤ C * D.den ⟨k,i⟩ * D.W ⟨k,i⟩ J
  central_signal : CL → ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k),
    0 ≤ D.t ⟨k,i⟩ → D.t ⟨k,i⟩ ≤ 1/u k → 1 ≤ C*(D.c ⟨k,i⟩ - D.ε ⟨k,i⟩)
  peak : ¬ CL → ∃ a b : ℝ, a < b ∧ ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k),
    a ≤ D.t ⟨k,i⟩ → D.t ⟨k,i⟩ ≤ b → C * D.den ⟨k,i⟩ ≤ D.c ⟨k,i⟩ - D.ε ⟨k,i⟩
  build : CL → ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k), ∃ J, D.good ⟨k,i⟩ J ∧
    D.W ⟨k,i⟩ J + D.E ⟨k,i⟩ J ≤ C * D.bill ⟨k,i⟩
  profile : CL → ∀ᶠ k : ℕ in atTop, block D.bill k ≤ C*(D.q k + (k:ℝ)^2/u k)

variable {C : ℝ} {CL : Prop}
theorem den_pos (j : Slot) : 0 < D.den j := by
  unfold den N b
  positivity

theorem necessity (h : D.Inputs CL C) (hJ : D.simultaneous) : CL ∧ Summable D.q := by
  obtain ⟨J,hg,sw,_⟩ := hJ
  let W := fun j => D.W j (J j)
  have hW (j) : 0 ≤ W j := D.wn _ _
  have sw' := (series hW).mp sw
  have cp := h.positive
  have cl : CL := by
    by_contra fail
    obtain ⟨a,b,hab,hpeak⟩ := h.peak fail
    obtain ⟨k,⟨⟨⟨i,hi⟩,hp⟩,ht⟩,hl⟩ :=
      ((((D.sample hab).and hpeak).and h.transfer).and
        (sw'.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
    have e := (hp i hi.1 hi.2).trans (ht i _ (hg _))
    have h1 : 1 ≤ W ⟨k,i⟩ := by
      apply le_of_mul_le_mul_left _ (mul_pos cp (D.den_pos ⟨k,i⟩))
      rw [mul_one]
      exact e
    exact hl.not_ge (h1.trans (single_le_sum (f:=fun j => W ⟨k,j⟩)
      (fun j _ => hW _) (mem_univ i)))
  refine ⟨cl,?_⟩
  have freq : Summable fun k : ℕ => 1/u k := by simpa using tail 0
  refine Summable.of_norm_bounded_eventually_nat
    ((sw'.mul_left (32*C^2)).add (freq.mul_left 16)) ?_
  filter_upwards [h.central_signal cl,h.transfer] with k hs ht
  let X := univ.filter fun i : Fin (2^k) => 0 ≤ D.t ⟨k,i⟩ ∧ D.t ⟨k,i⟩ ≤ 1/u k
  have hu := up0 k
  have bound : (X.card:ℝ) ≤ (4*C^2*u k)*block W k := by
    calc
      _ = ∑ _i ∈ X, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ X, (4*C^2*u k)*W ⟨k,i⟩ := by
        refine sum_le_sum fun i hi => ?_
        have hh := (mem_filter.mp hi).2
        have H := (hs i hh.1 hh.2).trans (mul_le_mul_of_nonneg_left (ht i _ (hg _)) cp.le)
        refine H.trans ?_
        have G := mul_le_mul_of_nonneg_right (D.central_den k i hh)
          (mul_nonneg (sq_nonneg C) (hW ⟨k,i⟩))
        change C*(C*D.den ⟨k,i⟩*W ⟨k,i⟩) ≤ _
        linarith
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hW _)) (by positivity)
  have H : D.q k * u k ≤ 8*((X.card:ℝ)+2) := D.central k
  rw [Real.norm_eq_abs,abs_of_nonneg (D.qlo k)]
  change D.q k ≤ 32*C^2*block W k + 16*(1/u k)
  apply le_of_mul_le_mul_right _ hu
  rw [add_mul,mul_assoc (16:ℝ),div_mul_cancel₀ _ hu.ne']
  linarith

theorem sufficiency (h : D.Inputs CL C) (cl : CL) (sq : Summable D.q) :
    D.simultaneous := by
  have cp := h.positive
  obtain ⟨k₀,hk⟩ := eventually_atTop.mp (h.build cl)
  have chooseJ (j : Slot) : ∃ J, D.good j J ∧
      (k₀ ≤ j.1 → D.W j J + D.E j J ≤ C*D.bill j) := by
    obtain ⟨k,i⟩ := j
    by_cases late : k₀ ≤ k
    · obtain ⟨J,hg,hw⟩ := hk k late i
      exact ⟨J,hg,fun _ => hw⟩
    · exact ⟨D.primes _, ⟨Subset.rfl,by simpa using D.ep ⟨k,i⟩⟩,fun a => (late a).elim⟩
  choose J good cheap using chooseJ
  let cost := fun j => D.W j (J j) + D.E j (J j)
  have nn (j) : 0 ≤ cost j := add_nonneg (D.wn _ _) (D.en _ _)
  have summ : Summable cost := by
    apply (series nn).mpr
    refine Summable.of_norm_bounded_eventually_nat (((sq.add (tail 2)).mul_left C).mul_left C) ?_
    filter_upwards [h.profile cl,eventually_ge_atTop k₀] with k hp late
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold block; exact sum_nonneg fun _ _ => nn _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp cp.le)
    unfold block
    rw [mul_sum]
    exact sum_le_sum fun i _ => cheap ⟨k,i⟩ late
  exact ⟨J,good,Summable.of_nonneg_of_le (fun _ => D.wn _ _)
    (fun _ => le_add_of_nonneg_right (D.en _ _)) summ,
    Summable.of_nonneg_of_le (fun _ => D.en _ _) (fun _ => le_add_of_nonneg_left (D.wn _ _)) summ⟩

theorem joint_series (h : D.Inputs CL C) : D.simultaneous ↔ CL ∧ Summable D.q :=
  ⟨D.necessity h,fun ⟨cl,s⟩ => D.sufficiency h cl s⟩

#print axioms necessity
#print axioms sufficiency
#print axioms joint_series
end Data
end OrbJoint
end


noncomputable section
namespace OrbJoint
open Finset Filter
open scoped Classical
set_option maxHeartbeats 1200000

theorem harmonic (k : ℕ) : ∑ i ∈ range (2^k), 1/((i:ℝ)+1) ≤ k+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,mul_two,sum_range_add]
    have h : (∑ i ∈ range (2^k), 1/(((2^k+i:ℕ):ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _i ∈ range (2^k), 1/((2^k:ℕ):ℝ) := by
          refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
          push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
        _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    push_cast at *
    linarith

theorem geo (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
  have hp : 0 ≤ (1/2:ℝ)^n := by positivity
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, div_neg, div_div_eq_mul_div]
  linarith

theorem tail_logistic (k : ℕ) (hk : 16 ≤ u k) :
    logistic (-(u k)) < 1/(2*((2^k:ℕ):ℝ)) := by
  have hu := up0 k
  have h := Real.pow_div_factorial_le_exp (u k) hu.le 3
  norm_num [Nat.factorial] at h
  rw [logistic,neg_neg,← sq_u]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (u k))])

theorem reflect (x : ℝ) : logistic (-x) = 1 - logistic x := by
  rw [logistic,logistic,neg_neg,Real.exp_neg]; field_simp; ring

namespace Data
variable (D : Data)
theorem quantile_bound (k : ℕ) (hk : 16 ≤ u k) (i : Fin (2^k)) :
    |D.t ⟨k,i⟩| < u k := by
  let x := D.t ⟨k,i⟩
  have m := monotone (up0 k) (D.qlo k) (D.qhi k)
  have hu := up0 k
  have lo : uniform (u k) (-(u k)) = 0 := by
    rw [uniform,show (-(u k))/(2*u k) = -(1/2) by field_simp]; norm_num
  have hi : uniform (u k) (u k) = 1 := by
    rw [uniform,show (u k)/(2*u k) = 1/2 by field_simp]; norm_num
  let M := ((2^k:ℕ):ℝ)
  have hp : 0 < M := by unfold M; positivity
  have non : 0 ≤ logistic (-(u k)) := by unfold logistic; positivity
  have g : D.q k * logistic (-(u k)) < 1/(2*M) :=
    (mul_le_of_le_one_left non (D.qhi k)).trans_lt (tail_logistic k hk)
  have h1 : 1/(2*M) ≤ mid i := by
    rw [mid, div_le_div_iff₀ (by positivity : 0 < 2*M) hp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hp.le]
  have h2 : mid i ≤ 1-1/(2*M) := by
    have e : (i.val:ℝ)+1 ≤ M := by unfold M; exact_mod_cast i.isLt
    change ((i.val:ℝ)+1/2)/M ≤ _
    field_simp
    linarith
  rw [abs_lt]
  constructor
  · by_contra! h
    have j := m h
    rw [D.quant,F,lo] at j
    change _ ≤ D.q k * logistic (-(u k)) + _ at j
    linarith
  · by_contra! h
    have j := m h
    rw [D.quant,F,hi] at j
    rw [reflect] at g
    linarith

def bin (k j : ℕ) := univ.filter fun i : Fin (2^k) => ⌊|D.t ⟨k,i⟩|⌋₊ = j

/-- It is sufficient to pay a geometric and a harmonic majorant in each
    frequency bin. The extra factor k occurs only in the uniform part. -/
theorem aggregate {k : ℕ} (hk : 16 ≤ u k) (kp : 1 ≤ k) {C : ℝ} (cp : 0 ≤ C)
    (bins : ∀ j < 2^k, ∑ i ∈ D.bin k j, D.bill ⟨k,i⟩ ≤
      C*(D.q k*(1/2:ℝ)^j + (((k:ℝ)+1)/u k)*(1/(j+1:ℝ)))) :
    block D.bill k ≤ (4*C)*(D.q k + (k:ℝ)^2/u k) := by
  have hu := up0 k
  have ih : ∀ i ∈ (univ : Finset (Fin (2^k))), ⌊|D.t ⟨k,i⟩|⌋₊ ∈ range (2^k) := by
    intro i _
    rw [mem_range,Nat.floor_lt (by positivity)]
    exact (D.quantile_bound k hk i).trans_le (by rw [← sq_u]; nlinarith)
  calc
    _ = ∑ j ∈ range (2^k), ∑ i ∈ D.bin k j, D.bill ⟨k,i⟩ :=
      (sum_fiberwise_of_maps_to ih (fun i => D.bill ⟨k,i⟩)).symm
    _ ≤ _ := by
      refine (sum_le_sum (s:=range (2^k)) fun i hi => bins i (mem_range.mp hi)).trans ?_
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      have b := add_le_add (mul_le_mul_of_nonneg_left (geo (2^k)) (D.qlo k))
        (mul_le_mul_of_nonneg_left (harmonic k) (by positivity : 0 ≤ ((k:ℝ)+1)/u k))
      refine (mul_le_mul_of_nonneg_left b cp).trans ?_
      have p : (1:ℝ) ≤ k := by exact_mod_cast kp
      have f : ((k:ℝ)+1)/u k*(k+1) ≤ 4*((k:ℝ)^2/u k) := by
        field_simp
        nlinarith
      rw [mul_comm (4:ℝ) C,mul_assoc C]
      exact mul_le_mul_of_nonneg_left (by linarith [D.qlo k]) cp

#print axioms quantile_bound
#print axioms aggregate
end Data
end OrbJoint
end


/-! Finite forms of the two-price estimates. Complex observation, real
amplitudes, arbitrary strictly ordered log sites. Independent of any
asymptotic assertion about primes or zeros. -/
noncomputable section
namespace GrandRH.JointPrice
open Finset Filter Topology

def kernel (s x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  x i * x j * Real.exp (-|s i - s j|)

def energy (s x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, kernel s x i j

/-- Prefix just before the next site, with an anchor at its log address. -/
def past (s x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x i * Real.exp (s i - s n)

def gap (s : ℕ → ℝ) (n : ℕ) : ℝ := Real.exp (s n - s (n+1))

theorem step (s x : ℕ → ℝ) (n : ℕ) :
    past s x (n+1) = gap s n * (past s x n + x n) := by
  unfold past gap
  rw [sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [mul_left_comm, ← Real.exp_add, show s n - s (n+1) + (s i - s n) =
      s i - s (n+1) by ring]
  · ring

theorem symmetry (s x : ℕ → ℝ) (i j : ℕ) : kernel s x i j = kernel s x j i := by
  unfold kernel
  rw [abs_sub_comm, mul_comm (x i)]

theorem grow {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    energy s x (n+1) = energy s x n + (past s x n + x n)^2 - (past s x n)^2 := by
  have h : (∑ i ∈ range n, kernel s x i n) = past s x n * x n := by
    unfold past
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold kernel
    rw [abs_of_neg (sub_neg.mpr (hs (mem_range.mp hi))), neg_neg]
    ring
  have h' : (∑ i ∈ range n, kernel s x n i) = past s x n * x n :=
    (sum_congr rfl fun i _ => symmetry s x n i).trans h
  have d : kernel s x n n = x n ^ 2 := by simp [kernel, sq]
  unfold energy
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, h, h', d]
  ring

/-- Include the exact terminal tail even when the integer sign sum is zero. -/
theorem diag {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    energy s x n =
      (∑ i ∈ range n, (1-(gap s i)^2)*(past s x i+x i)^2) + (past s x n)^2 := by
  induction n with
  | zero => simp [energy, past]
  | succ n ih =>
    rw [grow hs, ih, sum_range_succ, step]
    ring

theorem expandRead (s x : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range n, v i * (x i : ℂ)) =
      (∑ i ∈ range n, (v i - gap s i * v (i+1)) * ((past s x i : ℂ) + x i)) +
        v n * (past s x n : ℂ) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, step]
    push_cast
    ring

theorem gap_pos {s : ℕ → ℝ} (hs : StrictMono s) (i : ℕ) :
    0 < 1 - (gap s i)^2 := by
  have p : 0 < gap s i := Real.exp_pos _
  have h : gap s i < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr (hs (Nat.lt_succ_self i)))
  nlinarith

def dual (s : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, ‖v i - gap s i * v (i+1)‖^2 / (1-(gap s i)^2)) + ‖v n‖^2

theorem pair_bound {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have h : (2*x*y)^2 ≤ (a*d+b*c)^2 := by
    have h₁ := mul_le_mul hx hy (sq_nonneg y) (mul_nonneg ha hb)
    nlinarith [sq_nonneg (a*d-b*c)]
  have h₂ : 2*x*y ≤ a*d+b*c := by
    have h₃ : 0 ≤ a*d+b*c := by positivity
    by_contra! h₄
    nlinarith
  nlinarith

/-- No spacing estimates or unproved positivity hypotheses are needed. -/
theorem finite_dual {s : ℕ → ℝ} (hs : StrictMono s)
    (x : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, v i * (x i : ℂ)‖^2 ≤ energy s x n * dual s v n := by
  rw [expandRead, diag hs, dual]
  let a := fun i => (1-(gap s i)^2)*(past s x i + x i)^2
  let b := fun i => ‖v i - gap s i * v (i+1)‖^2 / (1-(gap s i)^2)
  let u := fun i => (v i - gap s i * v (i+1)) * ((past s x i : ℂ) + x i)
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (gap_pos hs i).le (sq_nonneg _)
  have hb (i : ℕ) : 0 ≤ b i := div_nonneg (sq_nonneg _) (gap_pos hs i).le
  have hu (i : ℕ) : ‖u i‖^2 ≤ a i * b i := by
    have hi := gap_pos hs i
    unfold u a b
    rw [norm_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    apply le_of_eq
    field_simp
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
    (f:=a) (g:=b) (r:=fun i => ‖u i‖) (fun i _ => ha i) (fun i _ => hb i) (fun i _ => hu i)
  have ht : ‖v n * (past s x n : ℂ)‖^2 ≤ (past s x n)^2 * ‖v n‖^2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have h₁ := norm_add_le (∑ i ∈ range n, u i) (v n * (past s x n : ℂ))
  have h₂ := norm_sum_le (range n) u
  exact (pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (add_le_add_left h₂ _)) 2).trans
    (pair_bound (sum_nonneg fun i _ => ha i) (sum_nonneg fun i _ => hb i)
      (sq_nonneg _) (sq_nonneg _) h ht)

theorem cutoff {d full inside : ℂ} {c W L e E A : ℝ}
    (hc : c ≤ ‖d‖) (h₀ : 0 ≤ c) (herr : ‖d-full‖ ≤ e)
    (htail : ‖full-inside‖ ≤ W*L) (hpaid : e+W*L ≤ 3*c/4)
    (hdual : ‖inside‖^2 ≤ E*A) : c^2 ≤ 16*E*A := by
  have hb := norm_sub_norm_le d full
  have hi := norm_sub_norm_le full inside
  have h : c/4 ≤ ‖inside‖ := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ c/4) h 2]

/-- At least half the central hits have small individual bill. -/
theorem half {ι : Type*} (s : Finset ι) (w : ι → ℝ) (B : ℝ) (hp : 0 < B)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ B) :
    s.card ≤ 2 * (s.filter fun i => (s.card : ℝ) * w i ≤ 2*B).card := by
  let t := s.filter fun i => ¬ (s.card : ℝ) * w i ≤ 2*B
  have h₁ : (t.card:ℝ) * (2*B) ≤ (s.card:ℝ) * B := by
    calc
      _ = ∑ _i ∈ t, 2*B := by simp
      _ ≤ ∑ i ∈ t, (s.card:ℝ)*w i :=
        sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ s, (s.card:ℝ)*w i := sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun i _ _ => mul_nonneg (by positivity) (hw i))
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h₂ : 2*t.card ≤ s.card := by
    have h₃ : ((2:ℝ) * t.card) * B ≤ s.card * B := by linarith
    exact_mod_cast (le_of_mul_le_mul_right h₃ hp)
  have h₄ := card_filter_add_card_filter_not (s:=s) (fun i => (s.card:ℝ) * w i ≤ 2*B)
  unfold t at h₂
  omega

#print axioms step
#print axioms symmetry
#print axioms grow
#print axioms diag
#print axioms expandRead
#print axioms gap_pos
#print axioms pair_bound
#print axioms finite_dual
#print axioms cutoff
#print axioms half
end GrandRH.JointPrice
end

noncomputable section
namespace OrbFree
open GrandRH.JointPrice Finset
set_option maxHeartbeats 900000

def tone (t y : ℝ) := Complex.exp (Complex.I * ((-t*y : ℝ) : ℂ))

@[simp] theorem unit (t y : ℝ) : ‖tone t y‖ = 1 := by
  simp [tone,Complex.norm_exp]

theorem chord (t x y : ℝ) (h : x ≤ y) :
    ‖tone t x - tone t y‖ ≤ |t| * (y-x) := by
  have e : tone t x - tone t y =
      (Complex.exp (Complex.I * ((t*(y-x) : ℝ) : ℂ)) - 1) * tone t y := by
    unfold tone
    rw [sub_mul,one_mul,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e,norm_mul,unit,mul_one]
  simpa [Real.norm_eq_abs, abs_mul,abs_of_nonneg (sub_nonneg.mpr h)] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=t*(y-x))

theorem decay {h : ℝ} (hh : 0 < h) :
    min 1 h / 2 ≤ 1 - Real.exp (-h) ∧ 1 - Real.exp (-h) ≤ min 1 h := by
  constructor
  · have h1 : Real.exp (-h) ≤ 1/(h+1) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    have h2 : 1/(h+1) ≤ 1 - min 1 h / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < h+1)]
      rcases le_total 1 h with a|a
      · rw [min_eq_left a]; linarith
      · rw [min_eq_right a]; nlinarith
    linarith
  · exact le_min (by linarith [Real.exp_pos (-h)]) (by linarith [Real.add_one_le_exp (-h)])

def charge (T : ℝ) := 2*(3+T)^2

theorem term {t T x y : ℝ} (ht : |t| ≤ T) (h : x < y) :
    ‖tone t x - (Real.exp (x-y) : ℂ) * tone t y‖^2 / (1 - Real.exp (x-y)^2) ≤
      charge T * min 1 (y-x) := by
  let r := Real.exp (x-y)
  let a := min 1 (y-x)
  have ap : 0 < a := lt_min one_pos (sub_pos.mpr h)
  have rp : 0 < r := Real.exp_pos _
  have dec : a/2 ≤ 1-r ∧ 1-r ≤ a := by
    simpa [a,r,neg_sub] using decay (sub_pos.mpr h)
  have lo : a/2 ≤ 1-r^2 := by nlinarith [dec.1]
  have tp : 0 ≤ T := (abs_nonneg _).trans ht
  have dist : ‖tone t x - tone t y‖ ≤ (2+T)*a := by
    unfold a
    rcases le_total 1 (y-x) with e|e
    · rw [min_eq_left e]
      have H := norm_sub_le (tone t x) (tone t y)
      rw [unit,unit] at H
      linarith
    · rw [min_eq_right e]
      exact (chord t x y h.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have bound : ‖tone t x - (r:ℂ) * tone t y‖ ≤ (3+T)*a := by
    have eq : tone t y - (r:ℂ)*tone t y = ((1-r:ℝ):ℂ)*tone t y := by push_cast; ring
    have G := norm_sub_le_norm_sub_add_norm_sub (tone t x) (tone t y) ((r:ℂ)*tone t y)
    rw [eq,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [dec.1] : 0 ≤ 1-r)] at G
    linarith [dec.2]
  apply (div_le_iff₀ (by change 0 < 1-r^2; linarith)).mpr
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
    (le_trans (by unfold charge; ring_nf; exact le_rfl :
        ((3+T)*a)^2 ≤ charge T * a * (a/2))
      (mul_le_mul_of_nonneg_left lo (by unfold charge; positivity)))

def probe (t : ℝ) (s : ℕ → ℝ) (n : ℕ) (i : ℕ) :=
  if i ≤ n then tone t (s i) else (gap s n : ℂ) * tone t (s n)

theorem probe_cost {s : ℕ → ℝ} (hs : StrictMono s) {t T : ℝ} (ht : |t| ≤ T) (n : ℕ) :
    dual s (probe t s n) (n+1) ≤ 1 + charge T * min (n:ℝ) (s n - s 0) := by
  let f (i : ℕ) := min (1:ℝ) (s (i+1)-s i)
  have expense : ∑ i ∈ range n, f i ≤ min (n:ℝ) (s n - s 0) := by
    apply le_min
    · simpa using sum_le_sum (s:=range n) (fun i _ => min_le_left (1:ℝ) (s (i+1)-s i))
    · exact (sum_le_sum fun i _ => min_le_right _ _).trans_eq (sum_range_sub s n)
  let v := probe t s n
  let e (i : ℕ) := ‖v i - (gap s i:ℂ) * v (i+1)‖^2 / (1-(gap s i)^2)
  have hcost : ∑ i ∈ range n, e i ≤ charge T * min (n:ℝ) (s n - s 0) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left expense (by unfold charge; positivity))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [e,v,probe,ite_eq_left (by omega : i ≤ n),ite_eq_left (by omega : i+1 ≤ n)]
    exact term ht (hs (Nat.lt_succ_self i))
  have endcost : e n + ‖v (n+1)‖^2 = 1 := by
    have hp := gap_pos hs n
    have H : 0 < gap s n := Real.exp_pos _
    have eq : v n - (gap s n:ℂ) * v (n+1) =
        ((1-(gap s n)^2:ℝ):ℂ)*tone t (s n) := by
      simp [v,probe]; ring
    unfold e
    rw [eq,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    rw [show v (n+1) = (gap s n:ℂ)*tone t (s n) by simp [v,probe],norm_mul,unit,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos H]
    field_simp
    ring
  change (∑ i ∈ range (n+1),e i) + ‖v (n+1)‖^2 ≤ _
  rw [sum_range_succ,add_assoc,endcost,add_comm]
  exact add_le_add_right hcost 1

#print axioms probe_cost
end OrbFree
end

noncomputable section
namespace OrbFree
open GrandRH.JointPrice Finset
set_option maxHeartbeats 1100000

theorem energy_pos {s : ℕ → ℝ} (hs : StrictMono s) (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ energy s x n := by
  rw [diag hs]
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (gap_pos hs i).le (sq_nonneg _)) (sq_nonneg _)

/-- n is the number of extra sites. Only indices 0 through n are charged. -/
structure Window where
  n : ℕ
  s : ℕ → ℝ
  strict : StrictMono s
  x : ℕ → ℂ

namespace Window
def bill (p : Window) :=
  energy p.s (fun i => (p.x i).re) (p.n+1) + energy p.s (fun i => (p.x i).im) (p.n+1)
def observation (p : Window) (t : ℝ) :=
  ∑ i ∈ range (p.n+1), tone t (p.s i) * p.x i
def inInterval (p : Window) (N : ℝ) := N/2 ≤ p.s 0 ∧ p.s p.n ≤ 3*N/2

theorem nonneg (p : Window) : 0 ≤ p.bill :=
  add_nonneg (energy_pos p.strict _ _) (energy_pos p.strict _ _)

theorem lower (p : Window) {t T : ℝ} (ht : |t| ≤ T) :
    ‖p.observation t‖^2 ≤ p.bill * (2*(1 + charge T * min (p.n:ℝ) (p.s p.n - p.s 0))) := by
  let v := probe t p.s p.n
  let f (a : ℕ → ℝ) := ∑ i ∈ range (p.n+1), v i * (a i : ℂ)
  let a := fun i => (p.x i).re
  let b := fun i => (p.x i).im
  have eq : p.observation t = f a + f b * Complex.I := by
    unfold observation f
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : v i = tone t (p.s i) := if_pos (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [e,mul_assoc,← mul_add]
    exact congrArg _ (Complex.re_add_im (p.x i)).symm
  have H : ‖p.observation t‖ ≤ ‖f a‖ + ‖f b‖ := by
    rw [eq]
    simpa [norm_mul] using norm_add_le (f a) (f b * Complex.I)
  have L : ‖f a‖^2 + ‖f b‖^2 ≤ p.bill * dual p.s v (p.n+1) := by
    rw [bill,add_mul]
    exact add_le_add (finite_dual p.strict a v _) (finite_dual p.strict b v _)
  have J := mul_le_mul_of_nonneg_left (probe_cost p.strict ht p.n) p.nonneg
  have G := L.trans J
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) H 2,sq_nonneg (‖f a‖-‖f b‖)]

end Window

def sites (N : ℝ) (i : ℕ) := N/2 + i

theorem increasing (N : ℝ) : StrictMono (sites N) := by
  intro i j hij; unfold sites; gcongr

theorem spaced (N : ℝ) (x : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hx : ∀ i, |x i| ≤ a) (n : ℕ) : energy (sites N) x n ≤ 3*n*a^2 := by
  have pastbound (m : ℕ) : |past (sites N) x m| ≤ a := by
    induction m with
    | zero => simpa [past] using ha
    | succ m ih =>
      rw [step,abs_mul,abs_of_pos (show 0 < gap (sites N) m from Real.exp_pos _)]
      have e : gap (sites N) m ≤ 1/2 := by
        rw [gap,show sites N m - sites N (m+1) = -1 by unfold sites; push_cast; ring]
        have H := (decay (by norm_num : (0:ℝ)<1)).1
        rw [min_self] at H
        linarith
      exact (mul_le_mul e ((abs_add_le _ _).trans (add_le_add ih (hx m)))
        (abs_nonneg _) (by norm_num)).trans (by linarith)
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    rw [grow (increasing N)]
    push_cast
    have m := (abs_le.mp (pastbound n))
    have h := abs_le.mp (hx n)
    have p : past (sites N) x n * x n ≤ a*a := by
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (pastbound n) (hx n) (abs_nonneg _) ha)
    nlinarith [sq_abs (x n),pow_le_pow_left₀ (abs_nonneg _) (hx n) 2]

def flat (N t : ℝ) (d : ℂ) (n : ℕ) : Window :=
  ⟨n,sites N,increasing N,fun i => d / (n+1:ℂ) / tone t (sites N i)⟩

theorem flat_ok (N t : ℝ) (d : ℂ) (n : ℕ) (hn : (n:ℝ) ≤ N) :
    (flat N t d n).inInterval N ∧ (flat N t d n).observation t = d ∧
      (flat N t d n).bill ≤ 6*‖d‖^2/(n+1:ℝ) := by
  have u (i : ℕ) : tone t (sites N i) ≠ 0 := Complex.exp_ne_zero _
  have b (i : ℕ) : ‖(flat N t d n).x i‖ = ‖d‖/(n+1:ℝ) := by
    simp only [flat,norm_div,unit,div_one]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  refine ⟨?_,?_,?_⟩
  · simp only [Window.inInterval,flat,sites,Nat.cast_zero]; constructor <;> linarith
  · simp only [Window.observation,flat,mul_div_cancel₀ _ (u _)]
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀]
    exact_mod_cast (Nat.succ_ne_zero n)
  · have X := spaced N (fun i => ((flat N t d n).x i).re) (‖d‖/(n+1)) (by positivity)
      (fun i => (Complex.abs_re_le_norm _).trans_eq (b i)) (n+1)
    have Y := spaced N (fun i => ((flat N t d n).x i).im) (‖d‖/(n+1)) (by positivity)
      (fun i => (Complex.abs_im_le_norm _).trans_eq (b i)) (n+1)
    refine (add_le_add X Y).trans_eq ?_
    push_cast
    field_simp
    ring

#print axioms Window.lower
#print axioms flat_ok
end OrbFree
end
noncomputable section
namespace OrbFree
open Finset
set_option maxHeartbeats 1300000
variable {M : ℕ}
def width (i : Fin M) := (M:ℝ)+i.val
def Costs (t : Fin M → ℝ) (d : Fin M → ℂ) (K : ℕ) : Set ℝ :=
  {e | ∃ p : Fin M → Window, (∀ i, (p i).inInterval (width i)) ∧
    (∀ i, (p i).observation (t i) = d i) ∧ ∑ i, (p i).n ≤ K ∧ e = ∑ i, (p i).bill}
def Q (t : Fin M → ℝ) (d : Fin M → ℂ) (K : ℕ) := sInf (Costs t d K)
def rate (M K : ℕ) := (M:ℝ)/(K+Real.sqrt M) + 1/Real.sqrt M

/-- The two analytic moments are the only data used for the construction. -/
theorem upper {t : Fin M → ℝ} {d : Fin M → ℂ} {C : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (h1 : ∑ i, ‖d i‖ ≤ C*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ C*Real.sqrt M) (K : ℕ) :
    ∃ E ∈ Costs t d K, E ≤ 6*(C^2+C)*rate M K := by
  let u := Real.sqrt (M:ℝ)
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hu : 0 < u := Real.sqrt_pos.2 hm
  have huu : u^2 = M := Real.sq_sqrt hm.le
  have cp : 0 < C := by linarith
  let S := C*u
  have sp : 0 < S := by unfold S; positivity
  let l (i : Fin M) := ⌊(K:ℝ)*‖d i‖/S⌋₊
  let n (i : Fin M) := min (l i) M
  let p (i : Fin M) := flat (width i) (t i) (d i) (n i)
  have legal (i : Fin M) := flat_ok (width i) (t i) (d i) (n i)
    ((Nat.cast_le.mpr (min_le_right _ _)).trans (le_add_of_nonneg_right (by positivity)))
  have budget : ∑ i, n i ≤ K := by
    have H : ∑ i, (n i:ℝ) ≤ K := by
      calc
        _ ≤ ∑ i, (K:ℝ)*‖d i‖/S := sum_le_sum fun i _ =>
          (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
        _ ≤ K := by
          rw [← sum_div,← mul_sum,div_le_iff₀ sp]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast H
  refine ⟨∑ i, (p i).bill,⟨p,fun i => (legal i).1,fun i => (legal i).2.1,budget,rfl⟩,?_⟩
  let a (i : Fin M) := ‖d i‖^2/((l i:ℝ)+1)
  have cap (i : Fin M) : (p i).bill ≤ 6*a i + 6*‖d i‖^2/M := by
    refine (legal i).2.2.trans ?_
    unfold n a
    rcases le_total (l i) M with h|h
    · rw [min_eq_left h,mul_div_assoc]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact (div_le_div_of_nonneg_left (by positivity) hm (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  have hsmall : ∑ i, a i ≤ S :=
    (sum_le_sum (s:=univ) fun i _ =>
      (div_le_self (sq_nonneg ‖d i‖) (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) (l i))))).trans h2
  have hlarge : (K:ℝ)*(∑ i, a i) ≤ S^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i, S*‖d i‖ := by
        apply sum_le_sum
        intro i _
        have f : (K:ℝ)*‖d i‖ ≤ ((l i:ℝ)+1)*S :=
          (div_le_iff₀ sp).mp (Nat.lt_floor_add_one _).le
        unfold a
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (l i:ℝ)+1)]
        nlinarith only [mul_le_mul_of_nonneg_right f (norm_nonneg (d i))]
      _ ≤ S^2 := by rw [← mul_sum,sq]; exact mul_le_mul_of_nonneg_left h1 sp.le
  have avg : ∑ i, a i ≤ (C^2+C)*M/(K+u) := by
    rw [le_div_iff₀ (by positivity : 0 < (K:ℝ)+u)]
    have H := add_le_add hlarge (mul_le_mul_of_nonneg_left hsmall hu.le)
    unfold S at H
    rw [← huu]
    linarith
  have tail : (∑ i, ‖d i‖^2)/(M:ℝ) ≤ (C^2+C)/u := by
    rw [div_le_div_iff₀ hm hu,← huu]
    change ∑ i, ‖d i‖^2 ≤ C*u at h2
    have e : C*u*u ≤ (C^2+C)*u^2 := by nlinarith [sq_nonneg (C*u)]
    exact (mul_le_mul_of_nonneg_right h2 hu.le).trans e
  refine (sum_le_sum (s:=univ) fun i _ => cap i).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,← mul_sum,mul_div_assoc]
  unfold rate
  change _ ≤ 6*(C^2+C)*((M:ℝ)/(K+u)+1/u)
  linarith [show (C^2+C)*M/(K+u) = (C^2+C)*((M:ℝ)/(K+u)) by ring,
    show (C^2+C)/u = (C^2+C)*(1/u) by ring]

theorem lower {t : Fin M → ℝ} {d : Fin M → ℂ} {C T : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (hit : Finset (Fin M)) (hh : (hit.card:ℝ) ≤ C*Real.sqrt M)
    (hd : Real.sqrt M ≤ C * ∑ i ∈ hit, ‖d i‖)
    (ht : ∀ i ∈ hit, |t i| ≤ T) (K : ℕ) {E : ℝ} (hE : E ∈ Costs t d K) :
    rate M K ≤ 8*C^3*(1+charge T)*E := by
  obtain ⟨p,hp,obs,hk,rfl⟩ := hE
  let u := Real.sqrt (M:ℝ)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hu : 0 < u := Real.sqrt_pos.mpr hm0
  have huu : u^2 = M := Real.sq_sqrt hm0.le
  have cp : 0 < C := by linarith
  let e := ∑ i, (p i).bill
  have he : 0 ≤ e := sum_nonneg fun i _ => (p i).nonneg
  let F := 2*(1+charge T)
  have ct : 0 ≤ charge T := by unfold charge; positivity
  have hf : 0 < F := by unfold F; positivity
  let b (i : Fin M) := 1 + min ((p i).n:ℝ) ((p i).s (p i).n - (p i).s 0)
  have bp (i : Fin M) : 0 ≤ b i :=
    add_nonneg zero_le_one (le_min (by positivity) (sub_nonneg.mpr ((p i).strict.monotone (Nat.zero_le _))))
  have bd (i) (hi : i ∈ hit) : ‖d i‖^2 ≤ (p i).bill * (F*b i) := by
    rw [← obs i]
    refine ((p i).lower (ht i hi)).trans (mul_le_mul_of_nonneg_left ?_ (p i).nonneg)
    have h : 0 ≤ min ((p i).n:ℝ) ((p i).s (p i).n - (p i).s 0) :=
      le_min (by positivity) (sub_nonneg.mpr ((p i).strict.monotone (Nat.zero_le _)))
    unfold F b
    nlinarith
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul hit
    (f:=fun i => (p i).bill) (g:=fun i => F*b i) (r:=fun i => ‖d i‖)
    (fun i _ => (p i).nonneg) (fun i _ => mul_nonneg hf.le (bp i)) bd
  rw [← mul_sum] at cs
  have bound (Y : ℝ) (hy : ∑ i ∈ hit, b i ≤ Y) :
      (M:ℝ) ≤ C^2 * (e * (F*Y)) := by
    rw [← huu]
    refine (pow_le_pow_left₀ hu.le hd 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    refine cs.trans (mul_le_mul ?_ (mul_le_mul_of_nonneg_left hy hf.le)
      (mul_nonneg hf.le (sum_nonneg fun i _ => bp i)) he)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (p i).nonneg)
  have one := bound (C*(K+u)) (by
    calc
      _ ≤ ∑ i ∈ hit, (1+((p i).n:ℝ)) := sum_le_sum fun i _ => add_le_add_right (min_le_left _ _) _
      _ ≤ C*(K+u) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
        have a : ∑ i ∈ hit, ((p i).n:ℝ) ≤ K :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity)).trans
            (by exact_mod_cast hk)
        change (hit.card:ℝ) ≤ C*u at hh
        nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) K)])
  have two := bound (3*M*(C*u)) (by
    calc
      _ ≤ ∑ _i ∈ hit, 3*(M:ℝ) := by
        apply sum_le_sum
        intro i _
        have h : (i.val:ℝ) < M := by exact_mod_cast i.isLt
        obtain ⟨x,y⟩ := hp i
        unfold width at x y
        exact (add_le_add_right (min_le_right _ _) (1:ℝ)).trans (by linarith)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left hh (by positivity))
  have a : (M:ℝ)/(K+u) ≤ C^3*F*e := by
    rw [div_le_iff₀ (by positivity : 0 < (K:ℝ)+u)]
    exact one.trans_eq (by ring)
  have z : 1/u ≤ 3*C^3*F*e := by
    rw [div_le_iff₀ hu]
    apply le_of_mul_le_mul_left _ hm0
    rw [mul_one]
    exact two.trans_eq (by ring)
  exact (add_le_add a z).trans_eq (by unfold F e; ring)

theorem block {t : Fin M → ℝ} {d : Fin M → ℂ} {C T : ℝ} (hM : 0 < M)
    (hc : 1 ≤ C) (h1 : ∑ i, ‖d i‖ ≤ C*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ C*Real.sqrt M)
    (hit : Finset (Fin M)) (hh : (hit.card:ℝ) ≤ C*Real.sqrt M)
    (hd : Real.sqrt M ≤ C * ∑ i ∈ hit, ‖d i‖)
    (ht : ∀ i ∈ hit, |t i| ≤ T) (K : ℕ) :
    rate M K / (8*C^3*(1+charge T)) ≤ Q t d K ∧ Q t d K ≤ 6*(C^2+C)*rate M K := by
  obtain ⟨E,he,H⟩ := upper (t:=t) hM hc h1 h2 K
  have cp : 0 < C := by linarith
  have h (x : ℝ) (hx : x ∈ Costs t d K) : rate M K / (8*C^3*(1+charge T)) ≤ x := by
    rw [div_le_iff₀ (by unfold charge; positivity),mul_comm x]
    exact lower hM hc hit hh hd ht K hx
  exact ⟨le_csInf ⟨E,he⟩ h,(csInf_le ⟨_,h⟩ he).trans H⟩

#print axioms upper
#print axioms lower
#print axioms block
end OrbFree
end

noncomputable section
namespace OrbFree
open OrbJoint Finset
open scoped Classical
set_option maxHeartbeats 1300000

def logit {M : ℕ} (i : Fin M) := Real.log (mid i / (1-mid i))
theorem invert {M : ℕ} (i : Fin M) : logistic (logit i) = mid i := by
  have pos : 0 < M := Nat.zero_lt_of_lt i.isLt
  have h : (0:ℝ) < mid i := by unfold mid; positivity
  have l : mid i < 1 := by
    rw [mid,div_lt_iff₀ (by positivity : 0 < (M:ℝ))]
    linarith [show (i.val:ℝ)+1 ≤ M by exact_mod_cast i.isLt]
  have e : 0 < 1-mid i := by linarith
  rw [logistic,logit,Real.exp_neg,Real.exp_log (by positivity)]
  field_simp
  <;> ring

def weight (a : ℝ) := Real.exp (-a) / (2*(1+Real.exp (-a))^2)

theorem increment (a h : ℝ) (hh : 0 < h) (ht : h ≤ 1) :
    weight a*h ≤ logistic (a+h) - logistic a := by
  have ha : 0 < Real.exp (-a) := Real.exp_pos _
  have ht' : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he := (decay hh).1
  rw [min_eq_right ht] at he
  let r := Real.exp (-a)
  let s := Real.exp (-h)
  have sr : 0 < r := ha
  have ss : 0 < s := Real.exp_pos _
  have g : h/2 ≤ 1-s := he
  have less : 1+r*s ≤ 1+r := by nlinarith [show s ≤ 1 from ht']
  unfold weight logistic
  rw [neg_add,Real.exp_add]
  change r/(2*(1+r)^2)*h ≤ 1/(1+r*s)-1/(1+r)
  calc
    _ = r*(h/2)/((1+r)*(1+r)) := by field_simp <;> ring
    _ ≤ r*(1-s)/((1+r*s)*(1+r)) :=
      div_le_div₀ (mul_nonneg sr.le (by linarith)) (mul_le_mul_of_nonneg_left g sr.le)
        (by positivity) (mul_le_mul_of_nonneg_right less (by positivity))
    _ = _ := by field_simp; ring

theorem logistic_count {M : ℕ} (a : ℝ) (hM : 0 < M) :
    weight a*Real.sqrt M ≤
      ((univ.filter (fun i : Fin M => a ≤ logit i ∧ logit i ≤ a+1/Real.sqrt M)).card:ℝ)+2 := by
  have hu : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hu0 : 0 < Real.sqrt M := by linarith
  have le : ∀ x, logistic x ≤ 1 := fun x =>
    div_le_self zero_le_one (by linarith [Real.exp_pos (-x)])
  have h := hit_count hM logit logistic logStrict.monotone invert
    (show 0 ≤ logistic a by unfold logistic; positivity) (le (a+1/Real.sqrt M))
  refine le_trans ?_ h
  have eq : weight a*Real.sqrt M = M*(weight a*(1/Real.sqrt M)) := by
    field_simp
    nlinarith [congrArg (fun x => weight a*x) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M))]
  rw [eq]
  exact mul_le_mul_of_nonneg_left (increment a _ (by positivity) (div_le_self zero_le_one hu))
    (by positivity)

/-- Uniform in all natural budgets. For fixed B and ordinate a the threshold
    is independent of the readings and of the budget. -/
theorem logistic_block {M : ℕ} {d : Fin M → ℂ} {B a : ℝ} (hM : 0 < M) (hb : 1 ≤ B)
    (large : 2 ≤ Real.sqrt M / B) (hw : 2 ≤ B * weight a)
    (h1 : ∑ i, ‖d i‖ ≤ B*Real.sqrt M)
    (h2 : ∑ i, ‖d i‖^2 ≤ B*Real.sqrt M)
    (strong : ∀ i : Fin M, |logit i - a| ≤ 1/Real.sqrt M → 1 ≤ B*‖d i‖)
    (K : ℕ) :
    rate M K / (8*(B^2)^3*(1+charge (|a|+1))) ≤ Q logit d K ∧
      Q logit d K ≤ 6*((B^2)^2+B^2)*rate M K := by
  let X := univ.filter (fun i : Fin M => a ≤ logit i ∧ logit i ≤ a+1/Real.sqrt M)
  have bp : 0 < B := by linarith
  have hu : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have close (i : Fin M) (hi : i ∈ X) : |logit i-a| ≤ 1/Real.sqrt M := by
    have ht := (mem_filter.mp hi).2
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have ct : (X.card:ℝ) ≤ B*∑ i ∈ X, ‖d i‖ := by
    rw [mul_sum]
    simpa using sum_le_sum (s:=X) fun i hi => strong i (close i hi)
  have hh : (X.card:ℝ) ≤ B^2 * Real.sqrt M := by
    rw [sq,mul_assoc]
    exact ct.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)).trans h1) bp.le)
  have hd : Real.sqrt M ≤ B^2*∑ i ∈ X, ‖d i‖ := by
    have H : weight a * Real.sqrt M ≤ (X.card:ℝ)+2 := logistic_count a hM
    have g := (le_div_iff₀ bp).mp large
    have ub : Real.sqrt M ≤ B*(X.card:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg M),mul_le_mul_of_nonneg_left H bp.le]
    rw [sq,mul_assoc]
    exact ub.trans (mul_le_mul_of_nonneg_left ct bp.le)
  have mono := mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) (Real.sqrt_nonneg M)
  refine block hM (by nlinarith : 1 ≤ B^2) (h1.trans mono) (h2.trans mono) X hh hd ?_ K
  intro i hi
  have g := (close i hi).trans (div_le_self zero_le_one hu)
  have j := abs_add_le (logit i-a) a
  rw [sub_add_cancel] at j
  linarith

#print axioms invert
#print axioms logistic_count
#print axioms logistic_block
end OrbFree
end


/-! Rounding with two real equality constraints and a linear objective. -/
noncomputable section
open Finset Filter Topology
namespace GrandRH.BoxRounding

variable {ι : Type*}

/-- A direction invisible to the complex reading and supported on the selected indices. -/
theorem direction (A : (ι → ℝ) →ₗ[ℝ] ℂ) (s : Finset ι) (hs : 2 < s.card) :
    ∃ d : ι → ℝ, d ≠ 0 ∧ A d = 0 ∧ ∀ i ∉ s, d i = 0 := by
  classical
  let B : (↥s → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v i => if h : i ∈ s then v ⟨i, h⟩ else 0
      map_add' := by
        intro v w
        ext i
        by_cases h : i ∈ s <;> simp [h]
      map_smul' := by
        intro a v
        ext i
        by_cases h : i ∈ s <;> simp [h] }
  have hn : ¬Function.Injective (A.comp B) := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [Complex.finrank_real_complex] at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨v,w,he,hne⟩ := hn
  refine ⟨B (v - w), ?_, ?_, ?_⟩
  · intro hz
    apply hne
    funext i
    have heq := congrFun hz i.val
    simpa [B, i.property, sub_eq_zero] using heq
  · change (A.comp B) (v - w) = 0
    rw [map_sub, he, sub_self]
  · intro i hi
    simp [B, hi]

variable [Fintype ι]

def fractional (x : ι → ℝ) : Finset ι :=
  univ.filter fun i => 0 < x i ∧ x i < 1

/-- Some nonzero symmetric step remains in the box. -/
theorem step (x d : ι → ℝ) (hx : x ∈ Set.Icc (0 : ι → ℝ) 1)
    (hd : ∀ i ∉ fractional x, d i = 0) :
    ∃ r : ℝ, 0 < r ∧ x + r • d ∈ Set.Icc (0 : ι → ℝ) 1 ∧
      x + (-r) • d ∈ Set.Icc (0 : ι → ℝ) 1 := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, x i + r * d i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ fractional x
    · have hc : Continuous (fun r : ℝ => x i + r * d i) := by fun_prop
      have hi' : x i + 0 * d i ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa [fractional] using hi
      exact (hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hi')).mono
        fun _ hh => Set.Ioo_subset_Icc_self hh
    · exact Filter.Eventually.of_forall fun r => by
        simpa [hd i hi] using And.intro (hx.1 i) (hx.2 i)
  obtain ⟨ε,hε,hr⟩ := Metric.eventually_nhds_iff.mp he
  have hb (r : ℝ) (h : |r| < ε) : x + r • d ∈ Set.Icc (0 : ι → ℝ) 1 := by
    have hh := hr (y := r) (by simpa using h)
    exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  refine ⟨ε/2, by positivity, hb _ ?_, hb _ ?_⟩
  · rw [abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  · rw [abs_neg, abs_of_pos (by positivity : 0 < ε/2)]
    linarith


/-- An optimal allocation has a representative with at most two fractional coordinates. -/
theorem optimal (A : (ι → ℝ) →ₗ[ℝ] ℂ) (C : (ι → ℝ) →ₗ[ℝ] ℝ)
    (w : ι → ℝ) (hw : w ∈ Set.Icc (0 : ι → ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ι → ℝ) 1, A x = A w ∧ (fractional x).card ≤ 2 ∧
      ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, A y = A w → C x ≤ C y := by
  let S := Set.Icc (0 : ι → ℝ) 1 ∩ {x | A x = A w}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn ⟨w,hw,rfl⟩ C.continuous_of_finiteDimensional.continuousOn
  let T := S ∩ {x | C x = C p}
  have hT : IsCompact T := hS.inter_right
    (isClosed_eq C.continuous_of_finiteDimensional continuous_const)
  let f := fun x : ι → ℝ => ∑ i, x i ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmax⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hf.continuousOn
  have hAx : A x = A w := hx.1.2
  have hCx : C x = C p := hx.2
  refine ⟨x,hx.1.1,hAx,?_,fun y hy he => hCx.le.trans (hmin (show y ∈ S from ⟨hy,he⟩))⟩
  by_contra! h
  obtain ⟨d,hd,had,hs⟩ := direction A (fractional x) h
  obtain ⟨r,hr,hu,hv⟩ := step x d hx.1.1 hs
  have huS : x + r • d ∈ S := ⟨hu, by simp [had,hAx]⟩
  have hvS : x + (-r) • d ∈ S := ⟨hv, by simp [had,hAx]⟩
  have hsum : C (x + r • d) + C (x + (-r) • d) = C p + C p := by
    simp only [map_add, map_smul, smul_eq_mul,hCx]
    ring
  have hum : C p ≤ C (x + r • d) := hmin huS
  have hvm : C p ≤ C (x + (-r) • d) := hmin hvS
  have huf : f (x + r • d) ≤ f x := hmax (show x + r • d ∈ T from ⟨huS,by
    change C _ = C p
    linarith⟩)
  have hvf : f (x + (-r) • d) ≤ f x := hmax (show x + (-r) • d ∈ T from ⟨hvS,by
    change C _ = C p
    linarith⟩)
  have hn : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd (funext hh)
  obtain ⟨i,hi⟩ := hn
  have hill : f x + f x < f (x + r • d) + f (x + (-r) • d) := by
    unfold f
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (r * d j)]
    · refine ⟨i,mem_univ _,?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_pos_of_ne_zero (mul_ne_zero hr.ne' hi)]
  exact (not_lt_of_ge (add_le_add huf hvf)) hill


/-- Delete the fractional entries of an optimal representative. A bound on the
reading of each individual item bounds the resulting complex error. -/
theorem roundDown [DecidableEq ι] (A : (ι → ℝ) →ₗ[ℝ] ℂ)
    (C : (ι → ℝ) →ₗ[ℝ] ℝ) (hc : Monotone C)
    (w : ι → ℝ) (hw : w ∈ Set.Icc (0 : ι → ℝ) 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (ha : ∀ i, ‖A (Pi.single i 1)‖ ≤ δ) :
    ∃ y : ι → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ C y ≤ C w ∧ ‖A w - A y‖ ≤ 2 * δ := by
  obtain ⟨x,hx,he,hsize,hmin⟩ := optimal A C w hw
  let y : ι → ℝ := fun i => if x i = 1 then 1 else 0
  have hy : y ≤ x := by
    intro i
    by_cases hi : x i = 1
    · simp [y,hi]
    · simpa [y,hi] using hx.1 i
  refine ⟨y,fun i => by unfold y; split <;> simp, (hc hy).trans (hmin w hw rfl),?_⟩
  have hxy : x - y = ∑ i ∈ fractional x, (x i) • (Pi.single i 1 : ι → ℝ) := by
    ext j
    have hl : 0 ≤ x j := hx.1 j
    have hu : x j ≤ 1 := hx.2 j
    by_cases hj : j ∈ fractional x
    · have hh := (mem_filter.mp hj).2.2.ne
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j hj]
      · simp [y,hh]
      · intro i _ hne
        simp [Pi.single_eq_of_ne hne.symm]
    · rw [Finset.sum_apply, Finset.sum_eq_zero]
      · have hz : x j = 0 ∨ x j = 1 := by
          simp [fractional] at hj
          by_cases h : 0 < x j
          · exact Or.inr (le_antisymm hu (hj h))
          · exact Or.inl (le_antisymm (le_of_not_gt h) hl)
        rcases hz with hz | hz <;> simp [y,hz]
      · intro i hi
        have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
        simp [Pi.single_eq_of_ne hne]
  rw [← he, ← map_sub, hxy, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ fractional x, δ := by
      apply sum_le_sum
      intro i _
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ x i from hx.1 i)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show x i ≤ 1 from hx.2 i)).trans (ha i)
    _ = ((fractional x).card : ℝ) * δ := by simp
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hδ

#print axioms direction
#print axioms step
#print axioms optimal
#print axioms roundDown
end GrandRH.BoxRounding
end

noncomputable section
namespace OrbTwo
open GrandRH.JointPrice GrandRH.BoxRounding Finset
open scoped Classical
set_option maxHeartbeats 1100000
def depth (N A : ℝ) := Real.sqrt N * Real.sqrt (1 + min N (Real.log A))
def scale (N A b c : ℝ) := c^2/(b^2 * depth N A)
def allowance (N A b c : ℝ) := A*c/(Real.sqrt N*b)

theorem depth_pos {N A : ℝ} (hn : 0 < N) (ha : 1 ≤ A) : 0 < depth N A :=
  mul_pos (Real.sqrt_pos.mpr hn)
    (Real.sqrt_pos.mpr (by have := le_min hn.le (Real.log_nonneg ha); linarith))

/-- Finite dual lower bound with the terminal tail included. The discarded
    part is controlled by a weighted matching bill times a Lipschitz cost. -/
theorem dual_price {N A b c ε W L D : ℝ} {d z : ℂ}
    (hn : 0 < N) (ha : 1 ≤ A) (hb : 0 < b) (hc : c = ‖d‖) (he : 2*ε ≤ c)
    (hmatch : W ≤ allowance N A b c) (hl : 0 ≤ L) (hpay : 4*A*L ≤ Real.sqrt N*b)
    (herr : ‖d-z‖ ≤ ε) {s : ℕ → ℝ} (hs : StrictMono s)
    (x : ℕ → ℝ) (v : ℕ → ℂ) (n : ℕ)
    (htail : ‖z-∑ i ∈ range n, v i * (x i:ℂ)‖ ≤ W*L)
    (hcost : dual s v n ≤ D*(b^2*depth N A)) :
    scale N A b c ≤ 16*D*energy s x n := by
  have hp : 0 < Real.sqrt N*b := by positivity
  have cp : 0 ≤ c := hc.symm ▸ norm_nonneg _
  have paid : W*L ≤ c/4 := by
    refine (mul_le_mul_of_nonneg_right hmatch hl).trans ?_
    rw [allowance,div_mul_eq_mul_div,div_le_div_iff₀ hp (by norm_num : (0:ℝ)<4)]
    nlinarith only [mul_le_mul_of_nonneg_right hpay cp]
  have H := cutoff hc.le cp herr htail (by linarith) (finite_dual hs x v n)
  have ep : 0 ≤ energy s x n := by
    rw [diag hs]
    exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (gap_pos hs i).le (sq_nonneg _)) (sq_nonneg _)
  rw [scale,div_le_iff₀ (mul_pos (pow_pos hb _) (depth_pos hn ha))]
  exact H.trans ((mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 16*energy s x n)).trans_eq
    (by ring))

variable {ι : Type} [Fintype ι]
def applyBox (r : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, x i • r i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [smul_sum,mul_smul]

/-- Directional support for the transformed readings gives a genuine fractional
    combination. No compactness assumption on a user-supplied feasible set. -/
theorem fractional {d : ℂ} (r : ι → ℂ)
    (support : ∀ f : StrongDual ℝ ℂ, f d ≤ ∑ i, max 0 (f (r i))) :
    ∃ w ∈ Set.Icc (0:ι → ℝ) 1, applyBox r w = d := by
  let B := Set.Icc (0:ι → ℝ) 1
  have closed : IsClosed (applyBox r '' B) :=
    (isCompact_Icc.image (applyBox r).continuous_of_finiteDimensional).isClosed
  have conv : Convex ℝ (applyBox r '' B) := (convex_Icc _ _).linear_image _
  change d ∈ applyBox r '' B
  by_contra hn
  obtain ⟨f,u,hu,hd⟩ := geometric_hahn_banach_closed_point conv closed hn
  let w (i : ι) : ℝ := if 0 ≤ f (r i) then 1 else 0
  have hw : w ∈ B := by constructor <;> intro i <;> simp [w] <;> split <;> norm_num
  have he : f (applyBox r w) = ∑ i, max 0 (f (r i)) := by
    change f (∑ i, w i • r i) = _
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul]
    by_cases h : 0 ≤ f (r i)
    · simp [w,h]
    · simp [w,h,max_eq_left (not_le.mp h).le]
  exact (hu _ ⟨w,hw,rfl⟩).not_ge (hd.le.trans ((support f).trans_eq he.symm))

/-- Stretch before separation, round in the original coordinates. -/
theorem select (r : ι → ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (d : ℂ) (ε : ℝ) (he : 0 ≤ ε)
    (small : ∀ i, ‖r i‖ ≤ ε/2)
    (support : ∀ f : StrongDual ℝ ℂ, f (L d) ≤ ∑ i, max 0 (f (L (r i)))) :
    ∃ J : Finset ι, ‖d-∑ i ∈ J, r i‖ ≤ ε := by
  obtain ⟨w,hw,hit⟩ := fractional (fun i => L (r i)) support
  have h : applyBox r w = d := by
    apply L.injective
    change L (∑ i, w i • r i) = _
    rw [map_sum]; simp only [map_smul]; exact hit
  have item (i : ι) : ‖applyBox r (Pi.single i 1)‖ ≤ ε/2 := by
    change ‖∑ j : ι, ((Pi.single i 1 : ι → ℝ) j) • r j‖ ≤ ε/2
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simpa using small i
    intro j _ hj; simp [Pi.single_eq_of_ne hj]
  obtain ⟨y,hy,_,close⟩ := roundDown (applyBox r) 0 (fun _ _ _ => le_rfl) w hw
    (ε/2) (by positivity) item
  refine ⟨univ.filter fun i => y i = 1, ?_⟩
  have e : applyBox r y = ∑ i ∈ univ.filter (fun i => y i = 1), r i := by
    change ∑ i, y i • r i = _
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases hy i with a|a <;> simp [a]
  rw [h,e,show 2*(ε/2) = ε by ring] at close
  exact close

/-- Sufficient direction test using paired orientations. -/
theorem support_pair (p m : ι → ℝ) (d : ℝ)
    (h : d ≤ ∑ i, max (p i) (m i)) :
    d ≤ ∑ i : ι ⊕ ι, max 0 (Sum.elim p m i) := by
  rw [Fintype.sum_sum_type,← sum_add_distrib]
  refine h.trans (sum_le_sum fun i _ => ?_)
  exact max_le ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))
    ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))

#print axioms dual_price
#print axioms fractional
#print axioms select
#print axioms support_pair
end OrbTwo
end



noncomputable section
namespace OrbTwo
open GrandRH.JointPrice Finset
set_option maxHeartbeats 1600000

/-- Clipping both ends of the mesh bounds the total price of long gaps
which touch the support. The unit extension pays for the two boundary jumps. -/
def clip (a b x : ℝ) := max (a-1) (min (b+1) x)

theorem clip_lower {a b x y : ℝ} (h : x ≤ y)
    (touch : x ∈ Set.Icc a b ∨ y ∈ Set.Icc a b) :
    min 1 (y-x) ≤ clip a b y - clip a b x := by
  rcases touch with ⟨hx,hx'⟩|⟨hy,hy'⟩ <;>
    unfold clip <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

theorem bound_edge {a b B : ℝ} {v : ℝ → ℂ} (hb : 0 ≤ B)
    (size : ∀ x, ‖v x‖ ≤ 1)
    (lip : ∀ x y, x ≤ y → ‖v x - v y‖ ≤ B*(y-x))
    (support : ∀ x, v x ≠ 0 → x ∈ Set.Icc a b) {x y : ℝ} (h : x < y) :
    ‖v x - (Real.exp (x-y):ℂ)*v y‖^2 / (1-Real.exp (x-y)^2) ≤
      2*(3+B)^2 * (clip a b y - clip a b x) := by
  have mono : clip a b x ≤ clip a b y := max_le_max le_rfl (min_le_min le_rfl h.le)
  by_cases touch : x ∈ Set.Icc a b ∨ y ∈ Set.Icc a b
  · let z := min 1 (y-x)
    let r := Real.exp (x-y)
    have zp : 0 < z := lt_min one_pos (sub_pos.mpr h)
    have rp : 0 < r := Real.exp_pos _
    have dec : z/2 ≤ 1-r ∧ 1-r ≤ z := by
      simpa [z,r,neg_sub] using OrbFree.decay (sub_pos.mpr h)
    have lo : z/2 ≤ 1-r^2 := by nlinarith [dec.1]
    have dist : ‖v x - v y‖ ≤ (2+B)*z := by
      unfold z
      rcases le_total 1 (y-x) with e|e
      · rw [min_eq_left e]
        linarith [norm_sub_le (v x) (v y),size x,size y]
      · rw [min_eq_right e]
        exact (lip x y h.le).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have bound : ‖v x - (r:ℂ) * v y‖ ≤ (3+B)*z := by
      have eq : v y - (r:ℂ)*v y = ((1-r:ℝ):ℂ)*v y := by push_cast; ring
      have G := norm_sub_le_norm_sub_add_norm_sub (v x) (v y) ((r:ℂ)*v y)
      have rr : 0 ≤ 1-r := by linarith [dec.1]
      rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rr] at G
      linarith [dec.2,mul_le_of_le_one_right rr (size y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (clip_lower h.le touch) (by positivity))
    rw [div_le_iff₀ (by change 0 < 1-r^2; linarith)]
    exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
      ((le_of_eq (by ring : ((3+B)*z)^2 = 2*(3+B)^2*z*(z/2))).trans
        (mul_le_mul_of_nonneg_left lo (by positivity)))
  · push Not at touch
    have xz := not_ne_iff.mp (mt (support x) touch.1)
    have yz := not_ne_iff.mp (mt (support y) touch.2)
    simpa [xz,yz] using mul_nonneg (by positivity : 0 ≤ 2*(3+B)^2) (sub_nonneg.mpr mono)

theorem local_dual {a b B : ℝ} {v : ℝ → ℂ} (hab : a ≤ b) (hb : 0 ≤ B)
    (size : ∀ x, ‖v x‖ ≤ 1)
    (lip : ∀ x y, x ≤ y → ‖v x - v y‖ ≤ B*(y-x))
    (support : ∀ x, v x ≠ 0 → x ∈ Set.Icc a b)
    {s : ℕ → ℝ} (hs : StrictMono s) (n : ℕ) :
    dual s (v ∘ s) n ≤ 2*(3+B)^2 * (b-a+2) + 1 := by
  rw [dual]
  refine add_le_add ?_ ((pow_le_pow_left₀ (norm_nonneg _) (size (s n)) 2).trans_eq (one_pow _))
  let f := clip a b ∘ s
  have span : f n - f 0 ≤ b-a+2 := by
    have hi : f n ≤ b+1 := max_le (by linarith) (min_le_left _ _)
    have lo : a-1 ≤ f 0 := le_max_left _ _
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left span (by positivity))
  rw [← sum_range_sub f n,mul_sum]
  exact sum_le_sum fun i _ => bound_edge hb size lip support (hs (Nat.lt_succ_self i))

theorem lower_window {N A b c ε W L R : ℝ} {d z : ℂ}
    (hn : 0 < N) (ha : 1 ≤ A) (hb : 1/2 ≤ b) (hc : c = ‖d‖) (he : 2*ε ≤ c)
    (hmatch : W ≤ allowance N A b c) (hl : 0 ≤ L) (hpay : 4*A*L ≤ Real.sqrt N*b)
    (herr : ‖d-z‖ ≤ ε) {s : ℕ → ℝ} (hs : StrictMono s)
    (x : ℕ → ℝ) (v : ℝ → ℂ) (n : ℕ)
    (htail : ‖z-∑ i ∈ range n, v (s i) * (x i:ℂ)‖ ≤ W*L)
    (hr : 1 ≤ R) (hrad : R ≤ 8*depth N A)
    (size : ∀ y, ‖v y‖ ≤ 1)
    (lip : ∀ y z, y ≤ z → ‖v y - v z‖ ≤ (4*b)*(z-y))
    (support : ∀ y, v y ≠ 0 → y ∈ Set.Icc (N-2*R) (N+2*R)) :
    scale N A b c ≤ 16*10000*energy s x n := by
  have bp : 0 < b := by linarith
  refine dual_price hn ha bp hc he hmatch hl hpay herr hs x (v ∘ s) n htail ?_
  refine (local_dual (by linarith : N-2*R ≤ N+2*R) (by positivity) size lip support hs n).trans ?_
  have a : (3+4*b)^2 ≤ 100*b^2 := by nlinarith
  have g : N+2*R-(N-2*R)+2 ≤ 6*R := by linarith
  have e := mul_le_mul a g (by linarith) (by positivity)
  have f := mul_le_mul_of_nonneg_left hrad (sq_nonneg b)
  have j := mul_le_mul_of_nonneg_left hr (sq_nonneg b)
  nlinarith
#print axioms bound_edge
#print axioms local_dual
#print axioms lower_window
end OrbTwo
end

noncomputable section
namespace OrbTwo
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

/-- Real parts of continuous linear functionals price every direction. -/
theorem disk {ι : Type} [Fintype ι] (r : ι → ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (d : ℂ)
    (ε R : ℝ) (he : 0 ≤ ε) (hd : ‖L d‖ ≤ R)
    (small : ∀ i, ‖r i‖ ≤ ε/2)
    (directions : ∀ f : StrongDual ℝ ℂ, ‖f‖*R ≤ ∑ i, max 0 (f (L (r i)))) :
    ∃ J : Finset ι, ‖d-∑ i ∈ J, r i‖ ≤ ε := by
  refine select r L d ε he small fun f => ?_
  exact (le_abs_self _).trans ((f.le_opNorm (L d)).trans
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (directions f)))

def feasible (P : Finset ℕ) (read : ℕ → ℂ) (W : Finset ℕ → ℝ)
    (d : ℂ) (N A b ε : ℝ) (J : Finset ℕ) :=
  J ⊆ P ∧ ‖d-∑ j ∈ J, read j‖ ≤ ε ∧ W J ≤ allowance N A b ‖d‖

/-- Select a single subset of the eligible indices, at the original weights.
The analytic construction must supply the library and its all-subcollections
bounds. The two-dimensional rounding never selects part of a triple. -/
theorem upper_window {ι : Type} [Fintype ι]
    (P : Finset ℕ) (read : ℕ → ℂ) (W E : Finset ℕ → ℝ) (d : ℂ)
    {N A b ε δ D Y R : ℝ} (hn : 0 < N) (ha : 1 ≤ A) (hb : 0 < b)
    (he : 0 ≤ ε) (hδ : 0 < δ) (hcharge : D*Y ≤ A)
    (T : ι → Finset ℕ) (inside : ∀ i, T i ⊆ P)
    (disjoint : Pairwise (fun i j => Disjoint (T i) (T j)))
    (L : ℂ ≃ₗ[ℝ] ℂ) (hd : ‖L d‖ ≤ R)
    (small : ∀ i, ‖∑ j ∈ T i, read j‖ ≤ ε/2)
    (directions : ∀ f : StrongDual ℝ ℂ,
      ‖f‖*R ≤ ∑ i, max 0 (f (L (∑ j ∈ T i, read j))))
    (matching : ∀ S : Finset ι, W (S.biUnion T) ≤ D*‖d‖*Y/(Real.sqrt N*b))
    (tail : ∀ S : Finset ι, E (S.biUnion T) ≤ D^2*‖d‖^2/(δ*depth N A*b^2)) :
    ∃ J : Finset ℕ, feasible P read W d N A b ε J ∧
      E J ≤ D^2/δ*scale N A b ‖d‖ := by
  obtain ⟨S,hS⟩ := disk (fun i => ∑ j ∈ T i, read j) L d ε R he hd small directions
  refine ⟨S.biUnion T,⟨?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact inside i hi
  · rw [sum_biUnion (fun i _ j _ hij => disjoint hij)]; exact hS
  · refine (matching S).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_of_eq (by ring : D*‖d‖*Y = D*Y*‖d‖)).trans
      (mul_le_mul_of_nonneg_right hcharge (norm_nonneg _))
  · refine (tail S).trans_eq ?_
    have dp := depth_pos hn ha
    unfold scale
    field_simp
    <;> ring

/-- A minimizing subset exists whenever the support argument supplies any
feasible subset. This result is intentionally about the nonempty case. -/
theorem best {P : Finset ℕ} {read : ℕ → ℂ} {W : Finset ℕ → ℝ} {d : ℂ} {N A b ε : ℝ}
    (E : Finset ℕ → ℝ) {L H : ℝ}
    (lower : ∀ J, feasible P read W d N A b ε J → L ≤ E J)
    (upper : ∃ J, feasible P read W d N A b ε J ∧ E J ≤ H) :
    ∃ J, feasible P read W d N A b ε J ∧ L ≤ E J ∧ E J ≤ H ∧
      ∀ K, feasible P read W d N A b ε K → E J ≤ E K := by
  let S := P.powerset.filter (feasible P read W d N A b ε)
  have mem (J : Finset ℕ) (h : feasible P read W d N A b ε J) : J ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  obtain ⟨K,hK,hH⟩ := upper
  obtain ⟨J,hJ,hmin⟩ := exists_min_image S E ⟨K,mem K hK⟩
  have hj := (mem_filter.mp hJ).2
  exact ⟨J,hj,lower J hj,(hmin K (mem K hK)).trans hH,fun I hI => hmin I (mem I hI)⟩

#print axioms disk
#print axioms upper_window
#print axioms best
end OrbTwo
end

noncomputable section
namespace OrbJoint.Data
open Filter Finset
open scoped Classical
set_option maxHeartbeats 1300000
variable (D : Data)

/-- One probe per triple, at the original weights. Even an arbitrary union
of complete triples has the required two bills. -/
def Library (C : ℝ) (j : Slot) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Finset ℕ) (r : Fin n → ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) (R : ℝ),
    (∀ i, T i ⊆ D.primes j ∧ (T i).card = 3) ∧
    Pairwise (fun i k => Disjoint (T i) (T k)) ∧
    ‖L (D.read j (D.primes j))‖ ≤ R ∧
    (∀ i, ‖r i‖ ≤ D.ε j/2) ∧
    (∀ f : StrongDual ℝ ℂ, ‖f‖*R ≤ ∑ i, max 0 (f (L (r i)))) ∧
    (∀ S : Finset (Fin n), D.read j (S.biUnion T) = ∑ i ∈ S, r i) ∧
    (∀ S : Finset (Fin n), D.W j (S.biUnion T) ≤ C*(D.c j/D.den j)) ∧
    (∀ S : Finset (Fin n), D.E j (S.biUnion T) ≤ C*(D.c j^2 / (D.b j^2*Real.sqrt (N j))))

theorem library_build {C : ℝ} (j : Slot) (h : D.Library C j) :
    ∃ J, D.good j J ∧ D.W j J+D.E j J ≤ C*D.bill j := by
  obtain ⟨n,T,r,L,R,inside,_,hd,small,dirs,read,hW,hE⟩ := h
  obtain ⟨S,hS⟩ := OrbTwo.disk r L (D.read j (D.primes j)) _ R (D.ep j) hd small dirs
  refine ⟨S.biUnion T,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact (inside i).1 hi
  · rw [read]; exact hS
  · rw [bill,mul_add]; exact add_le_add (hW S) (hE S)

/-- The only assumptions about a distribution of zeros here are the two
different signal alternatives, and the per-bin envelope. The constructor
needs the directional supply and bounds on all unions, not a selected subset. -/
theorem from_bins {CL : Prop} {C : ℝ} (cp : 0 < C)
    (empty : ∀ j, D.read j ∅ = 0 ∧ D.W j ∅ = 0 ∧ D.E j ∅ = 0)
    (transfer : ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k), ∀ J, D.good ⟨k,i⟩ J →
      D.c ⟨k,i⟩ - D.ε ⟨k,i⟩ ≤ C * D.den ⟨k,i⟩ * D.W ⟨k,i⟩ J)
    (central_signal : CL → ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k),
      0 ≤ D.t ⟨k,i⟩ → D.t ⟨k,i⟩ ≤ 1/u k → 1 ≤ C*(D.c ⟨k,i⟩ - D.ε ⟨k,i⟩))
    (peak : ¬ CL → ∃ a b : ℝ, a < b ∧ ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k),
      a ≤ D.t ⟨k,i⟩ → D.t ⟨k,i⟩ ≤ b → C * D.den ⟨k,i⟩ ≤ D.c ⟨k,i⟩ - D.ε ⟨k,i⟩)
    (construct : CL → ∀ᶠ k : ℕ in atTop, ∀ i : Fin (2^k),
      D.ε ⟨k,i⟩ < D.c ⟨k,i⟩ → D.Library C ⟨k,i⟩)
    (bins : CL → ∀ᶠ k : ℕ in atTop, ∀ j < 2^k, ∑ i ∈ D.bin k j, D.bill ⟨k,i⟩ ≤
      C/4*(D.q k*(1/2:ℝ)^j + (((k:ℝ)+1)/u k)*(1/(j+1:ℝ)))) :
    D.simultaneous ↔ CL ∧ Summable D.q := by
  refine D.joint_series (C:=C) ⟨cp,transfer,central_signal,peak,?_,?_⟩
  · intro cl
    filter_upwards [construct cl] with k hk i
    let j : Slot := ⟨k,i⟩
    by_cases e : D.ε j < D.c j
    · exact D.library_build j (hk i e)
    refine ⟨∅,⟨empty_subset _,?_⟩,?_⟩
    · change ‖D.read j (D.primes j) - D.read j ∅‖ ≤ _
      rw [(empty j).1,sub_zero]; exact le_of_not_gt e
    · change D.W j ∅ + D.E j ∅ ≤ C*D.bill j
      rw [(empty j).2.1,(empty j).2.2,zero_add]
      unfold bill c den b N
      positivity
  · intro cl
    filter_upwards [bins cl, tends.eventually (eventually_ge_atTop 16),eventually_ge_atTop 1]
      with k hk hu h1
    simpa only [show 4*(C/4) = C by ring] using D.aggregate hu h1 (by positivity : 0 ≤ C/4) hk

#print axioms library_build
#print axioms from_bins
end OrbJoint.Data
end

noncomputable section
namespace OrbJoint
open Finset
set_option maxHeartbeats 1200000

theorem logistic_delta {x y a : ℝ} (h : x ≤ y) (ha : a ≤ x) :
    logistic y - logistic x ≤ Real.exp (-a)*(y-x) := by
  rcases h.eq_or_lt with e|e
  · simp [e]
  have eq : logistic y - logistic x =
      (Real.exp (-x)*(1-Real.exp (-(y-x)))) /
      ((1+Real.exp (-y))*(1+Real.exp (-x))) := by
    unfold logistic
    field_simp
    have he : Real.exp (-x) * Real.exp (-(y-x)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [eq]
  have d := OrbFree.decay (sub_pos.mpr e)
  have s := d.2.trans (min_le_right _ _)
  have z : 0 ≤ 1-Real.exp (-(y-x)) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have b : 1 ≤ (1+Real.exp (-y))*(1+Real.exp (-x)) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Real.exp_pos _).le)
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact (div_le_self (mul_nonneg (Real.exp_pos _).le z) b).trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) s z (Real.exp_pos _).le)

theorem uniform_eq {v x : ℝ} (p : 0 < v) (h : |x| ≤ v) :
    uniform v x = 1/2+x/(2*v) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have lo : -(1/2) ≤ x/(2*v) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hi : x/(2*v) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [uniform,max_eq_right (by linarith : 0 ≤ 1/2+x/(2*v)),min_eq_right (by linarith)]

theorem quantile_spacing {M : ℕ} {v q : ℝ} (p : 0 < v) (ql : 0 ≤ q) (qh : q ≤ 1)
    (t : Fin M → ℝ) (ht : ∀ i, F q v (t i) = mid i)
    (i j : Fin M) (hi : |t i| ≤ v) (hj : |t j| ≤ v)
    {a : ℝ} (side : (a ≤ t i ∧ a ≤ t j) ∨ (t i ≤ -a ∧ t j ≤ -a)) :
    (i.val:ℝ)-j.val ≤ ((M:ℝ)*(q*Real.exp (-a)+(1-q)/(2*v)))*|t i-t j| := by
  have m : 0 < M := Nat.zero_lt_of_lt i.isLt
  have rp : 0 ≤ 1-q := by linarith
  have e : ((i.val:ℝ)-j.val) = M*(F q v (t i)-F q v (t j)) := by
    rw [ht,ht,mid,mid]
    field_simp
    <;> ring
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (t i) (t j) with h|h
  · exact (sub_nonpos.mpr (monotone p ql qh h)).trans (by positivity)
  have r : logistic (t i) - logistic (t j) ≤ Real.exp (-a)*(t i-t j) := by
    rcases side with r|r
    · exact logistic_delta h r.2
    have g := logistic_delta (neg_le_neg h) (by linarith [r.1] : a ≤ -t i)
    rw [reflect,reflect] at g
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h),F,F,uniform_eq p hi,uniform_eq p hj]
  have eq : (1-q)/(2*v)*(t i-t j) = (1-q)*(t i/(2*v)-t j/(2*v)) := by ring
  linarith [mul_le_mul_of_nonneg_left r ql]
#print axioms quantile_spacing
end OrbJoint
end


noncomputable section
namespace OrbProfile
open Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- H on the imaginary axis with a = 1/2. -/
def H (x : ℝ) := Complex.exp (Complex.I * (x:ℂ)) * (Real.sinc (x/2):ℂ)
theorem norm_H (x : ℝ) : ‖H x‖ = |Real.sinc (x/2)| := by
  simp [H,norm_mul,Complex.norm_exp]

theorem bounded (x : ℝ) : ‖H x‖ ≤ 1 := by rw [norm_H]; exact Real.abs_sinc_le_one _

theorem inverse (x : ℝ) (hx : x ≠ 0) : ‖H x‖ ≤ 2/|x| := by
  rw [norm_H,Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num)),abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 1/(|x|/2) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by ring

theorem envelope (x : ℝ) : ‖H x‖ ≤ 3/(1+|x|) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+|x|)]
  by_cases h : x = 0
  · subst x; norm_num [H]
  have h' := (le_div_iff₀ (abs_pos.mpr h)).mp (inverse x h)
  linarith [bounded x]

theorem gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ x : ℝ, δ ≤ |x| → ‖H x‖ ≤ r := by
  let a := min δ 4
  have ap : 0 < a := lt_min hδ (by norm_num)
  have h : Continuous (fun x : ℝ => |Real.sinc (x/2)|) :=
    (Real.continuous_sinc.comp (continuous_id.div_const 2)).abs
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (min_le_right δ 4))
    h.continuousOn
  have zp : 0 < z := ap.trans_le hz.1
  refine ⟨max (1/2) |Real.sinc (z/2)|,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) ?_,?_⟩
  · have z0 : z/2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero z0,abs_div,div_lt_one (abs_pos.mpr z0)]
    exact Real.abs_sin_lt_abs z0
  intro x hx
  rcases le_total 4 |x| with e|e
  · have hn := abs_pos.mp (hδ.trans_le hx)
    exact (inverse x hn).trans ((div_le_iff₀ (abs_pos.mpr hn)).mpr
      (by linarith : (2:ℝ) ≤ 1/2*|x|) |>.trans (le_max_left _ _))
  have w := hmax (show |x| ∈ Set.Icc a 4 from ⟨(min_le_left _ _).trans hx,e⟩)
  rw [norm_H]
  apply le_trans _ (le_max_right _ _)
  rcases le_total 0 x with h|h
  · simpa [abs_of_nonneg h] using w
  · simpa [abs_of_nonpos h,neg_div] using w

/-- A fixed-width central plateau, without invoking asymptotic equivalence. -/
theorem plateau {R t : ℝ} {N : ℕ} (hN : 1 ≤ (N:ℝ)) (hr : R^2 ≤ N)
    (ht : |t| ≤ R/Real.sqrt N) :
    Real.exp (-(R^2)/4) ≤ ‖H (-t)^N‖ := by
  have pn : (0:ℝ) < N := by linarith
  have a := (le_div_iff₀ (Real.sqrt_pos.mpr pn)).mp ht
  have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) a 2
  rw [mul_pow,sq_abs,Real.sq_sqrt pn.le] at h
  have h1 : t^2 ≤ 1 := le_of_mul_le_mul_right (by linarith : t^2*N ≤ 1*N) pn
  have sm : |(-t)/2| < Real.pi/2 := by
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_gt_three,sq_abs t]
  have g : Real.exp (-(t^2)/4) ≤ ‖H (-t)‖ := by
    rw [norm_H,show -(t^2)/4 = -(t^2/4) by ring,Real.exp_neg,← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans ?_
    refine le_trans ?_ ((Real.one_sub_sq_div_two_le_cos.trans (Real.cos_le_sinc sm)).trans (le_abs_self _))
    rw [div_le_iff₀ (by positivity : 0 < t^2/4+1)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]
  rw [norm_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le g N)
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith
#print axioms gap
#print axioms plateau


variable {I : Type}
/-- The bounds here are on the ordinates, separately from any prime readings. -/
structure Spectrum (I : Type) where
  γ : I → ℝ
  m : I → ℕ
  α : ℝ
  pos : 0 < α
  gap : ∀ i, 2*α ≤ |γ i|
  C : ℝ
  cp : 0 < C
  summable : ∀ t : ℝ, Summable fun i => (m i:ℝ)/(1+|γ i - t|)^2
  weight : ∀ t : ℝ, ∑' i, (m i:ℝ)/(1+|γ i - t|)^2 ≤ C*Real.log (3+|t|)

def Z (s : Spectrum I) (n : ℕ) (t : ℝ) : ℂ :=
  ∑' i, (s.m i:ℂ)*H (s.γ i - t)^n

theorem major (s : Spectrum I) {n : ℕ} (hn : 2 ≤ n) {t r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖H (s.γ i-t)‖ ≤ r) :
    ‖Z s n t‖ ≤ (9*r^(n-2))*(s.C * Real.log (3+|t|)) := by
  let f (i : I) := (s.m i:ℂ)*H (s.γ i-t)^n
  let g (i : I) := (s.m i:ℝ)/(1+|s.γ i-t|)^2
  have h1 (i : I) : ‖f i‖ ≤ 9*r^(n-2) * g i := by
    unfold f g
    rw [norm_mul,Complex.norm_natCast,norm_pow]
    conv_lhs => rhs; rw [show n = n-2+2 by omega,pow_add]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h i) (n-2))
        (pow_le_pow_left₀ (norm_nonneg _) (envelope _) 2) (by positivity) (by positivity))
      (by positivity : 0 ≤ (s.m i:ℝ)))
    rw [div_pow]; exact le_of_eq (by ring)
  have sg := (s.summable t).mul_left (9*r^(n-2))
  have sf := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h1 sg
  refine (norm_tsum_le_tsum_norm sf).trans ((sf.tsum_le_tsum h1 sg).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (s.weight t) (by positivity)

def central (n : ℕ) (t : ℝ) : ℂ := (1/2)*H (-t)^n
def Rapid (f : ℕ → ℝ → ℂ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.sqrt n →
    ‖f n t‖ ≤ C/(n:ℝ)^L

/-- D is the corrected prime power reading and sq is the square contribution.
    The contour estimate and fixed-field prime estimates enter separately. -/
structure Inputs (s : Spectrum I) (d D sq higher : ℕ → ℝ → ℂ) : Prop where
  split : ∀ n t, d n t = -D n t + sq n t + higher n t
  contour : Rapid (fun n t => D n t + Z s n t)
  squares : Rapid (fun n t => sq n t - central n t)
  powers : Rapid higher

variable {s : Spectrum I} {d D sq higher : ℕ → ℝ → ℂ}
theorem profile (h : Inputs s d D sq higher) :
    Rapid (fun n t => d n t - (central n t + Z s n t)) := by
  intro L
  obtain ⟨a,ha,hA⟩ := h.contour L
  obtain ⟨b,hb,hB⟩ := h.squares L
  obtain ⟨c,hc,hC⟩ := h.powers L
  refine ⟨a+b+c,by positivity,?_⟩
  filter_upwards [hA,hB,hC] with n x y z t ht
  rw [h.split,show -D n t + sq n t + higher n t - (central n t + Z s n t) =
    -(D n t+Z s n t)+(sq n t-central n t)+higher n t by ring,add_div,add_div]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (y t ht))) (z t ht))
  rw [norm_neg]; exact x t ht

theorem profile_upper (h : Inputs s d D sq higher) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.sqrt n →
      ‖d n t‖ ≤ B*Real.log (3+|t|) := by
  obtain ⟨C,hC,Htail⟩ := profile h 0
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have cp := s.cp
  refine ⟨(C+1)/Real.log 3 + 9*s.C,by positivity,?_⟩
  filter_upwards [Htail,eventually_ge_atTop 2] with n hN hn t ht
  have e := hN t ht
  rw [pow_zero,div_one] at e
  have ct : ‖central n t‖ ≤ 1 := by
    rw [central,norm_mul,norm_pow]
    norm_num
    nlinarith [pow_le_one₀ (norm_nonneg (H (-t))) (bounded (-t)) (n:=n)]
  have z := major s hn zero_le_one (t:=t) (fun _ => bounded _)
  rw [one_pow,mul_one] at z
  have w := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<3)
    (le_add_of_nonneg_right (abs_nonneg t))) (by positivity : 0 ≤ (C+1)/Real.log 3)
  rw [div_mul_cancel₀ _ h3.ne'] at w
  linarith [norm_sub_norm_le (d n t) (central n t + Z s n t),norm_add_le (central n t) (Z s n t)]
#print axioms major
#print axioms profile
#print axioms profile_upper


theorem isolated (s : Spectrum I) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ s.α → ‖Z s n t‖ ≤ 1/(n:ℝ)^L := by
  obtain ⟨r,rp,rt,bound⟩ := gap s.pos
  have cp := s.cp
  have a := s.pos
  let B := 9 * (s.C * Real.log (3+s.α)) / r^2
  have Bp : 0 < B := by
    have := Real.log_pos (by linarith : 1 < 3+s.α)
    unfold B; positivity
  have H := tendsto_pow_const_mul_const_pow_of_lt_one L rp.le rt
  filter_upwards [H.eventually (gt_mem_nhds (show 0 < 1/B by positivity)),eventually_ge_atTop 2]
    with n hn hn2 t ht
  have ng (i : I) : s.α ≤ |s.γ i-t| := by
    have he := abs_add_le (s.γ i-t) t
    rw [sub_add_cancel] at he
    linarith [s.gap i]
  refine (major s hn2 rp.le (fun i => bound _ (ng i))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity : 0 < 3+|t|) (by linarith : 3+|t| ≤ 3+s.α)) cp.le)
    (by positivity : 0 ≤ 9*r^(n-2))).trans ?_
  have hn0 : 0 < n := by omega
  change (n:ℝ)^L * r^n < 1/B at hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^L)]
  refine le_trans (le_of_eq ?_) ((lt_div_iff₀ Bp).mp hn).le
  rw [show r^n = r^(n-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hn2]]
  unfold B
  field_simp

theorem near (h : Inputs s d D sq higher) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R/Real.sqrt n → B ≤ ‖d n t‖ := by
  let b := Real.exp (-(R^2)/4) / 4
  have bp : 0 < b := by unfold b; positivity
  obtain ⟨C,cp,error⟩ := profile h 1
  have sp := s.pos
  refine ⟨b,bp,?_⟩
  filter_upwards [error, isolated s 1, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((C+1)/b)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((R/s.α)^2)), tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (R^2)),eventually_ge_atTop 1]
    with n he hz late far hn hn1 t ht
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : 0 < (n:ℝ) := by linarith
  have h2 := (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp ht
  have h3 := Real.sq_sqrt hp.le
  have x : |t| ≤ Real.sqrt n := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    nlinarith
  have y : |t| ≤ s.α := by
    have hg : R/s.α ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
    have ha := (div_le_iff₀ sp).mp hg
    exact le_of_mul_le_mul_right (by linarith : |t| *Real.sqrt n ≤ s.α * Real.sqrt n)
      (Real.sqrt_pos.mpr hp)
  have z := hz t y
  have e := he t x
  rw [pow_one] at z e
  have tiny : C/n + 1/n ≤ b := by
    rw [← add_div,div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ bp).mp late
  have big : 2*b ≤ ‖central n t‖ := by
    rw [central,norm_mul]
    norm_num
    unfold b
    have ph := plateau h1 hn ht
    rw [norm_pow] at ph
    linarith
  have sub := norm_sub_norm_le (central n t + Z s n t) (d n t)
  rw [norm_sub_rev] at sub
  have add := norm_sub_norm_le (central n t) (central n t+Z s n t)
  rw [sub_add_cancel_left,norm_neg] at add
  linarith
#print axioms isolated
#print axioms near
end OrbProfile
end


noncomputable section
namespace OrbProfile
open Real
set_option maxHeartbeats 1200000

theorem single_decay (x : ℝ) : ‖H x‖^2 * (1+x^2/256) ≤ 1 := by
  rcases le_total |x| 4 with e|e
  · have a : |x/4| ≤ 1 := by rw [abs_div]; norm_num; linarith
    have eq : Real.sinc (x/2) = Real.sinc (x/4)*Real.cos (x/4) := by
      by_cases h : x = 0
      · simp [h]
      rw [Real.sinc_of_ne_zero (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0)),
        Real.sinc_of_ne_zero (div_ne_zero h (by norm_num : (4:ℝ) ≠ 0)),
        show Real.sin (x/2) = 2*Real.sin (x/4)*Real.cos (x/4) by
          rw [← Real.sin_two_mul]; congr 1; ring]
      ring
    have p : 0 ≤ Real.cos (x/4) := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x/4),
        pow_le_pow_left₀ (abs_nonneg _) a 2,sq_abs (x/4)]
    have bound : ‖H x‖ ≤ Real.cos (x/4) := by
      rw [norm_H,eq,abs_mul,abs_of_nonneg p]
      exact mul_le_of_le_one_left p (Real.abs_sinc_le_one _)
    have ck := Real.cos_le_one_sub_mul_cos_sq (a.trans (by linarith [Real.pi_gt_three]))
    have pi : 1/8 ≤ 2/Real.pi^2 := by
      rw [le_div_iff₀ (by positivity : 0 < Real.pi^2)]
      nlinarith [Real.pi_lt_four,Real.pi_pos]
    have g : ‖H x‖^2 ≤ 1-x^2/128 := by
      nlinarith [mul_le_mul_of_nonneg_right pi (sq_nonneg (x/4)),
        mul_le_of_le_one_right (norm_nonneg (H x)) (bounded x)]
    refine (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ 1+x^2/256)).trans ?_
    nlinarith [sq_nonneg x,sq_nonneg (x^2)]
  · have h : 0 < |x| := by linarith
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (inverse x (abs_pos.mp h)) 2) (by positivity : 0 ≤ 1+x^2/256)).trans ?_
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < |x|^2)]
    nlinarith [sq_abs x]

/-- Reserve four groups of powers, giving a summable majorant after sampling. -/
theorem rational_decay (x : ℝ) {m n : ℕ} (hn : 4*m ≤ n) :
    ‖H x ^ n‖ ≤ 1 / (1+(m:ℝ)*x^2/256)^2 := by
  have a : 1+(m:ℝ)*x^2/256 ≤ (1+x^2/256)^m := by
    rw [mul_div_assoc]
    exact one_add_mul_le_pow (by nlinarith : (-2:ℝ) ≤ x^2/256) m
  rw [norm_pow,le_div_iff₀ (by positivity : 0 < (1+(m:ℝ)*x^2/256)^2)]
  refine (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) (bounded x) hn)
    (pow_le_pow_left₀ (by positivity) a 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [show 4*m = 2*m*2 by ring,pow_mul _ (2*m) 2,pow_mul _ 2 m,← mul_pow,← mul_pow]
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (single_decay x))

#print axioms rational_decay
end OrbProfile
end

noncomputable section
namespace OrbProfile
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {M : ℕ}

/-- A short interval hits at most one sample plus the interval length
    times the reciprocal spacing. -/
theorem short {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (diam : ∀ i ∈ S, ∀ j ∈ S, |t i - t j| ≤ 1/u) :
    (S.card:ℝ) ≤ 1+B/u := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  let a := S.min' h
  have ma : a ∈ S := min'_mem S h
  have bound (i) (hi : i ∈ S) : ((i.val:ℝ)-a.val) ≤ B/u :=
    (spacing i hi a ma).trans ((mul_le_mul_of_nonneg_left (diam i hi a ma) hb).trans_eq (by ring))
  have key (i) (hi : i ∈ S) : a.val ≤ i.val := min'_le S i hi
  have cap : S.card ≤ (range (⌊B/u⌋₊+1)).card := by
    apply card_le_card_of_injOn (fun i : Fin M => i.val - a.val)
    · intro i hi
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [Nat.cast_sub (key i hi)]
      exact bound i hi
    · intro i hi j hj he
      have := key i hi
      have := key j hj
      exact Fin.ext (by dsimp at he; omega)
  rw [card_range] at cap
  exact (Nat.cast_le.mpr cap).trans (by push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ B/u)])

def shell (u a : ℝ) (t : Fin M → ℝ) (i : Fin M) := ⌊u*|a-t i|⌋₊

theorem shell_size {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (k : ℕ) :
    ((S.filter (fun i => shell u a t i = k)).card:ℝ) ≤ 2*(1+B/u) := by
  let A := S.filter (fun i => shell u a t i = k)
  have mem (i) (hi : i ∈ A) : i ∈ S ∧ (k:ℝ) ≤ u*|a-t i| ∧ u*|a-t i| < k+1 := by
    obtain ⟨h,e⟩ := mem_filter.mp hi
    rw [← e]
    exact ⟨h,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have side (p : Fin M → Prop) [DecidablePred p]
      (same : ∀ i j, p i → p j → (t i ≤ a ∧ t j ≤ a) ∨ (a ≤ t i ∧ a ≤ t j)) :
      ((A.filter p).card:ℝ) ≤ 1+B/u := by
    refine short hu hb t _ (fun i hi j hj =>
      spacing i (mem i (mem_filter.mp hi).1).1 j (mem j (mem_filter.mp hj).1).1) ?_
    intro i hi j hj
    obtain ⟨ii,pi⟩ := mem_filter.mp hi
    obtain ⟨jj,pj⟩ := mem_filter.mp hj
    obtain ⟨_,li,ri⟩ := mem i ii
    obtain ⟨_,lj,rj⟩ := mem j jj
    rw [le_div_iff₀ hu,show |t i-t j| *u = |(t i-t j)*u| by rw [abs_mul,abs_of_pos hu],abs_le]
    rcases same i j pi pj with ⟨x,y⟩|⟨x,y⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr x)] at li ri
      rw [abs_of_nonneg (sub_nonneg.mpr y)] at lj rj
      constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr x)] at li ri
      rw [abs_of_nonpos (sub_nonpos.mpr y)] at lj rj
      constructor <;> linarith
  change (A.card:ℝ) ≤ _
  have eq := card_filter_add_card_filter_not (s:=A) (fun i => t i ≤ a)
  have e := congrArg (fun x : ℕ => (x:ℝ)) eq
  rw [Nat.cast_add] at e
  linarith [side (fun i => t i ≤ a) (fun i j hi hj => Or.inl ⟨hi,hj⟩),
    side (fun i => ¬ t i ≤ a) (fun i j hi hj => Or.inr ⟨le_of_not_ge hi,le_of_not_ge hj⟩)]

theorem layer (a : ℝ) {u : ℝ} (hu : 0 < u) (t : Fin M → ℝ)
    (i : Fin M) {n : ℕ} (hn : 8 ≤ n) (hm : u^2 ≤ n) :
    ‖H (a - t i)^n‖ ≤ 8192*(1/((shell u a t i:ℝ)+1)-1/((shell u a t i:ℝ)+2)) := by
  let k := (shell u a t i:ℝ)
  let m := n/4
  have nn : 4*m ≤ n := by unfold m; omega
  have lo : u^2 ≤ 8*(m:ℝ) := hm.trans (by exact_mod_cast (by unfold m; omega : n ≤ 8*m))
  have kp : 0 ≤ k := by unfold k; positivity
  have h : k ≤ u*|a-t i| := Nat.floor_le (by positivity)
  have g := pow_le_pow_left₀ kp h 2
  rw [mul_pow,sq_abs] at g
  have v := g.trans (mul_le_mul_of_nonneg_right lo (sq_nonneg _))
  refine (rational_decay _ nn).trans ?_
  change _ ≤ 8192*(1/(k+1)-1/(k+2))
  rw [show 1/(k+1)-1/(k+2) = 1/((k+1)*(k+2)) by field_simp; ring,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  have c : 0 ≤ (m:ℝ)*(a-t i)^2/256 := by positivity
  nlinarith [sq_nonneg (k-1),sq_nonneg ((m:ℝ)*(a-t i)^2/256)]

theorem sample_bound {u B : ℝ} (hu : 0 < u) (hb : 0 ≤ B) (t : Fin M → ℝ)
    (S : Finset (Fin M)) (spacing : ∀ i ∈ S, ∀ j ∈ S, (i.val:ℝ) - j.val ≤ B*|t i - t j|)
    (a : ℝ) (n : Fin M → ℕ) (hn : ∀ i, 8 ≤ n i) (hm : ∀ i, u^2 ≤ n i) :
    ∑ i ∈ S, ‖H (a-t i)^(n i)‖ ≤ 16384*(1+B/u) := by
  let L := S.sup (shell u a t)+1
  have hl : ∀ i ∈ S, shell u a t i ∈ range L :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  let w (k : ℕ) := 1/((k:ℝ)+1)
  have dec (k : ℕ) : 0 ≤ w k - w (k+1) := by
    unfold w; push_cast
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [← sum_fiberwise_of_maps_to hl]
  calc
    _ ≤ ∑ k ∈ range L, (16384*(1+B/u))*(w k - w (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      let X := S.filter (fun i => shell u a t i = k)
      calc
        _ ≤ ∑ _i ∈ X, 8192*(w k - w (k+1)) := by
          refine sum_le_sum fun i hi => ?_
          have g := layer a hu t i (hn i) (hm i)
          rw [(mem_filter.mp hi).2] at g
          simpa [w,show (2:ℝ) = 1+1 by norm_num,add_assoc] using g
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (shell_size hu hb t S spacing a k)
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 8192) (dec k))).trans_eq (by ring)
    _ ≤ _ := by
      have tele : ∑ k ∈ range L, (w k - w (k+1)) = w 0 - w L := by
        rw [sum_sub_distrib,← neg_sub (w L) (w 0),← sum_range_sub w L,sum_sub_distrib,neg_sub]
      rw [← mul_sum,tele]
      apply mul_le_of_le_one_right (by positivity)
      have : 0 ≤ w L := by unfold w; positivity
      simpa [w] using (sub_le_self (w 0) this)
#print axioms short
#print axioms shell_size
#print axioms layer
#print axioms sample_bound
end OrbProfile
end



