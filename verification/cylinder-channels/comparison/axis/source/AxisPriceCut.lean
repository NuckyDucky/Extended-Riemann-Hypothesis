/-
Definitions of tensor operations and place valuations from OpenAI math,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The count cutoff is motivated by Price/Height/Amp.lean. This construction
uses recursion on layouts and an arbitrary real cutoff at every stage.
-/
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# A recursive finite-place cutoff

At each step combine the old cuts at k and k-1, without enumerating words.
Both error and cost estimates are propagated by the same recurrence.
At finite places only negative rates pay a penalty.
-/
namespace FieldTarget.AxisPrice

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open NumberField Real

noncomputable section

def fee (S : Finset Plane) : ℝ := Flat.width S * log 2

variable {K X Y : Type} [Field K] [Finite X] [Finite Y] {C : ColdPrice K}
  {S : Finset Plane} {L : Layout Plane X} {T Z : X → K} {h g : ℝ}

theorem fee_nonneg (C : ColdPrice K) (hs : S.Nonempty) : 0 ≤ fee S :=
  mul_nonneg (C.width_nonneg _ hs) (log_nonneg (by norm_num))

theorem smul_price (C : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T : X → K) : C.val L (c • T) = C.val L T := by
  rw [C.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

theorem price_le (C : ColdPrice K) (L : Layout Plane X) (c : K) (T : X → K) :
    C.val L (c • T) ≤ C.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  exact (smul_price C L hc T).le

private lemma arch_add (w : InfinitePlace K) (U V : Y → K) :
    archEu w (U + V) ≤ archEu w U + archEu w V := by
  simpa [Fin.sum_univ_succ] using archEu_sum_le w Finset.univ ![U,V]

variable [NumberField K] {r : Place K → ℝ} {D : ℝ}

/-- At finite places where the rate is nonnegative the error estimate
does not deteriorate under a cutoff. -/
def loss (r : Place K → ℝ) (v : Place K) : ℝ :=
  match v with
  | .fin _ => max 0 (-r v)
  | .inf _ => 0

/-- Data at a single depth. The approximant varies with the real cutoff k. -/
structure Stage (C : ColdPrice K) (S : Finset Plane) (r : Place K → ℝ)
    (h g D : ℝ) (n : ℕ) (R : Layout Plane Y) (V : Y → K) (U : ℝ → Y → K) : Prop where
  sites : R.supp ⊆ S
  integral (x : Y) : IsIntegral ℤ (V x)
  price : C.val R V = ↑((n:ℝ) * h)
  arch (w : InfinitePlace K) : archEu w V ≤ exp (n * r (.inf w))
  cheap (k : ℝ) : C.val R (U k) ≤ ↑(n * (h + 2 * fee S) - k * g)
  growth (k : ℝ) (w : InfinitePlace K) :
    archEu w (U k) ≤ exp (n * (r (.inf w) + D + log 2))
  finite (k : ℝ) (v : FinPlace K) (x : Y) :
    v.abv ((V - U k) x) ≤ exp (n * r (.fin v) + k * loss r (.fin v))

private lemma start (hL : L.supp ⊆ S) (hp : C.val L T = ↑h) (hg : 0 ≤ g)
    (r : Place K → ℝ) (D : ℝ) :
    Stage C S r h g D 0 (L.pow 0) (tpow T 0) (fun k => if k ≤ 0 then tpow T 0 else 0) := by
  have p : C.val (L.pow 0) (tpow T 0) = ↑((0:ℝ) * h) := by
    rw [C.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul, Nat.cast_zero]
  refine ⟨(L.supp_pow 0).trans hL, fun x => ?_, by simpa using p,
    fun w => ?_, fun k => ?_, fun k w => ?_, fun k v x => ?_⟩
  · simp
    exact isIntegral_one
  · simp [archEu_tpow]
  · split
    next hk =>
      rw [p, WithBot.coe_le_coe, Nat.cast_zero, zero_mul, zero_mul]
      linarith only [mul_nonpos_of_nonpos_of_nonneg hk hg]
    next => simp
  · split <;> simp [archEu_tpow]
  · split
    next => simp; positivity
    next hk =>
      simp only [sub_zero, tpow_apply, Finset.univ_eq_empty, Finset.prod_empty,
        map_one, Nat.cast_zero, zero_mul, zero_add, one_le_exp_iff]
      exact mul_nonneg (not_le.mp hk).le (le_max_left ..)

private lemma step {n : ℕ} {R : Layout Plane Y} {V : Y → K} {U : ℝ → Y → K}
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : C.val L T = ↑h)
    (he : C.val L (T-Z) ≤ ↑(h + fee S)) (hz : C.val L Z ≤ ↑(h-g))
    (hf : ∀ (v : FinPlace K) x, v.abv ((T-Z) x) ≤ exp (r (.fin v)))
    (ha : ∀ w, archEu w T ≤ exp (r (.inf w)))
    (hw : ∀ w, max (archEu w (T-Z)) (archEu w Z) ≤ exp (r (.inf w) + D))
    (prev : Stage C S r h g D n R V U) :
    Stage C S r h g D (n+1) (L.prod R) (tmul T V)
      (fun k => tmul (T-Z) (U k) + tmul Z (U (k-1))) := by
  have supp := (L.supp_prod R).trans (Set.union_subset hL prev.sites)
  refine ⟨supp, fun x => (hi x.1).mul (prev.integral x.2), ?_, fun w => ?_,
    fun k => ?_, fun k w => ?_, fun k v x => ?_⟩
  · rw [C.val_tmul, hp, prev.price, ← WithBot.coe_add, WithBot.coe_eq_coe, Nat.cast_succ]
    ring
  · rw [archEu_tmul, Nat.cast_succ, add_mul, one_mul, add_comm, exp_add]
    exact mul_le_mul (ha w) (prev.arch w) (archEu_nonneg ..) (exp_pos _).le
  · let b := h + fee S + (n * (h + 2 * fee S) - k * g)
    have first : C.val (L.prod R) (tmul (T-Z) (U k)) ≤ ↑b := by
      rw [C.val_tmul]
      exact (add_le_add he (prev.cheap k)).trans_eq (WithBot.coe_add ..).symm
    have second : C.val (L.prod R) (tmul Z (U (k-1))) ≤ ↑b := by
      rw [C.val_tmul]
      refine (add_le_add hz (prev.cheap (k-1))).trans ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      dsimp only [b]
      linarith only [fee_nonneg C hs]
    refine (C.val_add_le hs supp _ _).trans ((add_le_add (max_le first second) le_rfl).trans_eq ?_)
    rw [← WithBot.coe_add, WithBot.coe_eq_coe, Nat.cast_succ]
    unfold b fee
    ring
  · obtain ⟨a,b⟩ := max_le_iff.mp (hw w)
    refine (arch_add w _ _).trans ?_
    rw [archEu_tmul, archEu_tmul]
    refine (add_le_add (mul_le_mul a (prev.growth k w) (archEu_nonneg ..) (exp_pos _).le)
      (mul_le_mul b (prev.growth (k-1) w) (archEu_nonneg ..) (exp_pos _).le)).trans_eq ?_
    rw [← two_mul, ← exp_add, Nat.cast_succ, add_mul, one_mul, exp_add _ (_ + log 2),
      exp_add _ (log 2), exp_log (by norm_num)]
    rw [exp_add]
    ring
  · have zv (y : X) : v.abv (Z y) ≤ exp (r (.fin v) + loss r (.fin v)) := by
      rw [show Z y = T y + -((T-Z) y) by simp]
      refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
      · exact ((FinPlace.isIntegral_iff _).mp (hi y) v).trans
          (one_le_exp_iff.mpr (neg_le_iff_add_nonneg'.mp (le_max_right ..)))
      rw [map_neg_eq_map]
      exact (hf v y).trans (exp_le_exp.mpr (le_add_of_nonneg_right (le_max_left ..)))
    have e :
        (tmul T V - (tmul (T-Z) (U k) + tmul Z (U (k-1)))) x =
        (T-Z) x.1 * (V - U k) x.2 + Z x.1 * (V - U (k-1)) x.2 := by
      simp only [Pi.sub_apply, Pi.add_apply, tmul_apply]
      ring
    rw [e]
    refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
    · rw [map_mul]
      refine (mul_le_mul (hf v _) (prev.finite k v _) (v.abv.nonneg _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add, Nat.cast_succ]
      congr 1
      ring
    · rw [map_mul]
      refine (mul_le_mul (zv _) (prev.finite (k-1) v _) (v.abv.nonneg _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add, Nat.cast_succ]
      congr 1
      ring

/-- Real cutoffs are available simultaneously, without rounding. -/
theorem stages (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hp : C.val L T = ↑h)
    (hg : 0 ≤ g) (hz : C.val L Z ≤ ↑(h-g))
    (hf : ∀ (v : FinPlace K) x, v.abv ((T-Z) x) ≤ exp (r (.fin v)))
    (ha : ∀ w, archEu w T ≤ exp (r (.inf w)))
    (hw : ∀ w, max (archEu w (T-Z)) (archEu w Z) ≤ exp (r (.inf w) + D))
    (n : ℕ) : ∃ (Y : Type) (_ : Finite Y) (R : Layout Plane Y) (V : Y → K) (U : ℝ → Y → K),
      Stage C S r h g D n R V U := by
  induction n with
  | zero => exact ⟨_, inferInstance, _, _, _, start hL hp hg r D⟩
  | succ n ih =>
    obtain ⟨Y, _, R, V, U, prev⟩ := ih
    have he : C.val L (T-Z) ≤ ↑(h + fee S) := by
      rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
      exact (C.val_add_le hs hL ..).trans (add_le_add
        (max_le hp.le ((price_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr
          (sub_le_self _ hg))))) le_rfl)
    exact ⟨_, inferInstance, _, _, _, step hs hL hi hp he hz hf ha hw prev⟩

end
end FieldTarget.AxisPrice

#print axioms FieldTarget.AxisPrice.fee
#print axioms FieldTarget.AxisPrice.fee_nonneg
#print axioms FieldTarget.AxisPrice.smul_price
#print axioms FieldTarget.AxisPrice.price_le
#print axioms FieldTarget.AxisPrice.loss
#print axioms FieldTarget.AxisPrice.Stage
#print axioms FieldTarget.AxisPrice.stages
