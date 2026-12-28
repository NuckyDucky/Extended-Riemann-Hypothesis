import OrbFace
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split

/-! ## Price of a transformed copy and a compensating wire -/
namespace OrbArithmetic
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
noncomputable section
set_option linter.concreteInstances false
attribute [local implicit_reducible] Bose.addRows Bose.addTaps Bose.addTap Bose.setLabel

variable {F L X R : Type} [Field F] [CommRing R] [Finite X] [Finite L]

open MvPowerSeries in
lemma coeff_univar (p : _root_.Polynomial F) (d : Unit →₀ ℕ) :
    coeff d (Polynomial.eval₂RingHom (C : F →+* MvPowerSeries Unit F) (MvPowerSeries.X ()) p) =
      p.coeff (d ()) := by
  let n := p.natDegree + d () + 1
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree < n by unfold n; omega)]
  rw [map_sum,map_sum,Finset.sum_eq_single_of_mem (d ()) (Finset.mem_range.mpr
    (show d () < n by unfold n; omega))]
  · simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      Polynomial.eval₂_X,coeff_C_mul,coeff_X_pow]
    rw [← Finsupp.unique_single d,ite_eq_left rfl,mul_one]
  · intro i _ hi
    simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      Polynomial.eval₂_X,coeff_C_mul,coeff_X_pow]
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hi (by rw [h,Finsupp.single_eq_same]))),mul_zero]

open MvPowerSeries in
lemma coeff_affine (x : F) (k : ℕ) (d : Unit →₀ ℕ) :
    coeff d ((C x - MvPowerSeries.X ()) ^ k : MvPowerSeries Unit F) =
      ((Polynomial.C x - Polynomial.X)^k).coeff (d ()) := by
  have h := coeff_univar ((Polynomial.C x - Polynomial.X)^k) d
  rw [map_pow,map_sub] at h
  simpa only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X] using h

def joint (T : Bose R L X) (r a : Pair) (u : Signal R L Unit) :=
  (T.addRows (fun _ : Unit => r)).addTap a (Signal.rename Sum.inr u)

def row {I : Type} : Deg (X ⊕ Unit) I →+ ℕ where
  toFun d := d.1 (.inr ())
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Finite L] in
lemma coeff_joint (T : Bose R L X) (P : Pricing R F) (r a : Pair)
    (u : Signal R L Unit) (l : L) (i : Deg (X ⊕ Unit) T.I) (k : ℕ) :
    (joint T r a u).entry P 1 l (splitTap.symm (i,k)) =
      T.entry P 1 l (splitRows i).1 *
        MvPowerSeries.coeff (splitRows i).2 (Bose.series P l u ^ k) := by
  obtain ⟨⟨j,n⟩,rfl⟩ := splitRows.symm.surjective i
  rw [AddEquiv.apply_symm_apply]
  simp only [joint,entry,splitTap_symm,splitRows_symm,
    powers_addTap,powers_addRows,map_mul,map_pow,series_rename,Pi.one_apply,one_mul]
  rw [← map_pow]
  exact SeriesBlocks.coeff_block_mul j.1 n (series P l (T.powers j.2)) (series P l u ^ k)

lemma target_wire [Bose.Law] (T : Bose R L X) (P : Pricing R F)
    {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (joint T r a (Signal.var ())).press P t =
      T.press P t + (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  have e := (Bose.Law.at_scale P ht).press_addModel T (fun _ : Unit => r)
    (fun _ : Unit => a) (fun _ _ => 1) 1
  rw [(Bose.Law.at_scale P ht).wire _ _ h,map_one] at e
  simpa only [joint,Bose.addTap,Signal.lin,Fintype.sum_unique,one_smul,
    Signal.rename_var] using e

def wire (s r : Plane) (a b t : ℝ) :=
  ‖s-r‖ * Real.log (1 / (1 - Real.exp ((-a-b) / t / ‖s-r‖)))

theorem wire_copy [Bose.Law] (T : Bose R L X) (P : Pricing R F)
    (hp : ∀ x, P.v x ≤ 1)
    {t : ℝ} (ht : 0 < t) (r s : Plane) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z : L → R) (S : Finset F) (hz : ∀ l, P.map (z l) ∈ S) (f : F → ℕ) :
    (T.setLabel (T.label ⊔ View.copy s (f ∘ P.map ∘ z))).press P t +
        (wire s r (S.card * a) b t : ℝ) ≤
      (joint T ⟨r,b⟩ ⟨s,-a⟩ (Signal.C z - Signal.var ())).press P t +
        (S.card * a / t : ℝ) := by
  let W := T.setLabel (T.label ⊔ View.copy s (f ∘ P.map ∘ z))
  let U := joint T ⟨r,b⟩ ⟨s,-a⟩ (Signal.C z - Signal.var ())
  let D := joint W ⟨r,b⟩ ⟨s,-(S.card * a)⟩ (Signal.var ())
  have hval : D.press P t = W.press P t + (wire s r (S.card * a) b t : ℝ) :=
    target_wire W P ht _ _ (show -(S.card * a) < b from
      (neg_nonpos.mpr (by positivity)).trans_lt hb)
  rw [← hval,← table_pressure,← table_pressure]
  refine read_face (Y := X ⊕ Unit) (I := T.I) P.price hp (U.table P t 1) (D.table P t 1) (P.map ∘ z) S f
    (fun l i => T.entry P 1 l (splitRows i).1) row hz rfl rfl (by funext i; cases i <;> rfl) ?_ ?_ ?_
  · intro l i k
    change U.entry P 1 l (splitTap.symm (i,k)) = _
    unfold U
    rw [coeff_joint,map_sub,series_C,series_var,coeff_affine]
    rfl
  · intro l i k
    change D.entry P 1 l (splitTap.symm (i,k)) = _
    unfold D
    rw [coeff_joint,series_var,MvPowerSeries.coeff_X_pow]
    have he : (splitRows i).2 = Finsupp.single () k ↔ row i = k := by
      rw [Finsupp.ext_iff,Unique.forall_iff,Finsupp.single_eq_same]
      rfl
    simp only [he,mul_ite,mul_one,mul_zero]
    rfl
  · intro i k d h
    change D.score t (splitTap.symm (i,d)) ≤ U.score t (splitTap.symm (i,k)) + _
    unfold D U joint
    rw [score_addTap,score_addTap]
    have hh : (k:ℝ) ≤ S.card * (d+1 : ℝ) := by exact_mod_cast h
    change (T.addRows (fun _ : Unit => (⟨r,b⟩ : Pair))).score t i +
      d * -(S.card * a) / t ≤ _ + k * -a / t + _
    rw [add_assoc,← add_div]
    exact add_le_add_right (div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_right hh ha.le]) ht.le) _

#print axioms wire_copy
end
end OrbArithmetic
