import AxisReflectionScalar
import OrbitBits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can
import Mathlib.Tactic.FieldSimp

/-!
# Lifting a common Boolean split to every integral coordinate

All slots use the same two scalar alphabets, independent of input height.
The signed expansion of OrbitBits supplies the coefficients. The target is
the Binary interface of OpenAI math, Reflection/Fan/Splitting, revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/
namespace FieldTarget.AxisReflection
open Real NumberField Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis Birth
noncomputable section
open scoped Classical

/-- The two geometry estimates needed by the arithmetic lift. -/
structure Small (Q : ℝ) (A B : Cell) : Prop where
  span (U : Cell) : (U ⊔ B).width - U.width ≤ 20*Q^210
  leak (U : Cell) : (U ⊔ A).width + (U ⊔ B).width - U.width -
    ((U ⊔ A) ⊔ (U ⊔ B)).width ≤ 36/Q^190

private theorem size {Q : ℝ} (hq : 10000 ≤ Q) :
    ∃ L : ℕ, 0 < L ∧ log L ≤ 401*log Q ∧ log ((L:ℝ)+1) - log L ≤ 1/Q^400 := by
  have h1 : 1 ≤ Q := by linarith
  have h0 := zero_lt_one.trans_le h1
  let L := ⌈Q^400⌉₊
  have hl : Q^400 ≤ (L:ℝ) := Nat.le_ceil _
  have hp := (pow_pos h0 400).trans_le hl
  refine ⟨L,Nat.cast_pos.mp hp,?_,?_⟩
  · have hl' : (L:ℝ) < Q^400 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h : (L:ℝ) ≤ Q^401 := by
      rw [pow_succ]
      linarith only [hl',one_le_pow₀ (n := 400) h1,
        mul_le_mul_of_nonneg_left hq (show 0 ≤ Q^400 by positivity)]
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log hp h
  · rw [← log_div (by positivity) hp.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hp.ne',add_sub_cancel_left]
    exact one_div_le_one_div_of_le (by positivity) hl

private theorem loss {Q a b d l : ℝ} (hq : 10000 ≤ Q)
    (ha : a ≤ 36/Q^190) (hb : b ≤ 20*Q^210) (hb0 : 0 ≤ b)
    (hd : d ≤ 1/Q^400) (hl : l ≤ 401*log Q) (hl0 : 0 ≤ l) :
    a*l + b*d ≤ 1/Q^175 := by
  have h1 : 1 ≤ Q := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hl' : l ≤ Q^2 := by nlinarith only [hl,log_le_self h0.le,hq]
  calc
    _ ≤ 36/Q^190*Q^2 + 20*Q^210*(1/Q^400) := add_le_add
      (mul_le_mul ha hl' hl0 (by positivity))
      ((mul_le_mul_of_nonneg_left hd hb0).trans (mul_le_mul_of_nonneg_right hb (by positivity)))
    _ = 36/Q^188 + 20/Q^190 := by field_simp
    _ ≤ 36/Q^176 + 20/Q^176 := by gcongr <;> decide
    _ ≤ 1/Q^175 := by rw [← add_div]; field_simp; linarith

variable (K : Type) [Field K] [NumberField K]

theorem binary :
    ∃ C : ℝ, ∀ Q ≥ C, ∀ A B : Cell, Small Q A B → Fan.Binary K Q A B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (OrbitBits.sizes K)
  refine ⟨max 10000 (exp (N+2*widthCoordCost K+2)),?_⟩
  intro Q hq A B small S U x h h0 hh wx hx
  obtain ⟨hq,hlog⟩ := max_le_iff.mp hq
  have q1 : 1 ≤ Q := by linarith
  have q0 := zero_lt_one.trans_le q1
  have hlog' := (le_log_iff_exp_le q0).mpr hlog
  have hc := widthCoordCost_pos K
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ Q by linarith)
  have hlog0 := log_nonneg q1
  let V := N + ⌈h⌉₊
  have hv : (V:ℝ) ≤ h + N + 1 := by
    unfold V
    rw [Nat.cast_add]
    linarith only [Nat.ceil_lt_add_one h0]
  have hV : (V:ℝ) ≤ Q^5 := by
    have h' := le_self_pow₀ (n := 4) q1 (by decide)
    rw [pow_succ]
    linarith only [hv,hlog',hh,h',hc,log_le_self q0.le,hq,
      mul_le_mul_of_nonneg_left hq (show 0 ≤ Q^4 by positivity)]
  let I := OrbitBits.Idx K V
  let c := OrbitBits.c K V
  have card : (Fintype.card I:ℝ) ≤ Q^15 := by
    have hcard : (Fintype.card I:ℝ) ≤ (V:ℝ)^3 := by
      exact_mod_cast (hN V (Nat.le_add_right _ _)).2.1
    exact hcard.trans ((pow_le_pow_left₀ (by positivity) hV 3).trans_eq (pow_mul Q 5 3).symm)
  obtain ⟨L,hL,hl,hgap⟩ := size hq
  let : NeZero L := ⟨hL.ne'⟩
  have hcost := loss hq (small.leak U) (small.span U)
    (sub_nonneg.mpr (Cell.width_mono le_sup_left)) hgap hl
    (log_nonneg (by exact_mod_cast hL))
  let bit (i : I) (e : S.E) : Fin 2 := if OrbitBits.bit K V i (x e) = 0 then 0 else 1
  have represent (e : S.E) : ∑ i : I, c i * ((bit i e).val:𝓞 K) = x e := by
    have hw := (wx e).mono (show h ≤ (V:ℝ) from (Nat.le_ceil h).trans
      (Nat.cast_le.mpr (Nat.le_add_left _ _)))
    refine Eq.trans ?_ (OrbitBits.rep K (x e) hw)
    apply Finset.sum_congr rfl
    intro i _
    rcases OrbitBits.binary K V i (x e) with h'|h' <;> simp [bit,h',c]
  have hold (i : I) : S.center.HoldsOn U (bit i) :=
    hx.map (fun t => if OrbitBits.bit K V i t = 0 then (0 : Fin 2) else 1)
  have all := Can.pi (fun i : I => (scalar (U ⊔ A) (U ⊔ B) L S U (bit i)
    le_sup_left le_sup_left (hold i)).mono hcost)
  have price : (∑ _i : I, 1/Q^175) ≤ 1/Q^160 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 1/Q^175)).trans_eq (by
      field_simp)
  let combine (y : I → ℤ) := ∑ i, c i * (y i:𝓞 K)
  have bound (y : I → ℤ) (hy : ∀ i, |y i| ≤ L) :
      WidthLE (combine y) (h + 1000*log Q) := by
    have hl' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
    have card' : (Finset.univ : Finset I).card ≤ exp (15*log Q) := by
      rw [Finset.card_univ,show (15:ℝ) = (↑(15:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log q0]
      exact card
    refine (WidthLE.sum_of_card (f := fun i => c i * (y i:𝓞 K)) (fun i _ =>
      (OrbitBits.width K V i).mul (WidthLE.intCast (h := log L) ?_)) card').mono ?_
    · rw [exp_log hl']
      exact_mod_cast hy i
    · linarith only [hv,hlog',h2,hlog0,hl,(Nat.cast_nonneg N : (0:ℝ) ≤ N),hc]
  refine (all.mono price).map (fun _ y => (combine (fun i => (y i).1),
    combine (fun i => (y i).2))) ?_
  intro T f y hy
  refine ⟨?_,?_,?_,fun e => bound _ (fun i => (hy i).2.2.2.1 e),
    fun e => bound _ (fun i => (hy i).2.2.2.2 e)⟩
  · intro e
    dsimp only [combine]
    rw [← Finset.sum_add_distrib,← represent (f e)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add,← Int.cast_add,(hy i).1 e,Int.cast_natCast]
  · exact fun a ha => (View.Holds.pi (fun i => (hy i).2.1 a ha)).map combine
  · exact fun a ha => (View.Holds.pi (fun i => (hy i).2.2.1 a ha)).map combine

end
end FieldTarget.AxisReflection

#print axioms FieldTarget.AxisReflection.binary
