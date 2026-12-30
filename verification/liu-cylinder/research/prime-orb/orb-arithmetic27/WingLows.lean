import WingRealize
import WingPrec
import WingLow

/-! ## Low digit circuits without a fixed slope cutoff

Adapted from Resonance/Integration/Digits, OpenAI math revision
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
The low signals use the new cell. Their bands, widths and representatives remain unchanged.
-/
noncomputable section
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Entry
open Initial

/-- One low signal per lane. -/
def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.inputCell
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity

lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e

/-- Destination of copies in the low case. -/
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}

lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  ext r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩

variable {Q p s} {d : Digit s}

/-- Budget term after bounding the angular integral over the whole circle. -/
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith

variable (n)

lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le

end Entry

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

/-- Low signals in the extended state. -/
def lows (l : Fin n) : Low Q r.T.E :=
  (Entry.lows Q p s l).comap r.f

lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Entry.destinations p) :=
  Entry.lows_view Q p s r.T.view r.f

lemma lows_charge :
    charge (r.lows s) = n * Entry.toll p (Entry.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Entry.toll p (Entry.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl

lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm

variable {s}

/-- Low activation output signal built from full values. -/
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}
open OrbArithmetic.Thin OrbArithmetic.Half

theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : Window s F)
    (hb : H.center r.T.view + n * Entry.toll p (Entry.destinations p) ≤
            J.center (r.star (Entry.destinations p)) + n * p.B⁻¹)
    (hr : n * (d.τ * (1/2) * Real.log Q.q - p.B⁻¹) ≤
            J.readCost (r.star (Entry.destinations p)) (fun e i => Q.res (r.o i e)) (F.scale d.τ)) :
    OrbArithmetic.Half.Flex Q H J exponent d (ordinary d) (d.j * Q.c + s.m * Real.log d.R ^ exponent)
      F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Entry.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [hs]
  birth := by
    rw [r.lows_charge, r.lows_view]
    have e : p.B⁻¹ ≤ (exponent:ℝ) * (ordinary d).τ^2 := by
      simpa only [ordinary, d.τ_sq, div_eq_mul_inv] using h.accuracy
    exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)))
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by
    rw [r.lows_view]
    have e : p.B⁻¹ ≤ (exponent:ℝ) * (ordinary d).τ^2 := by
      simpa only [ordinary, d.τ_sq, div_eq_mul_inv] using h.accuracy
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl e) (Nat.cast_nonneg _)) hr

end Realization

end
open Filter NumberField OrbArithmetic.Half OrbArithmetic.Thin

def Lows (Q : DigitPrime K) (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa, ∀ (d : Digit s) (F : Profile), d.low → Window s F →
    ∀ᶠ n in atTop, ∃ (E : Type) (_ : Finite E) (_ : Nonempty E) (ι : Type) (_ : Fintype ι)
      (V : View Plane E) (l : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
      OrbArithmetic.Half.Flex Q H J C d (ordinary d) (d.j * Q.c + s.m * Real.log d.R ^ C) F V l o z

theorem lows (hm : Reflection.Wing.Bound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    Lows Q sa H J := by
  refine ⟨exponent, ?_⟩
  filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
  obtain ⟨p, h, hp⟩ := h₀ d
  filter_upwards [Realization.success H J hm hs h.secant] with n hn
  obtain ⟨r⟩ := hp n
  obtain ⟨hb,hr⟩ := hn r (Entry.destinations p)
  refine ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf hb (hr h.τ d.τ_le_one ?_)⟩
  exact hf.serves p (h.B_low hl).le

#print axioms Realization.fullDigit
#print axioms lows
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Spread
