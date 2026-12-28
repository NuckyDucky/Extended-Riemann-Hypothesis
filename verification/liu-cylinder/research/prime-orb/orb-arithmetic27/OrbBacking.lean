import OrbRead
import OrbPool
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Frob
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTagLift

/-! A uniform split-prime certificate for one broad sensor on each lane.
The place accounting and tag step follow OpenAI math, Activation/High/Bridge.lean,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. -/
namespace OrbArithmetic
open Filter Real Topology NumberField
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open private places of_mem accounting from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places

variable {K L : Type} [Field K] [NumberField K] {n : ℕ} {a b : ℝ}
  {h : ℝ} {r : Radius} {hist : Hist} {B : Band}

lemma broad_window (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (broad ha hb).Window a (200*b) b := by
  refine ⟨ha,by linarith,?_,?_,?_,?_⟩
  · simp only [broad,Tent.f_straight,Line.mk_apply]
    linarith
  · simp only [broad,Tent.f_straight,Tent.g_straight,Line.mk_apply]
    linarith
  · simp only [broad,Tent.g_straight,Line.mk_apply]
    linarith
  · intro s
    rw [broad_value,min_lt_iff]
    rcases le_or_gt s 0 with hs|hs
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma support_core {x p y : ℝ} {b₀ : Batch} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hp : 0 < p) (hy : 0 < y)
    (hxp : x*p ∈ b₀.halfCore r) (hnear : |log y - log x| ≤ r.inner/2) :
    (broad ha hb).W y + a ≤ (shape r b₀).W (p*y) / p := by
  have hcore : p * y ∈ b₀.core r := by
    refine Batch.core_of_near_halfCore hxp (mul_pos hp hy) ?_
    rwa [mul_comm p y,log_mul hy.ne' hp.ne',log_mul hx.ne' hp.ne',add_sub_add_right_eq_sub]
  rw [broad_value,le_div_iff₀ hp]
  refine le_trans ?_ (shape_high_core hcore)
  have hmin : min (1/100*y-a) (-1/100*y+b) + a ≤ 1/100*y :=
    by linarith only [min_le_left (1/100*y-a) (-1/100*y+b)]
  exact (mul_le_mul_of_nonneg_right hmin hp.le).trans_eq (by ring)

lemma split_support (V : View Plane L) (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K)
    (ha : 0 < a) (hb : 0 < b)
    (back : ∀ t ∈ B.carrier, ∃ b₀ ∈ hist.flatten, t ∈ b₀.halfCore r)
    (enough : ∀ x ∈ Set.Icc a (200*b), h ≤ B.weight x (primeWeight (1 : Gal(K/ℚ))))
    (j : Fin n) :
    Gain.Gains (install (shape r) z S hist) V (z j) (broad ha hb) a (200*b) h := by
  refine ⟨r.inner/2,half_pos r.inner_pos,a,ha,?_⟩
  intro x hx
  refine ⟨places B 1 x,fun _ => 1,?_,?_⟩
  · rw [accounting B 1 x _ 1 (fun _ _ => rfl),Nat.cast_one,one_mul]
    exact enough x hx
  · intro v hv
    obtain ⟨hp, hf⟩ := of_mem hv
    refine ⟨v.resPrime.property.one_lt.le, ?_⟩
    obtain ⟨b₀,hb₀,hxp⟩ := back _ (B.mem_primes.mp hp)
    have told : (install (shape r) z S hist).Has ((1 : Gal(K/ℚ)) • z j) (shape r b₀) := by
      rw [show (1 : Gal(K/ℚ)) • z j = z j by ext i; simp [Pi.smul_apply]]
      exact install_has _ z S j hb₀
    apply Bose.VTag.of_tag (told.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    exact support_core ha hb (ha.trans_le hx.1) (by exact_mod_cast v.resPrime.property.pos)
      (ha.trans_le hy.1) hxp hnear

#print axioms split_support
end OrbArithmetic
