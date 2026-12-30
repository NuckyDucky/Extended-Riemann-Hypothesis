import WidthSelf

/-! ## Combine the measured core, a purchased band and self tags -/
noncomputable section
namespace OrbArithmetic.Width
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
open OrbArithmetic.Windows
open scoped Classical

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}
variable {j m : ℕ} {w x y c t p : ℝ}

/-- The new family supplies its own identity tags at the bottom of the window. -/
lemma boost {g : Gal(K/ℚ)} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (st : Stock K w) (m : ℕ) (back : Stored T z B j) (keep : Preserves S T)
    (dis : Disjoint s.core.carrier B.carrier)
    (high : ∀ y ∈ s.core.carrier ∪ B.carrier, b < y)
    (enough : ∀ c ∈ Set.Icc a (200*b),
      h + 1 ≤ s.m*s.core.weight c (primeWeight g) + B.weight c (primeWeight (1 : Gal(K/ℚ))) ∧
      ∀ p ∈ s.core.primes c, s.m < p.val)
    {l : Fin n} (he : Eligible s g V S (z l)) {Y : Sensors (𝓞 K) L}
    (fresh : Y.Has (z l) ((broad ha hb).lower x)) :
    Localized.Boost (T ++ Y) V (z l) ((broad ha hb).lower x) (a+x) (200*b) (h+1) (b/w^m) m := by
  obtain ⟨η,hη,old⟩ := back
  obtain ⟨ρ,hρ,cert⟩ := he (T ++ Y) fun _ _ h => (keep h).inl Y
  have hax : 0 < a+x := by positivity
  refine ⟨min (min ρ η) (log 2),lt_min (lt_min hρ hη) (log_pos (by norm_num)),min_le_right ..,
    (a+x)/2,half_pos hax,?_⟩
  intro c hc
  have hc₀ := hax.trans_le hc.1
  obtain ⟨P,low,credit⟩ := split_here (b:=b) st m hc₀
  have small : ∀ p ∈ P, c * (p.val:ℝ) ≤ b := by
    intro p hp
    linarith only [low p hp,hb]
  obtain ⟨D,tag,price,src⟩ := three_places dis g s.m high P small
  have ok := enough c ⟨(le_add_of_nonneg_right hx).trans hc.1,hc.2⟩
  refine ⟨D,tag,(add_le_add ok.1 credit).trans_eq price.symm,?_⟩
  intro v hv
  rcases src v hv with ⟨htag,hp,hf⟩|⟨htag,hp,hf⟩|⟨htag,hp,hf⟩
  · have cut := ok.2 v.resPrime hp
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut c hc₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    have hy₀ := hax.trans_le hy.1
    exact (flat ha hb hx _).trans ((mul_le_mul_of_nonneg_right
      (by norm_num : (1:ℝ)/100 ≤ 3/4) hy₀.le).trans
      (hcert y hy₀ (le_min_iff.mp (le_min_iff.mp hnear).1).1))
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    obtain ⟨u,hu,hs⟩ := old _ (B.mem_primes.mp hp) l
    have held : (T ++ Y).Has ((1 : Gal(K/ℚ)) • z l) u := by
      rw [show (1 : Gal(K/ℚ)) • z l = z l by ext i; simp [Pi.smul_apply]]
      exact hu.inl Y
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    have hy₀ := hax.trans_le hy.1
    exact (flat ha hb hx _).trans ((mul_le_mul_of_nonneg_right (tilt_low j) hy₀.le).trans
      (pull_tilt hs hc₀ (by exact_mod_cast v.resPrime.property.pos)
        hy₀ (le_min_iff.mp (le_min_iff.mp hnear).1).2))
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    have held : (T ++ Y).Has ((1 : Gal(K/ℚ)) • z l) ((broad ha hb).lower x) := by
      rw [show (1 : Gal(K/ℚ)) • z l = z l by ext i; simp [Pi.smul_apply]]
      exact fresh.inr T
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    have hy₀ := hax.trans_le hy.1
    exact own ha hb hx (by exact_mod_cast v.resPrime.property.two_le)
      ((mul_le_mul_of_nonneg_left (doubled hc₀ hy₀ (le_min_iff.mp hnear).2)
        (Nat.cast_nonneg _)).trans (low v.resPrime hp))

#print axioms boost
end OrbArithmetic.Width
