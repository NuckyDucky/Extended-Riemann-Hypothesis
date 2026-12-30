import WidthRamp

/-! ## Retain the purchased interval through each extension -/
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
open private places of_mem accounting from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places
variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

def Stored (T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K) (B : Band) (j : ℕ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ x ∈ B.carrier, ∀ l, ∃ t, T.Has (z l) t ∧
    ∀ y : ℝ, 0 < y → |log y - log x| ≤ η → tilt j * y ≤ t.W y

def panel (z : Fin n → L → 𝓞 K) (j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => ramp j ha hb }

omit [NumberField K] in
lemma Stored.extend {j : ℕ} (back : Stored T z B j)
    (d : ℕ) (hb : 0 < b) {C : Band} (hc : C.carrier = Set.Icc (ratio d*b) b ∪ B.carrier) :
    Stored (T ++ panel z j (cut_pos d j hb) hb) z C (j+1) := by
  obtain ⟨η,hη,old⟩ := back
  let U := panel z j (cut_pos d j hb) hb
  refine ⟨min η (log 2),lt_min hη (log_pos (by norm_num)),?_⟩
  intro x hx l
  rw [hc] at hx
  rcases hx with hx|hx
  · refine ⟨_,(U.has l).inr T,fun y hy near => ?_⟩
    exact ramp_lower d j hb hx hy (le_min_iff.mp near).2
  · obtain ⟨t,ht,hold⟩ := old x hx l
    exact ⟨_,ht.inl U,fun y hy near =>
      (mul_le_mul_of_nonneg_right (tilt_fall j) hy.le).trans
        (hold y hy (le_min_iff.mp near).1)⟩

/-- The rescaling step at the identity Frobenius preserves a linear lower bound. -/
lemma pull_tilt {t : Tent} {x p y η : ℝ} {j : ℕ}
    (cert : ∀ u : ℝ, 0 < u → |log u - log (x*p)| ≤ η → tilt j * u ≤ t.W u)
    (hx : 0 < x) (hp : 0 < p) (hy : 0 < y) (near : |log y - log x| ≤ η) :
    tilt j * y ≤ t.W (p*y) / p := by
  have h : |log (p*y) - log (x*p)| ≤ η := by
    rwa [mul_comm p y,log_mul hy.ne' hp.ne',log_mul hx.ne' hp.ne',add_sub_add_right_eq_sub]
  rw [le_div_iff₀ hp,mul_assoc,mul_comm y]
  exact cert _ (mul_pos hp hy) h

lemma store_gain {j : ℕ} {g : Gal(K/ℚ)} {gain : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (back : Stored T z B j) (keep : Preserves S T)
    (dis : Disjoint s.core.carrier B.carrier)
    (enough : ∀ x ∈ Set.Icc a (200*b),
      h + gain ≤ s.m * s.core.weight x (primeWeight g) + B.weight x (primeWeight (1 : Gal(K/ℚ))) ∧
      ∀ p ∈ s.core.primes x, s.m < p.val)
    {l : Fin n} (he : Eligible s g V S (z l)) :
    Gain.Gains T V (z l) (ramp j ha hb) a (200*b) (h+gain) := by
  obtain ⟨η,hη,old⟩ := back
  obtain ⟨ρ,hρ,cert⟩ := he T keep
  refine ⟨min ρ η,lt_min hρ hη,a,ha,?_⟩
  intro x hx
  have hx₀ := ha.trans_le hx.1
  obtain ⟨D,tag,weight,places⟩ := select_places s.core B dis g s.m x
  refine ⟨D,tag,(enough x hx).1.trans_eq weight.symm,?_⟩
  intro v hv
  rcases places v hv with ⟨htag,hp,hf⟩ | ⟨htag,hp,hf⟩
  · have cut := (enough x hx).2 v.resPrime hp
    rw [htag]
    refine ⟨cut.le,?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    have hy₀ := ha.trans_le hy.1
    exact (ramp_upper j ha hb _).trans ((mul_le_mul_of_nonneg_right
      (by linarith only [tilt_high j] : tilt j ≤ 3/4) hy₀.le).trans
      (hcert y hy₀ (le_min_iff.mp hnear).1))
  · rw [htag]
    refine ⟨v.resPrime.property.one_lt.le,?_⟩
    obtain ⟨u,hu,hs⟩ := old _ (B.mem_primes.mp hp) l
    have held : T.Has ((1 : Gal(K/ℚ)) • z l) u := by
      rw [show (1 : Gal(K/ℚ)) • z l = z l by ext i; simp [Pi.smul_apply]]
      exact hu
    apply Bose.VTag.of_tag (held.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    exact (ramp_upper j ha hb _).trans (pull_tilt hs hx₀
      (by exact_mod_cast v.resPrime.property.pos) (ha.trans_le hy.1) (le_min_iff.mp hnear).2)

#print axioms Stored.extend
#print axioms pull_tilt
#print axioms store_gain
end OrbArithmetic.Width
