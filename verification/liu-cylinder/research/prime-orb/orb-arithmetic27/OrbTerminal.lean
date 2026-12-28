import OrbBack

/-! ## Activate the final interpolation sensor from a backed band -/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real Topology NumberField FieldTarget
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
set_option linter.concreteInstances false
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n q d : ℕ} {P : ScaleParams} {s : Scale q P}
  {H : ColdPrice A} {i : K →+* A} {V : View Plane L} {S T : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {B : Band} {a b h τ : ℝ}

open private places of_mem accounting from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Places

lemma broad_limit (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    (broad ha hb).W y + a ≤ 1/8 * y := by
  rw [broad_value]
  linarith only [min_le_left (1/100*y-a) (-1/100*y+b),hy]

lemma backed_terminal (V : View Plane L) (T : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K)
    (ha : 0 < a) (hb : 0 < b) {k : ℕ} (back : Backs T z B k)
    (enough : ∀ x ∈ Set.Icc a (200*b), h ≤ B.weight x (primeWeight (1 : Gal(K/ℚ))))
    (j : Fin n) : Gain.Gains T V (z j) (broad ha hb) a (200*b) h := by
  obtain ⟨η,hη,old⟩ := back
  refine ⟨η,hη,a,ha,?_⟩
  intro x hx
  refine ⟨places B 1 x,fun _ => 1,?_,?_⟩
  · rw [accounting B 1 x _ 1 (fun _ _ => rfl),Nat.cast_one,one_mul]
    exact enough x hx
  · intro v hv
    obtain ⟨hp, hf⟩ := of_mem hv
    refine ⟨v.resPrime.property.one_lt.le, ?_⟩
    obtain ⟨t,ht,hs⟩ := old _ (B.mem_primes.mp hp) j
    have told : T.Has ((1 : Gal(K/ℚ)) • z j) t := by
      rw [show (1 : Gal(K/ℚ)) • z j = z j by ext i; simp [Pi.smul_apply]]
      exact ht
    apply Bose.VTag.of_tag (told.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply,Tent.mask_profile]
    have hy₀ := ha.trans_le hy.1
    refine le_trans ?_ (pull_slope hs (ha.trans_le hx.1)
      (by exact_mod_cast v.resPrime.property.pos) hy₀ hnear)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (slope_low k) hy₀.le)
    exact broad_limit ha hb hy₀

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Gain.Law]
variable {N : ℝ}

theorem terminal
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    (V : View Plane L) (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K)
    (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h) (hN : 1 ≤ N) (hτ : 1 ≤ τ)
    {k : ℕ} (back : Backs S z B k)
    (hB : ∀ᶠ u in 𝓝[>] (0:ℝ), h + 2*(log N+2*τ) ≤ B.weight u (primeWeight (1 : Gal(K/ℚ)))) :
    ∃ (T : Sensors (𝓞 K) L) (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      N*a ≤ exp (-τ)*b ∧
      (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧ (∀ j, T.Has (z j) (broad ha hb)) ∧
      T.bar V (H.global i) ≤ S.bar V (H.global i) +
        5*exp (-τ)*n := by
  let W := S
  obtain ⟨U,hU,charged⟩ := Sensors.Law.exists_charged W V (H.global i)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨a,b,ha,hb,hab,hsize,hwin,hfee⟩ := choose_width hU hn hN hτ hB
  let T : Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => broad ha hb }
  refine ⟨W ++ T,a,b,ha,hb,hsize,fun _ _ hw => hw.inl T,
    fun j => (T.has j).inr W,?_⟩
  have hr : 1 ≤ 2*(log N+2*τ)/2 := by linarith [log_nonneg hN]
  have hcost := Gain.Law.activation (T := T) (d := fun _ => a) (u := fun _ => 200*b)
    (r := 2*(log N+2*τ)) hPF charged hU hh (by linarith) hb hz (fun _ => broad_window ha hb hab)
      (fun j => backed_terminal V S z ha hb back hwin j)
  have hsum : ∑ _ : T.I, (1:ℝ)/a = n*(1/a) := by
    change ∑ _ : Fin n, (1:ℝ)/a = _
    simp
  rw [hsum] at hcost
  have ht := hcost.trans hfee
  change (W ++ T).bar V (H.global i) ≤ W.bar V (H.global i) + _
  have hf : 0 ≤ 5*exp (-τ)*n := by positivity
  have hb' := ht.trans (le_mul_of_one_le_left hf hr)
  linarith only [(mul_le_mul_iff_right₀ (zero_lt_one.trans_le hr)).mp hb']

#print axioms backed_terminal
#print axioms terminal
end OrbArithmetic.Windows
