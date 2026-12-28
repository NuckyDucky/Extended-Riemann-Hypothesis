import OrbBacking

/-! ## Choosing the final interval after the charged history is fixed -/
namespace OrbArithmetic
set_option linter.concreteInstances false
open Filter Real Topology NumberField
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High

variable {K L A : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
  {n : ℕ} {h N τ a b U : ℝ} {r : Radius} {hist : Hist} {B : Band}

lemma affordable {x : ℝ} (hN : 1 ≤ N)
    (hb : 0 < b) (ha : a = b*exp (-τ)/N) (hold : b*U ≤ exp (-τ)*x) :
    b * (U + 4*exp (-(2*(log N+2*τ)/2))*(x*(1/a))) ≤ 5*exp (-τ)*x := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have he : exp (-(2*(log N+2*τ)/2)) = exp (-τ)*exp (-τ)/N := by
    rw [show -(2*(log N+2*τ)/2) = -τ + -τ + -(log N) by ring,exp_add,exp_add,
      exp_neg (log N),exp_log hN0,div_eq_mul_inv]
  rw [mul_add,he]
  have eq : b*(4*(exp (-τ)*exp (-τ)/N)*(x*(1/a))) = 4*exp (-τ)*x := by
    rw [ha]
    field_simp
  linarith only [eq,hold]

lemma choose_width {x : ℝ} (hu : 0 ≤ U) (hn : 0 < x) (hN : 1 ≤ N) (hτ : 1 ≤ τ)
    (hB : ∀ᶠ u in 𝓝[>] (0:ℝ), h ≤ B.weight u (primeWeight (1 : Gal(K/ℚ)))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≤ b ∧ N*a ≤ exp (-τ)*b ∧
      (∀ u ∈ Set.Icc a (200*b), h ≤ B.weight u (primeWeight (1 : Gal(K/ℚ)))) ∧
      b * (U + 4*exp (-(2*(log N+2*τ)/2))*(x*(1/a))) ≤ 5*exp (-τ)*x := by
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB
  let b := min (v/400) (exp (-τ)*x/(U+1))
  let a := b*exp (-τ)/N
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hb : 0 < b := lt_min (by exact div_pos hv (by norm_num)) (by positivity)
  have ha : 0 < a := by unfold a; positivity
  have hs : N*a = exp (-τ)*b := by unfold a; field_simp
  have hab : a ≤ b := calc
    a ≤ N*a := le_mul_of_one_le_left ha.le hN
    _ = _ := hs
    _ ≤ b := mul_le_of_le_one_left hb.le (exp_le_one_iff.mpr (by linarith))
  refine ⟨a,b,ha,hb,hab,hs.le,?_,affordable hN hb rfl ?_⟩
  · intro u hu'
    exact hsub ⟨ha.trans_le hu'.1,hu'.2.trans_lt (by linarith [show b ≤ v/400 from min_le_left ..])⟩
  · have he : b*(U+1) ≤ exp (-τ)*x := (le_div_iff₀ (by positivity : 0 < U+1)).mp (min_le_right ..)
    linarith

variable [Finite L] [Nonempty L] [NeZero n] [Sensors.Law] [Gain.Law]

/-- Installation has no dependence on the number of answers. The input bound
uses all possible nodes, even for the two-answer case. -/
theorem activate
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    (V : View Plane L) (S : Sensors (𝓞 K) L) (z : Fin n → L → 𝓞 K)
    (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h) (hN : 1 ≤ N) (hτ : 1 ≤ τ)
    (back : ∀ t ∈ B.carrier, ∃ b₀ ∈ hist.flatten, t ∈ b₀.halfCore r)
    (hB : ∀ᶠ u in 𝓝[>] (0:ℝ), h + 2*(log N+2*τ) ≤ B.weight u (primeWeight (1 : Gal(K/ℚ)))) :
    ∃ (T : Sensors (𝓞 K) L) (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      N*a ≤ exp (-τ)*b ∧
      (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧ (∀ j, T.Has (z j) (broad ha hb)) ∧
      T.bar V (H.global i) ≤ (install (shape r) z S hist).bar V (H.global i) +
        5*exp (-τ)*n := by
  let W := install (shape r) z S hist
  obtain ⟨U,hU,charged⟩ := Sensors.Law.exists_charged W V (H.global i)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨a,b,ha,hb,hab,hsize,hwin,hfee⟩ := choose_width hU hn hN hτ hB
  let T : Sensors (𝓞 K) L := { I := Fin n, z := z, tent := fun _ => broad ha hb }
  refine ⟨W ++ T,a,b,ha,hb,hsize,fun _ _ hw => (install_has_old _ _ hist hw).inl T,
    fun j => (T.has j).inr W,?_⟩
  have hr : 1 ≤ 2*(log N+2*τ)/2 := by linarith [log_nonneg hN]
  have hcost := Gain.Law.activation (T := T) (d := fun _ => a) (u := fun _ => 200*b)
    (r := 2*(log N+2*τ)) hPF charged hU hh (by linarith) hb hz (fun _ => broad_window ha hb hab)
      (fun j => split_support V S z ha hb back hwin j)
  have hsum : ∑ _ : T.I, (1:ℝ)/a = n*(1/a) := by
    change ∑ _ : Fin n, (1:ℝ)/a = _
    simp
  rw [hsum] at hcost
  have ht := hcost.trans hfee
  change (W ++ T).bar V (H.global i) ≤ W.bar V (H.global i) + _
  have hf : 0 ≤ 5*exp (-τ)*n := by positivity
  have hb' := ht.trans (le_mul_of_one_le_left hf hr)
  linarith only [(mul_le_mul_iff_right₀ (zero_lt_one.trans_le hr)).mp hb']

#print axioms choose_width
#print axioms activate
end OrbArithmetic
