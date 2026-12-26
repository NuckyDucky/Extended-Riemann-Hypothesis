import OrbitPlaces
/- Modified locally for Nick's invariant-family experiment. Adapted from
   OpenAI math, Apache-2.0 (see UPSTREAM-LICENSE.txt), commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/High/
   Places.lean and Bridge.lean. Changes pool different Frobenius elements
   using closure of the installed family. -/

noncomputable section
namespace Orbit23
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField Primes OAI.NumberTheory.Transcendence.Tensor

variable {K L : Type} [Field K] [NumberField K] [IsGalois ℚ K] {q : ℕ} {P : ScaleParams}
  {s : Scale q P} {g : Gal(K/ℚ)}
  {V : View Plane L} {n : ℕ} {S : Sensors (𝓞 K) L} {z : Fin n → L → 𝓞 K}

/-- Gain at any new sensor. -/
theorem gains {F : Finset Gal(K/ℚ)} {h : ℝ} {hist : Hist} {block : Block}
    {boost : Band} {gain lo hi : ℝ}
    (sur : Surplus s (primeWeight g) (pooled F) h hist block boost gain lo hi)
    {j : Fin n} (moves : ∀ t ∈ F, ∃ k, t • z j = z k) (he : Eligible s g V S (z j)) {b : Batch} (hb : b ∈ block) :
    Gain.Gains (install (shape (radius P)) z S hist) V (z j) (shape (radius P) b)
      (b.left (radius P)) (b.right (radius P)) (h + gain) := by
  let r := radius P
  let T := install (shape r) z S hist
  obtain ⟨ρ, hρ, cert⟩ := he T (fun _ _ => install_has_old _ _ _)
  refine ⟨min ρ (r.inner / 2), lt_min hρ (half_pos r.inner_pos),
    b.left r / 100, div_pos (b.left_pos r) (by norm_num), ?_⟩
  intro x hx
  have hx₀ := (b.left_pos r).trans_le hx.1
  obtain ⟨D, tag, weight, places⟩ := select s.core boost sur.disjoint g F s.m x
  refine ⟨D, tag, (sur.enough b hb x hx).trans_eq weight.symm, ?_⟩
  intro v hv
  rcases places v hv with ⟨htag, hp, hf⟩ | ⟨htag, hp, hf⟩
  · -- Low-sensor certificate, tag m.
    have cut := sur.cutoff b hb x hx v.resPrime (.inl hp)
    rw [htag]
    refine ⟨cut.le, ?_⟩
    apply Bose.VTag.mono (@cert v hf cut x hx₀ (s.core.mem_primes.mp hp))
    intro f hcert y hy hnear
    exact (shape_low_core hy).trans
      (hcert y ((b.left_pos r).trans_le hy.1) (le_min_iff.mp hnear).1)
  · -- Earlier high sensor, tag 1.
    rw [htag]
    refine ⟨v.resPrime.property.one_lt.le, ?_⟩
    obtain ⟨b₀, hb₀, hstage, hxp⟩ := sur.backing b hb _ (boost.mem_primes.mp hp)
    obtain ⟨t,ht,hf⟩ := hf
    obtain ⟨k,hk⟩ := moves t ht
    have told : T.Has (t • z j) (shape r b₀) := by
      rw [hk]
      exact install_has _ z S k hb₀
    apply Bose.VTag.of_tag (told.frobTag V hf)
    intro y hy hnear
    rw [PL.rescale_apply, Tent.mask_profile]
    have hp₀ : 0 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.pos
    exact shape_low_boost hstage hx₀ hp₀ hxp hy (le_min_iff.mp hnear).2

/-- Step hypothesis, at any scale at which eligibility and initial charge hold. -/
theorem step [Sensors.Law] [Gain.Law] [Finite L] [Nonempty L] [NeZero n]
    {A : Type} [Field A] [IsAlgClosed A]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ j l, WidthLE (z j l) h)
    (ch : S.Charged V (H.global i) (n * budget s))
    {wa wb : Nat.Primes → ℝ}
    (lanes : ∀ j, ∃ (a : Gal(K/ℚ)) (F : Finset Gal(K/ℚ)),
      primeWeight a = wa ∧ pooled F = wb ∧
      (∀ t ∈ F, ∃ k, t • z j = z k) ∧ Eligible s a V S (z j)) :
    Step s wa wb h
      (fun hist => (install (shape (radius P)) z S hist).bar V (H.global i) / n) := by
  intro hist
  -- Budget for installing one more block. Only initially do we need a numerical bound.
  obtain ⟨U, hU, charged, init⟩ : ∃ U, 0 ≤ U ∧
      (install (shape (radius P)) z S hist).Charged V (H.global i) U ∧
      (hist = [] → U / n ≤ budget s) := by
    by_cases e : hist = []
    · subst hist
      refine ⟨n * budget s, by unfold budget; positivity, ch, fun _ => ?_⟩
      rw [mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
    · obtain ⟨U, hU, charged⟩ := Sensors.Law.exists_charged
        (install (shape (radius P)) z S hist) V (H.global i)
      exact ⟨U, hU, charged, fun he => (e he).elim⟩
  refine ⟨U / n, init, ?_⟩
  -- Given a surplus, get gains for every incoming sensor and apply activation.
  intro block boost gain lo hi sur
  let r := radius P
  let T := fresh (shape r) z block
  beta_reduce
  rw [install]
  apply normalize_bound (shape r) z r hU sur.gain_ge (NeZero.pos n) sur.lo_pos sur.hi_pos
    (fun b hb => (sur.bounds b hb).1)
  have mem (k : T.I) : block.get k.1 ∈ block := List.mem_iff_get.mpr ⟨_, rfl⟩
  rw [neg_div]
  refine Gain.Law.activation (T := T) (d := fun k => (block.get k.1).left r)
    (u := fun k => (block.get k.1).right r)
    hPF charged hU hh (by linarith [sur.gain_ge]) sur.hi_pos
    (fun k => hz k.2)
    (fun k => shape_window r (sur.bounds _ (mem k)).2)
    ?_
  intro k
  obtain ⟨a,F,rfl,rfl,moves,he⟩ := lanes k.2
  exact gains sur moves he (mem k)


#print axioms gains
#print axioms step
end Orbit23
