import GreenMixOrder
import GreenMixQuotient

/-! The corrected signal subtracts a positive multiple of the base.
The local analytic quotient prevents losing the base pole. -/
noncomputable section
namespace GreenMix
open ArtinPrimitiveRootsConjecture FieldTarget GreenTower DyadicPrimeWindow Filter Complex
open scoped Topology

variable {F : Type} [Field F] [NumberField F] {E : Over F}
    {Z R Φ W Q Ψ : ℂ → ℂ} (h : Exact F Z R Φ) (h' : Exact E.M W Q Ψ)
    (he : Relative E)

include h h' he in
theorem compare_order {z : ℂ} (hz : z ∈ poles R) :
    z ∈ poles Q ∧ ord R z ≤ ord Q z := by
  let w := z + ((1/2:ℝ):ℂ)
  have hw : 1/2 < w.re := by simp only [w,add_re,ofReal_re]; linarith [hz.1]
  have hr : R w = 0 := hz.2
  have h1 : w ≠ 1 := by intro e; exact h.unit (e ▸ hr)
  obtain ⟨g,hg,heq⟩ := he Z W h.zeta h'.zeta w hw h1
  have hn : Q =ᶠ[𝓝 w] g * R := by
    filter_upwards [heq,isOpen_ne.mem_nhds h1] with s hs hs1
    rw [Pi.mul_apply,h'.eqn _ hs1,h.eqn _ hs1,hs,mul_left_comm]
  refine ⟨⟨hz.1,?_⟩,?_⟩
  · change Q w = 0
    rw [hn.self_of_nhds,Pi.mul_apply,hr,mul_zero]
  · have hu := order_le (h.entire.analyticAt w) hg (h.finite w) (h'.finite w) hn
    exact Nat.cast_le.mpr hu

include h h' he in
theorem subtract {c : ℝ} (hc : c < 1) :
    Aligned (fun x => logWindow (centeredDedekindPrimeScore E.M) (1/2) x -
      c*logWindow (centeredDedekindPrimeScore F) (1/2) x)
      (fun s => Ψ s - (c:ℂ)*Φ s) (poles Q) := by
  have hsub : poles R ⊆ poles Q := fun _ hz => (compare_order h h' he hz).1
  have hs : Signal (fun x => logWindow (centeredDedekindPrimeScore E.M) (1/2) x -
      c*logWindow (centeredDedekindPrimeScore F) (1/2) x) (fun s => Ψ s - (c:ℂ)*Φ s) := by
    have s1 : Signal (logWindow (centeredDedekindPrimeScore E.M) (1/2)) Ψ :=
      ⟨h'.data.meas,h'.data.growth,h'.data.laplace⟩
    have s2 : Signal (logWindow (centeredDedekindPrimeScore F) (1/2)) Φ :=
      ⟨h.data.meas,h.data.growth,h.data.laplace⟩
    simpa only [ofReal_one,ofReal_neg,one_mul,neg_mul,sub_eq_add_neg] using
      combine_signal s1 s2 1 (-c)
  have hres : ∀ z ∈ poles Q, ∃ m : ℝ, 0 < m ∧
      Part (fun s => Ψ s - (c:ℂ)*Φ s) z ((m:ℂ)*phase z) := by
    intro z hz
    obtain ⟨hu,U,hU,hu'⟩ := h'.res z hz
    obtain ⟨v,hv,V,hV,hv'⟩ : ∃ v : ℝ, c*v < ord Q z ∧ Part Φ z ((v:ℂ)*phase z) := by
      by_cases hp : z ∈ poles R
      · obtain ⟨hl,hp'⟩ := h.res z hp
        refine ⟨ord R z,lt_of_lt_of_le ?_ (compare_order h h' he hp).2,hp'⟩
        simpa only [one_mul] using (mul_lt_mul_of_pos_right hc hl)
      · refine ⟨0,by simpa using hu,?_⟩
        simpa using ordinary (regular h.data hz.1 hp)
    refine ⟨ord Q z-c*v,sub_pos.mpr hv,fun s => U s - (c:ℂ)*V s,
      hU.sub (analyticAt_const.mul hV),?_⟩
    filter_upwards [hu',hv'] with s h1 h2
    rw [h1,h2]
    push_cast
    ring
  have hpos := h'.data.pos
  refine ⟨⟨hs.meas,hs.growth,hs.laplace,hpos,?_,h'.data.iso,?_⟩,hres⟩
  · rintro s ⟨hs,hn⟩
    exact ((regular h'.data hs hn).differentiableAt.sub
      ((differentiableAt_const (c:ℂ)).mul
        (regular h.data hs (fun h => hn (hsub h))).differentiableAt)).differentiableWithinAt
  · intro z hz
    obtain ⟨m,hm,hp⟩ := hres z hz
    have hr : 0 < (z+((1/2:ℝ):ℂ)).re := by
      simp only [add_re,ofReal_re]; linarith [hpos z hz]
    refine ⟨_,mul_ne_zero (ofReal_ne_zero.mpr hm.ne') (multiplier_ne_zero hr),?_,hp⟩
    intro hi
    obtain ⟨hm',hh⟩ := multiplier_positive_real hr (by simp [hi])
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,hh,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨mul_pos hm hm',trivial⟩


#print axioms compare_order
#print axioms subtract
end GreenMix
