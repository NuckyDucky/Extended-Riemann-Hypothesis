import GreenMixLower

/-! Positivity at a *nonreal* pole is supplied by the common dyadic
multiplier. This is extra information beyond bare PoleData. -/
noncomputable section
namespace GreenMix
open DyadicPrimeWindow Complex Deduction Filter Set
open scoped Topology

def phase (z : ℂ) := multiplier (z+((1/2:ℝ):ℂ))

structure Aligned (g : ℝ → ℝ) (Φ : ℂ → ℂ) (P : Set ℂ) : Prop where
  data : PoleData g Φ P
  residue : ∀ z ∈ P, ∃ m : ℝ, 0 < m ∧ Part Φ z ((m:ℂ)*phase z)

variable {g f : ℝ → ℝ} {Φ Ψ : ℂ → ℂ} {P Q : Set ℂ}

theorem Aligned.at_point (h : Aligned g Φ P) {z : ℂ} (hz : 0 < z.re) :
    ∃ m : ℝ, 0 ≤ m ∧ (z ∈ P → 0 < m) ∧ Part Φ z ((m:ℂ)*phase z) := by
  by_cases hp : z ∈ P
  · obtain ⟨m,hm,hc⟩ := h.residue z hp
    exact ⟨m,hm.le,fun _ => hm,hc⟩
  · exact ⟨0,le_rfl,fun he => (hp he).elim,by simpa using ordinary (regular h.data hz hp)⟩

theorem combine_signal (h : Signal g Φ) (h' : Signal f Ψ) (a b : ℝ) :
    Signal (fun u => a*g u+b*f u) (fun s => (a:ℂ)*Φ s + (b:ℂ)*Ψ s) := by
  let G (i : Bool) := if i then f else g
  let L (i : Bool) := if i then Ψ else Φ
  have hh : ∀ j ∈ (Finset.univ : Finset Bool), Signal (G j) (L j) := by
    intro j _
    cases j
    · exact h
    · exact h'
  simpa [G,L,Fintype.sum_bool,add_comm] using
    signal_sum Finset.univ G L hh (fun i => if i then b else a)

theorem Aligned.add (h : Aligned g Φ P) (h' : Aligned f Ψ Q) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Aligned (fun u => a*g u+b*f u) (fun s => (a:ℂ)*Φ s + (b:ℂ)*Ψ s) (P ∪ Q) := by
  have hpos (z : ℂ) (hz : z ∈ P ∪ Q) := hz.elim (h.data.pos z) (h'.data.pos z)
  have hs := combine_signal (g := g) (Φ := Φ) (f := f) (Ψ := Ψ)
    ⟨h.data.meas,h.data.growth,h.data.laplace⟩
    ⟨h'.data.meas,h'.data.growth,h'.data.laplace⟩ a b
  have hres : ∀ z ∈ P ∪ Q, ∃ m : ℝ, 0 < m ∧
      Part (fun s => (a:ℂ)*Φ s + (b:ℂ)*Ψ s) z ((m:ℂ)*phase z) := by
    intro z hz
    obtain ⟨u,hu,hu',U,hU,he⟩ := h.at_point (hpos z hz)
    obtain ⟨v,hv,hv',V,hV,he'⟩ := h'.at_point (hpos z hz)
    refine ⟨a*u+b*v,?_,fun s => (a:ℂ)*U s + (b:ℂ)*V s,
      (analyticAt_const.mul hU).add (analyticAt_const.mul hV),?_⟩
    · rcases hz with hz|hz
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (hu' hz)) (mul_nonneg hb.le hv)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hu) (mul_pos hb (hv' hz))
    · filter_upwards [he,he'] with s h1 h2
      rw [h1,h2]
      push_cast
      ring
  refine ⟨⟨hs.meas,hs.growth,hs.laplace,hpos,?_,?_,?_⟩,hres⟩
  · rintro s ⟨hs,hn⟩
    exact ((differentiableAt_const (a:ℂ) |>.mul
      (regular h.data hs (fun h => hn (Or.inl h))).differentiableAt).add
        ((differentiableAt_const (b:ℂ)).mul
          (regular h'.data hs (fun h => hn (Or.inr h))).differentiableAt)).differentiableWithinAt
  · intro z hz
    filter_upwards [h.data.iso z hz,h'.data.iso z hz] with s hp hq
    exact fun he => he.elim hp hq
  · intro z hz
    obtain ⟨m,hm,hp⟩ := hres z hz
    have hr : 0 < (z+((1/2:ℝ):ℂ)).re := by
      simp only [add_re,ofReal_re]; linarith [hpos z hz]
    refine ⟨_,mul_ne_zero (ofReal_ne_zero.mpr hm.ne') (multiplier_ne_zero hr),?_,hp⟩
    intro hi
    obtain ⟨hm',hh⟩ := multiplier_positive_real hr (by simp [hi])
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,hh,mul_zero,zero_mul,sub_zero,add_zero]
    exact ⟨mul_pos hm hm',trivial⟩

#print axioms Aligned.add
end GreenMix
