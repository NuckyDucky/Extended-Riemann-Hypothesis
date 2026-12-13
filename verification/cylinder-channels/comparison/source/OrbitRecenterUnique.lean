import OrbitRecenter

/-!
# Matching the positive observation to a cofinal cap

Both observations refer to the same physical b. The half-open digit blocks
force their auxiliary powers and recentering factors to agree.
-/
namespace FieldTarget.OrbitRecenter
open Real Filter
open scoped ComplexConjugate
open OrbitRescale (exponent)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {A J q b n m : ℕ}

theorem Frame.unique (hq : 1 < q) (f : Frame A J q b (q^n))
    (g : Frame A J q b (q^m)) : n = m := by
  have step {i j : ℕ} (hi : Frame A J q b (q^i)) (hj : Frame A J q b (q^j)) :
      ¬ i < j := by
    intro h
    have hle : q*q^i ≤ q^j := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) h
    exact hi.upper.not_ge ((Nat.pow_le_pow_left hle A).trans hj.lower)
  exact le_antisymm (not_lt.mp (step g f)) (not_lt.mp (step f g))

variable {ι : Type*} {w : ι → Nat.Primes → ℝ} {d : ℕ} {c : ℝ}

/-- Exactly the obstruction certified at a physical center by digit_cap. -/
def ImageCap (A J q b : ℕ) (c : ℝ) (d : ℕ) (w : ι → Nat.Primes → ℝ) : Prop :=
  ∃ n : ℕ, let t := q^n
    Frame A J q b t ∧
    ∀ L core H, RegularL t (t ^ exponent A J) q L core →
      RegularH t (t ^ exponent A J) c H →
      ∀ g : ι, ∃ y ∈ (fun s : ℝ => factor A J b t * s) '' H.carrier,
        y ∈ Set.Icc (1/(b:ℝ)) b ∧
        core.weight (y / Xval b (b^J)) (w g) < log q/d + (t:ℝ)/(t ^ exponent A J : ℕ)

theorem no_observation (hq : 1 < q) (h : ImageCap A J q b c d w)
    (f : Frame A J q b (q^n)) (g : ι) :
    ¬ Observation A J b (q^n) q d c (w g) := by
  obtain ⟨m,f',hcap⟩ := h
  have he := Frame.unique hq f' f
  subst m
  rintro ⟨H,L,core,hH,hL,_,_,hall⟩
  obtain ⟨y,hy,_,hlt⟩ := hcap L core H hL hH g
  exact hlt.not_ge (hall y hy)

theorem late (ha : 2 ≤ A) (J : ℕ) (hq : 1 < q)
    (h : ∀ᶠ t : ℕ in atTop, let u := t ^ exponent A J
         ∀ i : ℕ, u = q^i → ∀ L core H, RegularL t u q L core → RegularH t u c H →
          ∀ g : ι, ¬ BandExcess t u q H core d (w g)) :
    ∀ᶠ b : ℕ in atTop, ∀ n : ℕ, Frame A J q b (q^n) →
      ∀ g : ι, ¬ Observation A J b (q^n) q d c (w g) := by
  filter_upwards [digit_cap ha J hq h] with b hb n f g
  exact no_observation hq (A := A) (J := J) (b := b) (w := w) hb f g

/-- Only unboundedly many physical centers need an obstruction. The positive
direction and digit witness in the excluded conclusion may vary with b. -/
theorem cofinal (hq : 1 < q) (h : ∃ᶠ b in atTop, ImageCap A J q b c d w) :
    ¬ ∀ᶠ b in atTop, ∃ n : ℕ, Frame A J q b (q^n) ∧
      ∃ g : ι, Observation A J b (q^n) q d c (w g) := by
  intro hp
  obtain ⟨b,hb,n,f,g,hg⟩ := (h.and_eventually hp).exists
  exact no_observation hq hb f g hg

theorem subsequence {u : ℕ → ℕ} (hu : ∀ M, ∃ k, M ≤ u k)
    (h : ∀ k, ImageCap A J q (u k) c d w) :
    ∃ᶠ b in atTop, ImageCap A J q b c d w := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨k,hk⟩ := hu M
  exact ⟨u k,hk,h k⟩

theorem no_pole {G : Type} [Fintype G] {W : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {ρ : ℂ}
    (hexp : Gaussian.Explicit W r)
    (hmain : ∀ g, r g 1 = 1 / (d : ℂ))
    (hconj : ∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z))
    (hreal : ∀ x : ℝ, 1 / 2 < x → x < 1 → 0 ≤ (∑ g, r g x).re)
    (hρ₁ : ρ.re < 1)
    (ha : 2 ≤ A) (hcut : ∀ J : ℕ, 1/2 + 51/(2*(exponent A J : ℝ)+100) < ρ.re)
    (hw : ∀ g p, 0 ≤ W g p) (hw' : ∀ g p, W g p ≤ log p.val / p.val)
    (J : ℕ) (hq : 1 < q)
    (hcap : ∀ c : ℝ, 0 < c → ∃ᶠ b in atTop, ImageCap A J q b c d W) :
    ∀ g, r g ρ = 0 := by
  intro g
  by_contra h
  obtain ⟨g',c',hc',hread⟩ := rounded hexp hmain hconj hreal hρ₁ ⟨g,h⟩ ha hcut hw hw' J q hq
  apply cofinal hq (hcap c' hc')
  filter_upwards [hread] with b hb
  obtain ⟨n,f,hg⟩ := hb.1
  exact ⟨n,f,g',hg⟩

end FieldTarget.OrbitRecenter

#print axioms FieldTarget.OrbitRecenter.Frame.unique
#print axioms FieldTarget.OrbitRecenter.no_observation
#print axioms FieldTarget.OrbitRecenter.late
#print axioms FieldTarget.OrbitRecenter.cofinal
#print axioms FieldTarget.OrbitRecenter.subsequence
#print axioms FieldTarget.OrbitRecenter.no_pole
