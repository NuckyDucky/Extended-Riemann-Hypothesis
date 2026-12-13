import RootedOrders
import AxisSparse

/-!
# Prime series on the half-scale coordinate

The change of variable acts on the *series* as well as on its poles.
The factor two restores each residue. The inverse direction puts a
certificate in the original Gaussian interface without changing the weights.
The prime-series interface and Gaussian ingredients are based on OpenAI
math, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.Rooted
open Filter Topology NumberField PrimePairs PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical

structure Reading (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (n : ℕ) : Prop where
  series : ∃ G : ℂ → ℂ,
    (∀ s : ℂ, 1/4 < s.re → AnalyticAt ℂ (fun u => G u - r s / (u-s)) s) ∧
    (∀ s : ℂ, 1/2 < s.re → r s = 0 ∧
      HasSum (fun p : Nat.Primes => 2 * ((w p : ℂ) *
        Complex.exp ((1 - 2*s) * ↑(Real.log p.val)))) (G s))
  pole (s : ℂ) (hs : s.re = 1/2) : r s = if 2*s = 1 then 1 / (n : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  bound (p : Nat.Primes) : w p ≤ Real.log p.val / p.val

variable {w : Nat.Primes → ℝ} {r R : ℂ → ℂ} {n : ℕ}

lemma twice (s : ℂ) : (2*s).re = 2*s.re := by simp [two_mul]

lemma half (z : ℂ) : (z/2).re = z.re/2 := by simp

private theorem principal (x y c : ℂ) : 2 * (c / (2*x - 2*y)) = c / (x-y) := by
  rw [← mul_sub, mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

theorem pull (h : PrimeAnalytic w r n) (hr : ∀ s : ℂ, 1/4 < s.re → R s = r (2*s)) :
    Reading w R n := by
  obtain ⟨F,hF,sum⟩ := h.hasResidues
  refine ⟨⟨fun s => 2*F (2*s), ?_, ?_⟩, ?_, h.nonneg,h.le⟩
  · intro s hs
    have a := (hF (2*s) (by rw [twice]; linarith)).comp
      (SuperZeta.Multiplicity.scale_analytic 2 s)
    have b : AnalyticAt ℂ (fun u => 2 * (F (2*u) - r (2*s) / (2*u - 2*s))) s :=
      analyticAt_const.mul a
    simp only [mul_sub (2:ℂ) (F _) _,principal] at b
    rwa [hr s hs]
  · intro s hs
    obtain ⟨h0,h1⟩ := sum (2*s) (by rw [twice]; linarith)
    exact ⟨(hr s (by linarith)).trans h0,h1.mul_left 2⟩
  · intro s hs
    rw [hr s (by linarith)]
    exact h.boundary _ (by rw [twice,hs]; norm_num)

theorem push (h : Reading w R n) : PrimeAnalytic w (fun z => R (z/2)) n := by
  obtain ⟨G,hG,sum⟩ := h.series
  refine ⟨⟨fun z => (2:ℂ)⁻¹ * G (z/2), ?_, ?_⟩, ?_, h.nonneg,h.bound⟩
  · intro z hz
    have a : AnalyticAt ℂ (fun u : ℂ => u/2) z := by fun_prop
    have b := AnalyticAt.comp (f := fun u : ℂ => u/2) (x := z)
      (hG (z/2) (by rw [half]; linarith)) a
    have c : AnalyticAt ℂ (fun u => (2:ℂ)⁻¹ * (G (u/2) - R (z/2) / (u/2 - z/2))) z :=
      analyticAt_const.mul b
    have scale (u : ℂ) : (2:ℂ)⁻¹ * (R (z/2) / (u/2 - z/2)) = R (z/2) / (u-z) := by
      rw [← sub_div, div_div_eq_mul_div]
      simp only [div_eq_mul_inv]
      ring
    simpa only [mul_sub ((2:ℂ)⁻¹) (G _) _,scale] using c
  · intro z hz
    obtain ⟨h0,h1⟩ := sum (z/2) (by rw [half]; linarith)
    refine ⟨h0, ?_⟩
    simpa only [show 2*(z/2)=z by ring,
      inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)] using h1.mul_left (2:ℂ)⁻¹
  · intro z hz
    rw [h.pole (z/2) (by rw [half,hz]),show 2*(z/2)=z by ring]

open MinimalCompositum

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
  {f F : ℂ → ℂ} {s : ℂ}

/-- The rational sign is negative because the identity series measures
minus the order. The following relative channels have the opposite sign. -/
theorem rational_reading (hf : IsContinuation ℚ f) :
    Reading (primeWeight (1 : Gal(ℚ/ℚ))) (fun s => -order roots s) (Module.finrank ℚ ℚ) :=
  pull (OrbitAnalyticTurn.identity hf) (fun s hs => congrArg Neg.neg
    (order_roots hf (by linarith : 0 < s.re)))

def relative (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
    (l : ℕ) (f F : ℂ → ℂ) (s : ℂ) : ℂ :=
  order (quotient K k (l+1) f F) s / (Module.finrank ℚ K : ℂ) / (l : ℂ)

theorem layer_reading [IsGalois ℚ K] (i : k →+* K) [Fintype (Layer i)] [Nonempty (Layer i)]
    (hf : IsContinuation K f) (hF : IsContinuation k F) :
    Reading (AxisLayer.mean i) (relative K k (Fintype.card (Layer i)) f F)
      (Module.finrank ℚ K) := by
  apply pull (AxisLayer.analytic i hf hF inferInstance)
  intro u hu
  unfold relative AxisLayer.residue
  rw [relative_order (AxisLayer.degree i) hf hF (by linarith : 0 < u.re)]

theorem turn_degree : Module.finrank ℚ CommutatorField * 3 = Module.finrank ℚ Upper := by
  let := Fintype.ofFinite Turn
  have h := AxisLayer.degree lowerInclusion
  change Module.finrank ℚ CommutatorField * (Fintype.card Turn + 1) =
    Module.finrank ℚ Upper at h
  rw [← Nat.card_eq_fintype_card,turn_card] at h
  exact h

def turnResidue (f F : ℂ → ℂ) (s : ℂ) :=
  order (quotient Upper CommutatorField 3 f F) s / 48

theorem turn_formula (hf : IsContinuation Upper f) (hF : IsContinuation CommutatorField F)
    (hs : 0 < s.re) :
    turnResidue f F s =
      (orderPerDegree Upper f (2*s) - orderPerDegree CommutatorField F (2*s))/2 := by
  rw [turnResidue,← relative_order turn_degree hf hF hs,upper_finrank]
  push_cast
  ring

theorem turn_reading (g : Turn) (hf : IsContinuation Upper f)
    (hF : IsContinuation CommutatorField F) :
    Reading (primeWeight g.val) (turnResidue f F) (Module.finrank ℚ Upper) :=
  pull (OrbitAnalyticTurn.turn g hf hF)
    (fun s hs => turn_formula hf hF (by linarith : 0 < s.re))

theorem turn_at_pole (hf : IsContinuation Upper f) (hF : IsContinuation CommutatorField F) :
    order (quotient Upper CommutatorField 3 f F) (1/2) = 2 := by
  obtain ⟨g⟩ := turn_nonempty
  have h := (turn_reading g hf hF).pole (1/2) (by norm_num)
  norm_num [turnResidue,upper_finrank] at h
  linear_combination 48 * h

/-- The transformed prime series uses the same real weights at the very
same regular scales. A different direction may win at each power. -/
theorem force {G : Type} [Fintype G] [Nonempty G] (j : G → Gal(K/ℚ))
    (h : Reading (fun p => (∑ g, primeWeight (j g) p) / Fintype.card G) R
      (Module.finrank ℚ K))
    (sign : ∀ x : ℝ, 1/4 < x → x < 1/2 → 0 ≤ (R x).re)
    (hl : 1/4 < s.re) (hu : s.re < 1/2) (hit : R s ≠ 0) :
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q →
      AxisSparse.DenseAt q P (fun a => ∃ g, a.Excess (j g)⁻¹) := by
  apply AxisSparse.signal j (push h) _ (z := 2*s)
    (by rw [twice]; linarith) (by rw [twice]; linarith)
  · rwa [show (2*s)/2=s by ring]
  · intro x hx hx'
    have hx2 := sign (x/2) (by linarith) (by linarith)
    push_cast at hx2
    exact hx2

theorem single (g : Gal(K/ℚ)) (h : Reading (primeWeight g) R (Module.finrank ℚ K))
    (sign : ∀ x : ℝ, 1/4 < x → x < 1/2 → 0 ≤ (R x).re)
    (hl : 1/4 < s.re) (hu : s.re < 1/2) (hit : R s ≠ 0) :
    ∃ P : ScaleParams, ∀ q : ℕ, 1 < q →
      AxisSparse.DenseAt q P (fun a => a.Excess g⁻¹) := by
  simpa only [exists_const] using
    (force (K := K) (fun _ : Unit => g) (R := R) (by simpa using h) sign hl hu hit)

end FieldTarget.Rooted
end

#print axioms FieldTarget.Rooted.twice
#print axioms FieldTarget.Rooted.half
#print axioms FieldTarget.Rooted.pull
#print axioms FieldTarget.Rooted.push
#print axioms FieldTarget.Rooted.rational_reading
#print axioms FieldTarget.Rooted.layer_reading
#print axioms FieldTarget.Rooted.turn_degree
#print axioms FieldTarget.Rooted.turn_formula
#print axioms FieldTarget.Rooted.turn_reading
#print axioms FieldTarget.Rooted.turn_at_pole
#print axioms FieldTarget.Rooted.force
#print axioms FieldTarget.Rooted.single
