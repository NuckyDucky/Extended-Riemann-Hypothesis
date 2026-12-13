import RecoveryPacket

/-!
# Prime readings attached to the reconstructed functions

The residues use the inverse-matrix series and no choice of
Dedekind continuation as an argument. Their identification employs
the OpenAI math continuation and prime-series interfaces (Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1).
-/
noncomputable section
namespace FieldTarget.Recovery

open Filter Topology NumberField PrimePairs PrimePairs.RelativeSelector MinimalCompositum
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open Rooted (Reading pull order turn_degree)
open scoped Classical

variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k]
    {f F : ℂ → ℂ} {s : ℂ}

/-- Restore the pole on both sides before taking the relative order. -/
def quotient (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k] (t : ℕ) :=
  let u := Prefix.value K
  let v := Prefix.value k
  (fun s => side u v topSlot s / (2*s-1)) / (fun s => side u v baseSlot s / (2*s-1))^t

theorem quotient_eq (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k] (t : ℕ) :
    quotient K k t = restored K / (restored k)^t := by
  simp only [quotient,top_side,base_side]
  rfl

theorem order_rational (hf : IsContinuation ℚ f) (hs : 0 < s.re) :
    order (restored ℚ) s = orderPerDegree ℚ f (2*s) := by
  rw [restore hf,order,Rooted.order_field ℚ f hs,orderPerDegree]
  simp

theorem relative_order {t : ℕ} (hd : Module.finrank ℚ k * t = Module.finrank ℚ K)
    (hf : IsContinuation K f) (hF : IsContinuation k F) (hs : 0 < s.re) :
    order (quotient K k t) s / (Module.finrank ℚ K : ℂ) =
      orderPerDegree K f (2*s) - orderPerDegree k F (2*s) := by
  rw [quotient_eq,restore hf,restore hF]
  exact Rooted.relative_order hd hf hF hs

theorem rational_reading :
    Reading (primeWeight (1 : Gal(ℚ/ℚ))) (fun s => -order (restored ℚ) s) (Module.finrank ℚ ℚ) := by
  obtain ⟨f,hf,_⟩ := existsContinuation ℚ
  exact pull (OrbitAnalyticTurn.identity hf) (fun s hs => congrArg Neg.neg
    (order_rational hf (by linarith : 0 < s.re)))

def relative (K k : Type) [Field K] [NumberField K] [Field k] [NumberField k]
    (l : ℕ) (s : ℂ) : ℂ :=
  order (quotient K k (l+1)) s / (Module.finrank ℚ K : ℂ) / (l : ℂ)

theorem layer_reading [IsGalois ℚ K] (i : k →+* K) [Fintype (Layer i)] [Nonempty (Layer i)] :
    Reading (AxisLayer.mean i) (relative K k (Fintype.card (Layer i)))
      (Module.finrank ℚ K) := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨F,hF,_⟩ := existsContinuation k
  apply pull (AxisLayer.analytic i hf hF inferInstance)
  intro u hu
  unfold relative AxisLayer.residue
  rw [relative_order (AxisLayer.degree i) hf hF (by linarith : 0 < u.re)]

def turnResidue (s : ℂ) :=
  order (quotient Upper CommutatorField 3) s / 48

theorem turn_formula (hf : IsContinuation Upper f) (hF : IsContinuation CommutatorField F)
    (hs : 0 < s.re) :
    turnResidue s =
      (orderPerDegree Upper f (2*s) - orderPerDegree CommutatorField F (2*s))/2 := by
  rw [turnResidue,← relative_order turn_degree hf hF hs,upper_finrank]
  push_cast
  ring

theorem turn_reading (g : Turn) :
    Reading (primeWeight g.val) turnResidue (Module.finrank ℚ Upper) := by
  obtain ⟨f,hf,_⟩ := existsContinuation Upper
  obtain ⟨F,hF,_⟩ := existsContinuation CommutatorField
  exact pull (OrbitAnalyticTurn.turn g hf hF)
    (fun s hs => turn_formula hf hF (by linarith : 0 < s.re))

theorem turn_at_pole : order (quotient Upper CommutatorField 3) (1/2) = 2 := by
  obtain ⟨g⟩ := turn_nonempty
  have h := (turn_reading g).pole (1/2) (by norm_num)
  norm_num [turnResidue,upper_finrank] at h
  linear_combination 48 * h

end FieldTarget.Recovery
end

#print axioms FieldTarget.Recovery.quotient_eq
#print axioms FieldTarget.Recovery.order_rational
#print axioms FieldTarget.Recovery.relative_order
#print axioms FieldTarget.Recovery.rational_reading
#print axioms FieldTarget.Recovery.layer_reading
#print axioms FieldTarget.Recovery.turn_formula
#print axioms FieldTarget.Recovery.turn_reading
#print axioms FieldTarget.Recovery.turn_at_pole
