import RecoveryLimit

/-!
# An explicit field reading

The two limits in the definition depend on the sequence alone.
Convergence of both is proved before we use the result to test zeros.
The continuation interface and the analytic identification used in
Prefix.precision come from OpenAI math, Apache-2.0,
0a7d702ba75db81ba09de7600adeefcd637588c1.
-/
noncomputable section
namespace FieldTarget.Recovery
open Filter Topology NumberField SuperZeta
open OAI.NumberTheory.ExtendedRiemannHypothesis

def coefficient (u : ℕ → ℂ) (k : ℕ) : ℂ :=
  limUnder atTop (fun n => extract k n u)

def recover (u : ℕ → ℂ) (s : ℂ) :=
  ∑' k, coefficient u k * (s-1)^k

variable {u : ℕ → ℂ} {H : ℂ → ℂ}

theorem coefficient_eq (h : Differentiable ℂ H) (a : Accurate H u) (k : ℕ) :
    coefficient u k = taylor H k :=
  (convergence h a k).limUnder_eq

theorem reconstruction (h : Differentiable ℂ H) (a : Accurate H u) (s : ℂ) :
    HasSum (fun k => coefficient u k * (s-1)^k) (H s) := by
  simp only [coefficient_eq h a]
  exact expansion h s

theorem reconstruct (h : Differentiable ℂ H) (a : Accurate H u) :
    recover u = H :=
  funext fun s => (reconstruction h a s).tsum_eq

def reading (K : Type) [Field K] [NumberField K] := recover (Prefix.value K)

variable {K : Type} [Field K] [NumberField K] {f : ℂ → ℂ} {s : ℂ}

theorem reading_eq (hf : IsContinuation K f) : reading K = Series.model K f :=
  reconstruct (Series.entire hf) (Prefix.precision hf)

theorem reading_zero (hf : IsContinuation K f) (hp : 0 < s.re) :
    reading K s = 0 ↔ f (2*s) = 0 := by
  rw [reading_eq hf,Series.model,mul_eq_zero,or_iff_right
    (pow_ne_zero _ (Spectrum.riemannFactor_ne_zero hp))]

theorem spec (K : Type) [Field K] [NumberField K] : Prefix.Matches K (reading K) := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  rw [reading_eq hf]
  obtain ⟨C,hC,he⟩ := Prefix.precision hf
  exact ⟨Series.entire hf,C,hC,he.frequently⟩

theorem identify (a : Prefix.Matches K H) : H = reading K := by
  obtain ⟨f,hf,_⟩ := existsContinuation K
  obtain ⟨hd,C,_,hit⟩ := a
  obtain ⟨B,_,good⟩ := Prefix.precision hf
  rw [reading_eq hf]
  apply Prefix.rigidity hd (Series.entire hf) (C := C+B)
  apply (hit.and_eventually good).mono
  intro n hn
  have tri := dist_triangle (H (Prefix.x n)) (Prefix.value K n) (Series.model K f (Prefix.x n))
  simp only [dist_eq_norm] at tri
  refine tri.trans ?_
  rw [norm_sub_rev (Prefix.value K n),add_mul]
  exact add_le_add hn.1 hn.2

def restored (K : Type) [Field K] [NumberField K] (s : ℂ) :=
  reading K s / (2*s-1)

theorem restore (hf : IsContinuation K f) : restored K = Rooted.field K f := by
  funext u
  simp only [restored,reading_eq hf,Series.model,Rooted.field,Pi.mul_apply,Pi.pow_apply,
    Function.comp_apply,meromorphicZeta,mul_div_assoc]

end FieldTarget.Recovery
end

#print axioms FieldTarget.Recovery.coefficient_eq
#print axioms FieldTarget.Recovery.reconstruction
#print axioms FieldTarget.Recovery.reconstruct
#print axioms FieldTarget.Recovery.reading_eq
#print axioms FieldTarget.Recovery.reading_zero
#print axioms FieldTarget.Recovery.spec
#print axioms FieldTarget.Recovery.identify
#print axioms FieldTarget.Recovery.restore
