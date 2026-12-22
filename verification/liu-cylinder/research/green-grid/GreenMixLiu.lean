import GreenMixWorkflow
import DedekindRelativePrimeArea

/-! A comparison with the one-sided Frobenius tests in Liu, sections 2 and 7.
This file does not import an interval inequality. -/
noncomputable section
namespace GreenMix.Liu
open GreenFixedCoverage GreenFixedCharge GreenTower FieldTarget Finset Real
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def deg (F : Type) [Field F] [NumberField F] : ℝ := Module.finrank ℚ F
def prime (n : ℕ) : ℝ := if n.Prime then 1 else 0
def mass (M : ℕ) (w h : ℕ → ℝ) := ∑ n ∈ range M, w n * h n

def L (E : Over F) (η : ℝ) := deg E.M - (1-η)*deg F
def color (E : Over F) (η : ℝ) (n : ℕ) :=
  deg E.M * (prime n-hit E.M n) - (1-η)*deg F * (prime n-hit F n)

theorem coeff_nonneg (E : Over F) {η : ℝ} (hη : 0 ≤ η) : 0 ≤ L E η := by
  have h : Module.finrank ℚ F ≤ Module.finrank ℚ E.M :=
    LinearMap.finrank_le_finrank_of_injective (f := E.emb.toLinearMap) E.emb.injective
  have he : deg F ≤ deg E.M := Nat.cast_le.mpr h
  have hd : 0 ≤ deg F := Nat.cast_nonneg _
  unfold L
  nlinarith

theorem classes [IsGalois ℚ F] (E : Over F) (η : ℝ) {n : ℕ} (hp : n.Prime)
    (hF : ¬ (n : ℤ) ∣ NumberField.discr F) (hE : ¬ (n : ℤ) ∣ NumberField.discr E.M) :
    color E η n = if rationalPrimeSplitsCompletely E.M n then 0
      else if rationalPrimeSplitsCompletely F n then deg E.M else L E η := by
  let : Algebra F E.M := E.emb.toRingHom.toAlgebra
  by_cases he : rationalPrimeSplitsCompletely E.M n
  · have hf := rationalPrimeSplitsCompletely_of_tower F E.M hp hF hE he
    simp [color,prime,hit,hp,he,hf]
  · by_cases hf : rationalPrimeSplitsCompletely F n <;> simp [color,prime,hit,hp,he,hf,L]

theorem color_bounds [IsGalois ℚ F] (E : Over F) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    {n : ℕ} (hF : ¬ (n : ℤ) ∣ NumberField.discr F) (hE : ¬ (n : ℤ) ∣ NumberField.discr E.M) :
    0 ≤ color E η n ∧ color E η n ≤ deg E.M := by
  have hd : 0 ≤ deg E.M := Nat.cast_nonneg _
  by_cases hp : n.Prime
  · rw [classes E η hp hF hE]
    split
    · exact ⟨le_rfl,hd⟩
    split
    · exact ⟨hd,le_rfl⟩
    exact ⟨coeff_nonneg E hη,sub_le_self _ (mul_nonneg (sub_nonneg.mpr hη') (Nat.cast_nonneg _))⟩
  · simp [color,prime,hit,hp,hd]

theorem complement (E : Over F) (η δ u : ℝ) (T : Finset ℕ) :
    let M := top δ u
    let w := W δ u T
    let A := baseline M w
    η*deficit F δ u T - extra E δ u T =
      mass M w (color E η) - (L E η-η)*A + L E η*(A-mass M w prime) := by
  dsimp only
  have hm (M : ℕ) (w : ℕ → ℝ) :
      mass M w (color E η) = L E η * mass M w prime - splitMass E.M M w +
        (1-η)*splitMass F M w := by
    unfold mass splitMass
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun n _ => ?_)
    unfold color L deg
    ring
  rw [hm]
  unfold deficit extra
  ring

/-- After specializing the interval inequality to Liu's two intervals,
the height at x removes the x dependence from the diagonal. -/
theorem two_intervals (C x : ℝ) :
    C + exp (x/2)^2 * exp (-x) * C = 2*C := by
  rw [sq,← exp_add,← exp_add,show x/2+x/2 + -x = 0 by ring,exp_zero]
  ring

/-- The scalar normalization of Liu's q in terms of his interval excess. -/
theorem centered {C B x m q excess : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ B) (hm : 0 < m)
    (hd : excess ≤ C + exp (x/2)^2 * exp (-x)*C)
    (hq : q = excess + B/m * (2 + exp (-x/2))) :
    q ≤ 2*C + 3*(B/m) := by
  rw [two_intervals] at hd
  have he : exp (-x/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [hq]
  nlinarith [mul_le_mul_of_nonneg_left he (div_nonneg hb hm.le)]

theorem payment {S : Finset (Over F)} {η δ u : ℝ}
    (h : ∀ T, Full (u+1) (stop δ u) T → exp (u/2) < η*deficit F δ u T →
      ∃ E ∈ S, let w := W δ u T
               let M := top δ u
               let A := baseline M w
               mass M w (color E η) - (L E η-η)*A + L E η*(A-mass M w prime) ≤ exp (u/2)) :
    Fraction S η δ u := by
  intro T hf ht
  obtain ⟨E,he,hb⟩ := h T hf ht
  refine ⟨E,he,sub_le_comm.mp ?_⟩
  rw [complement]
  exact hb

#print axioms coeff_nonneg
#print axioms classes
#print axioms color_bounds
#print axioms complement
#print axioms two_intervals
#print axioms centered
#print axioms payment
/-! Charge the approximation error of a nonnegative collection of one-sided
tests on the *same* mask. The smoothed estimates are explicit inputs. -/

variable {E : Over F} {η δ u : ℝ}
    {T : Finset ℕ} {ι : Type*}

def blend (J : Finset ι) (l : ι → ℝ) (K : ι → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ J, l j * K j n

def missed (M : ℕ) (w v : ℕ → ℝ) :=
  ∑ n ∈ range M, prime n * max (w n - v n) 0

theorem upper (J : Finset ι) (l : ι → ℝ) (K : ι → ℕ → ℝ) (b : ι → ℝ)
    (M : ℕ) (w h : ℕ → ℝ) {d : ℝ}
    (hl : ∀ j ∈ J, 0 ≤ l j) (hh : ∀ n < M, 0 ≤ h n ∧ h n ≤ d * prime n)
    (hb : ∀ j ∈ J, mass M (K j) h ≤ b j) :
    mass M w h ≤ (∑ j ∈ J, l j * b j) + d * missed M w (blend J l K) := by
  have eq : mass M (blend J l K) h = ∑ j ∈ J, l j * mass M (K j) h := by
    simp only [mass,blend,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have h1 : mass M (blend J l K) h ≤ ∑ j ∈ J, l j * b j :=
    eq.trans_le (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (hl j hj))
  refine le_trans ?_ (add_le_add h1 (le_refl _))
  simp only [mass,missed,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hp,hq⟩ := hh n (mem_range.mp hn)
  have he := mul_le_mul (le_max_left (w n - blend J l K n) 0) hq hp (le_max_right _ _)
  linarith only [he]

/-- A sufficient finite comparison. C is the per-test diagonal constant.
B is the integral of Liu's smoothing kernel at the central shift.
The caller supplies upper estimates on the translated tests at the desired cutoff. -/
theorem compare (J : Finset ι) (l x : ι → ℝ) (K : ι → ℕ → ℝ) (B C : ℝ)
    (hl : ∀ j ∈ J, 0 ≤ l j)
    (hc : ∀ n < top δ u, 0 ≤ color E η n ∧ color E η n ≤ deg E.M)
    (hb : ∀ j ∈ J, mass (top δ u) (K j) (color E η) ≤
      (L E η-η)*(B * exp (x j/2) + 2*deg E.M*C + B*(2+exp (-x j/2))))
    (budget :
      (∑ j ∈ J, l j * ((L E η-η)*(B * exp (x j/2) + 2*deg E.M*C + B*(2+exp (-x j/2))))) +
      deg E.M * missed (top δ u) (W δ u T) (blend J l K) -
      (L E η-η)*baseline (top δ u) (W δ u T) +
      L E η*(baseline (top δ u) (W δ u T) - mass (top δ u) (W δ u T) prime)
        ≤ exp (u/2)) :
    η*deficit F δ u T - exp (u/2) ≤ extra E δ u T := by
  apply sub_le_comm.mp
  rw [complement]
  have hc' : ∀ n < top δ u, 0 ≤ color E η n ∧ color E η n ≤ deg E.M * prime n := by
    intro n hn
    by_cases hp : n.Prime
    · simpa only [prime,hp,ite_true,mul_one] using hc n hn
    · simp [prime,color,hit,hp]
  have hu := upper J l K _ (top δ u) (W δ u T) _ hl hc' hb
  exact le_trans (add_le_add (sub_le_sub hu (le_refl _)) (le_refl _)) budget

theorem group_mass {d e η : ℝ} (hd : d ≠ 0) :
    (e-e/d)*(e-(1-η)*d)+(e/d-1)*e = e*((e-(1-η)*d)-η) := by
  field_simp
  ring

#print axioms group_mass
#print axioms upper
#print axioms compare
end GreenMix.Liu
