import GreenPaint
import GreenDilation
import GreenMoments

/-! Paint can store linear maps as coefficients. Powers of a fixed map are
distinct from powers of its nilpotent mark. The spectral statements are
coordinatewise or finite, with no infinite-series assertion. -/
noncomputable section
namespace GreenOperators
open RecursivePaint GreenPaint Finset

section Error
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Semiring A]

/-- A power inside a labelled coordinate is independent of the cutoff. -/
theorem stored_power (d : ι → ℕ) (i : ι) (T : A) (n : ℕ) :
    coeff d (stroke d i (T ^ n)) {i} = T ^ n := read_stroke _ _ _

theorem marked_power (d : ι → ℕ) (i : ι) (T : A) (n : ℕ) :
    term d (axis i) T ^ n =
      term d (fun j => if j = i then n else 0) (T ^ n) := by
  induction n with
  | zero => simp only [pow_zero, ite_self]; exact (term_one d).symm
  | succ n ih =>
    rw [pow_succ, ih, times, pow_succ]
    congr 1
    funext j
    by_cases h : j = i <;> simp [axis, h]

theorem cutoff (d : ι → ℕ) (i : ι) (T : A) :
    term d (axis i) T ^ (d i + 2) = 0 := by
  rw [marked_power, term_zero]
  exact Or.inl ⟨i, by simp⟩

end Error

/-- The finite geometric series is an exact inverse at the nilpotent cutoff. -/
theorem finite_inverse {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A]
    (d : ι → ℕ) (i : ι) (T : A) :
    let W := term d (axis i) T
    (∑ k ∈ range (d i + 2), W ^ k) * (1 - W) = 1 := by
  intro W
  rw [geom_sum_mul_neg, show W ^ (d i + 2) = 0 from cutoff d i T, sub_zero]

section Chain
variable {𝕜 V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Acting on a column, A acts first. C and Z may be any endomorphisms
of the same module. Neither their commutativity nor invertibility is required. -/
def stages (A C Z B : Module.End 𝕜 V) (n m : ℕ) : Fin 4 → Module.End 𝕜 V :=
  ![B ^ m, Z, C, A ^ n]

def chain (d : Fin 4 → ℕ) (ns : List ℕ) (A C Z B : Module.End 𝕜 V) (n m : ℕ) :=
  wrap (word d (stages A C Z B n m) [0,1,2,3]) ns

theorem chain_apply (d : Fin 4 → ℕ) (ns : List ℕ) (A C Z B : Module.End 𝕜 V)
    (n m : ℕ) (v : V) :
    (coeff d (unwrap _ ns (chain d ns A C Z B n m)) univ) v =
      (B ^ m) (Z (C ((A ^ n) v))) := by
  rw [chain, roundtrip, coeff_word d _ _ (by decide), ite_eq_left (by decide)]
  simp [stages]

theorem individual (d : Fin 4 → ℕ) (ns : List ℕ) (A C Z B : Module.End 𝕜 V)
    (n m : ℕ) (i : Fin 4) :
    coeff d (unwrap _ ns (chain d ns A C Z B n m)) {i} = stages A C Z B n m i := by
  rw [chain, roundtrip]
  apply read_word
  · decide
  · fin_cases i <;> decide

end Chain

/-- A linear change of the stored amplitudes at a fixed list of nonzero roots. -/
def advance {ι : Type} (z : ι → ℂ) : Module.End ℂ (ι → ℂ) where
  toFun v i := v i * (z i)⁻¹
  map_add' v w := by ext i : 1; exact add_mul _ _ _
  map_smul' c v := by ext i : 1; exact mul_assoc _ _ _

def spectral {ι : Type} (z c : ι → ℂ) (s : ℂ) : ι → ℂ :=
  fun i => c i * z i ^ (-s)

theorem spectral_step {ι : Type} (z c : ι → ℂ) (hz : ∀ i, z i ≠ 0) (s : ℂ) :
    advance z (spectral z c s) = spectral z c (s + 1) := by
  funext i
  change (c i * z i ^ (-s)) * (z i)⁻¹ = c i * z i ^ (-(s+1))
  rw [show -(s+1) = -s + -1 by ring, Complex.cpow_add _ _ (hz i),
    Complex.cpow_neg_one, mul_assoc]

theorem finite_super_zeta {ι : Type} (S : Finset ι) (z c : ι → ℂ)
    (hz : ∀ i, z i ≠ 0) (s : ℂ) :
    (∑ i ∈ S, advance z (spectral z c s) i) = ∑ i ∈ S, c i * z i ^ (-(s+1)) := by
  rw [spectral_step z c hz]
  rfl

/-- A single selected operator word can apply a finite multiplicative
convolution in the middle of a longer chain. -/
theorem dilation_chain (d : Fin 4 → ℕ) (ns : List ℕ)
    (A Z B : Module.End ℝ (ℝ → ℝ)) (n m : ℕ) (S T : Finset ℕ) (a b : ℕ → ℝ)
    (v : ℝ → ℝ) :
    (coeff d (unwrap _ ns (chain d ns A (GreenDilation.U S a * GreenDilation.U T b)
      Z B n m)) univ) v =
      (B ^ m) (Z ((∑ i ∈ S, ∑ j ∈ T, (a i * b j) • GreenDilation.shift (i*j))
        ((A ^ n) v))) := by
  rw [chain_apply, GreenDilation.U_mul]

section Tandem
open GreenMoments

/-- Multiplication of the operators adds the chosen changes of base. -/
theorem apply_translations {ι : Type} (N : ℕ) (h : ι → ℂ) (l : List ι) (x : ℂ) :
    ((l.map (fun i => pascal N (h i) : ι → Module.End ℂ (Fin N → ℂ))).prod) (v N x) =
      v N (x + (l.map h).sum) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp, ih, translate]
    congr 1
    ring

/-- Select any tagged subword at any finite nesting depth, and read any
power r supported by the stored vector. Each chosen shift is used once. -/
theorem painted_translations {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ)
    (d : ι → ℕ) (ns : List ℕ) (h : ι → ℂ) (l : List ι) (hl : l.Nodup)
    (s : Finset ι) (hs : s ⊆ l.toFinset) (x : ℂ) (r : Fin N) :
    let q : ι → Module.End ℂ (Fin N → ℂ) := fun i => pascal N (h i)
    (coeff d (unwrap _ ns (wrap (word d q l) ns)) s) (v N x) r =
      (x + ((l.filter (fun i => i ∈ s)).map h).sum) ^ r.val := by
  intro q
  rw [roundtrip, coeff_word d q l hl s, ite_eq_left hs, apply_translations]
  rfl

/-- Even allowing a constant term, a scalar affine update cannot supply
the next square from just the first power for arbitrary complex inputs. -/
theorem need_quadratic (h : ℂ) :
    ¬ ∃ a b : ℂ, ∀ x : ℂ, a * x + b = (x+h)^2 := by
  rintro ⟨a,b,e⟩
  have conflict : (0 : ℂ) = 2 := by
    linear_combination e 1 + e (-1) - 2 * e 0
  norm_num at conflict

end Tandem

#print axioms apply_translations
#print axioms painted_translations
#print axioms need_quadratic
#print axioms stored_power
#print axioms marked_power
#print axioms cutoff
#print axioms finite_inverse
#print axioms chain_apply
#print axioms individual
#print axioms spectral_step
#print axioms finite_super_zeta
#print axioms dilation_chain
end GreenOperators
