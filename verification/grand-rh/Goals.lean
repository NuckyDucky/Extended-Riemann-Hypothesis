import Mathlib

/-!
# Critical-line goals

The variable is in unitary normalization, with center 1/2. All RH statements below
are propositions. The theorems compare them or give reductions with explicit inputs.
For families absent from Mathlib, a supplied catalogue determines the scope.
No assertion of automorphy or completeness of any such catalogue is implicit.
-/

noncomputable section
open scoped MatrixGroups ComplexConjugate
open NumberField
namespace GrandRH

universe u

def OnLine (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1 / 2

def FamilyRH {ι : Type u} (L : ι → ℂ → ℂ) : Prop := ∀ i, OnLine (L i)

theorem onLine_congr {L F : ℂ → ℂ}
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 → (L s = 0 ↔ F s = 0)) :
    OnLine L ↔ OnLine F :=
  ⟨fun H s a b z ↦ H s a b ((h s a b).mpr z),
   fun H s a b z ↦ H s a b ((h s a b).mp z)⟩

/-- Finite products of functions have exactly the union of their zero sets. -/
theorem onLine_prod_iff {ι : Type u} (S : Finset ι) (L : ι → ℂ → ℂ) :
    OnLine (fun s ↦ ∏ i ∈ S, L i s) ↔ ∀ i ∈ S, OnLine (L i) := by
  classical
  constructor
  · exact fun H i hi s a b z ↦ H s a b (Finset.prod_eq_zero hi z)
  · intro H s a b z
    obtain ⟨i, hi, zi⟩ := Finset.prod_eq_zero_iff.mp z
    exact H i hi s a b zi

/-! ## Zeta and Dirichlet characters -/

theorem zeta_iff : OnLine riemannZeta ↔ RiemannHypothesis := by
  constructor
  · intro H s z nt _
    exact H s (lt_of_not_ge fun hs ↦ nt ((riemannZeta_eq_zero_iff_of_re_nonpos hs).mp z))
      (lt_of_not_ge fun hs ↦ riemannZeta_ne_zero_of_one_le_re hs z) z
  · intro H s a b z
    apply H s z
    · rintro ⟨n, rfl⟩
      norm_num at a
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro rfl
      simp at b

open DirichletCharacter

def DirichletRH : Prop :=
  ∀ (N : ℕ) [NeZero N], FamilyRH (LFunction (N := N))

theorem DirichletRH.riemann (H : DirichletRH) : RiemannHypothesis := by
  apply zeta_iff.mp
  simpa only [LFunction_modOne_eq] using H 1 (1 : DirichletCharacter ℂ 1)

/-- Extra Euler factors at a larger modulus are units throughout the open strip. -/
theorem changeLevel_iff {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N)
    (χ : DirichletCharacter ℂ M) :
    OnLine (LFunction (changeLevel h χ)) ↔ OnLine (LFunction χ) := by
  refine onLine_congr fun s a b ↦ ?_
  have ne : s ≠ 1 := by rintro rfl; simp at b
  rw [LFunction_changeLevel h χ (.inr ne), mul_eq_zero, or_iff_left_iff_imp]
  intro hp
  obtain ⟨p, pp, zp⟩ := Finset.prod_eq_zero_iff.mp hp
  have prime := Nat.prime_of_mem_primeFactors pp
  have small : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)) ?_
    rw [Complex.norm_natCast_cpow_of_pos prime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast prime.one_lt) (neg_neg_of_pos a)
  rw [← sub_eq_zero.mp zp, norm_one] at small
  exact (lt_irrefl _ small).elim

theorem dirichlet_iff_primitive :
    DirichletRH ↔ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → OnLine (LFunction χ) := by
  refine ⟨fun H N _ χ _ ↦ H N χ, ?_⟩
  intro H N _ χ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := (changeLevel_iff χ.conductor_dvd_level χ.primitiveCharacter).mpr
    (H _ _ χ.primitiveCharacter_isPrimitive)
  rwa [changeLevel_primitiveCharacter] at h

/-! ## Number fields

Mathlib gives the series on Re s > 1. Require existence of continuation as well as
the zero statement, so missing continuation cannot make a goal vacuously true.
-/

def Continues (series L : ℂ → ℂ) (pole : ℂ) : Prop :=
  DifferentiableOn ℂ L {pole}ᶜ ∧ ∀ s : ℂ, 1 < s.re → L s = series s

def ContinuationRH (series : ℂ → ℂ) (pole : ℂ) : Prop :=
  ∃ L, Continues series L pole ∧ OnLine L

def DedekindRH : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], ContinuationRH (dedekindZeta K) 1

/-- The possible pole of a unitary norm twist has real part one. -/
def HeckeRH : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (χ : HeckeCharacter (𝓞 K) K),
    (∀ x, ‖χ x‖ = 1) → ∃ p : ℂ, p.re = 1 ∧ ContinuationRH (HeckeCharacter.LSeries χ) p

/-- A choice of continuation gives the same strip goal as any other choice. -/
theorem continuation_iff {series L : ℂ → ℂ} {p : ℂ} (hp : p.re = 1)
    (h : Continues series L p) : ContinuationRH series p ↔ OnLine L := by
  refine ⟨?_, fun H ↦ ⟨L, h, H⟩⟩
  rintro ⟨F, hf, H⟩ s a b z
  have pc : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) p).isPreconnected
  have two : (2 : ℂ) ∈ ({p}ᶜ : Set ℂ) := by
    change (2 : ℂ) ≠ p
    rintro rfl
    norm_num at hp
  have eq : Set.EqOn F L {p}ᶜ := by
    refine (hf.1.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (h.1.analyticOnNhd isOpen_compl_singleton) pc two ?_
    exact Filter.eventually_of_mem
      ((Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))
      (fun t ht ↦ (hf.2 t ht).trans (h.2 t ht).symm)
  exact H s a b ((eq (show s ≠ p from fun e ↦ b.ne ((congrArg Complex.re e).trans hp))).trans z)

/-! ## Holomorphic cusp forms and the discriminant -/

/-- Supply the selection of primitive normalized eigenforms at each group and weight.
Arbitrary linear combinations of eigenforms need not have the expected zeros. -/
def HolomorphicRH (newforms : ∀ (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (k : ℤ), Set (CuspForm Γ k)) : Prop :=
  ∀ (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (hk : 0 < k),
    FamilyRH (fun f : newforms Γ k ↦ fun s ↦ ModularForm.L hk f.val (s + (k - 1 : ℂ) / 2))

def deltaL (s : ℂ) : ℂ :=
  ModularForm.L (k := 12) (by decide) CuspForm.discriminant (s + 11 / 2)

def DeltaRH : Prop := OnLine deltaL

theorem HolomorphicRH.delta {newforms} (H : HolomorphicRH newforms)
    (mem : CuspForm.discriminant ∈ newforms 𝒮ℒ 12) : DeltaRH := by
  have h := H 𝒮ℒ 12 (by decide) ⟨CuspForm.discriminant, mem⟩
  rw [show ((12 : ℤ) - 1 : ℂ) = 11 by norm_num] at h
  exact h

theorem delta_iff_classical : DeltaRH ↔ ∀ z : ℂ, 11 / 2 < z.re → z.re < 13 / 2 →
    ModularForm.L (k := 12) (by decide) CuspForm.discriminant z = 0 → z.re = 6 := by
  constructor
  · intro H z a b h
    have hz : deltaL (z - 11 / 2) = 0 := by simpa [deltaL] using h
    have c := H (z - 11 / 2) (by norm_num; linarith) (by norm_num; linarith) hz
    norm_num at c
    linarith
  · intro H z a b h
    have c := H (z + 11 / 2) (by norm_num; linarith) (by norm_num; linarith) h
    norm_num at c
    linarith

/-- Data to supply for the positive symmetric powers of Δ. The local pair is
α and α⁻¹, with trace fixed by the actual Fourier coefficients of Δ. -/
structure DeltaTower where
  α : Nat.Primes → ℂ
  unitary : ∀ p, ‖α p‖ = 1
  trace_eq : ∀ p, α p + (α p)⁻¹ =
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p.val /
      (p.val : ℂ) ^ ((11 : ℂ) / 2)
  L : ℕ → ℂ → ℂ
  first : L 1 = deltaL
  entire : ∀ j, 1 ≤ j → Differentiable ℂ (L j)
  euler : ∀ j, 1 ≤ j → ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes ↦
    ∏ r ∈ Finset.range (j + 1),
      (1 - α p ^ (j - r) * (α p)⁻¹ ^ r * (p.val : ℂ) ^ (-s))⁻¹) (L j s)

def DeltaTowerRH (D : DeltaTower) : Prop := ∀ j, 1 ≤ j → OnLine (D.L j)

theorem deltaTower_iff (D : DeltaTower) :
    DeltaTowerRH D ↔ DeltaRH ∧ ∀ j, 2 ≤ j → OnLine (D.L j) := by
  refine ⟨fun h ↦ ⟨by simpa only [D.first, DeltaRH] using h 1 le_rfl,
    fun j hj ↦ h j (by omega)⟩, ?_⟩
  rintro ⟨h, H⟩ j hj
  rcases hj.eq_or_lt with rfl | hj
  · rwa [D.first]
  exact H j hj

/-! ## Standard functions in unitary normalization

The remaining goals are relative to supplied sets of completed standard functions.
The data below check analytic conventions. They do not define cuspidality, prove
functoriality, or identify which representations occur. Completion is important
when a gamma pole in the strip cancels a zero of a finite L-function.
-/

structure Standard (d : ℕ) where
  coeff : ℕ → ℂ
  normalized : coeff 1 = 1
  conductor : ℕ
  positive : 0 < conductor
  shift : Fin d → ℂ
  shift_bound : ∀ i, -(1 : ℝ) / 2 < (shift i).re
  Λ : ℂ → ℂ
  continuation : MeromorphicOn Λ Set.univ
  regular : ∀ s : ℂ, 0 < s.re → s.re < 1 → DifferentiableAt ℂ Λ s
  series : ∀ s : ℂ, 1 < s.re → ∃ v, LSeriesHasSum coeff s v ∧
    Λ s = (conductor : ℂ) ^ (s / 2) * (∏ i, Complex.Gammaℝ (s + shift i)) * v
  ε : ℂ
  unit : ‖ε‖ = 1
  equation : ∀ s : ℂ, 0 < s.re → s.re < 1 → Λ s = ε * conj (Λ (1 - conj s))

def StandardRH {d : ℕ} (S : Set (Standard d)) : Prop :=
  FamilyRH (fun f : S ↦ f.val.Λ)

/-- The functional equation reduces the entire strip to its right half. -/
theorem Standard.right_iff {d : ℕ} (f : Standard d) :
    OnLine f.Λ ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → f.Λ s ≠ 0 := by
  refine ⟨fun h s a b z ↦ a.ne' (h s (by linarith) b z), ?_⟩
  intro H s a b z
  rcases lt_trichotomy s.re (1 / 2) with lt | eq | gt
  · have ne : f.ε ≠ 0 := by
      intro e
      simpa [e] using f.unit
    rw [f.equation s a b] at z
    have hz : f.Λ (1 - conj s) = 0 := by simpa using (mul_eq_zero.mp z).resolve_left ne
    exact (H (1 - conj s) (by simp; linarith) (by simp; linarith) hz).elim
  · exact eq
  · exact (H s gt b z).elim

/-- Supply the completed L-functions of primitive Maass cusp forms over ℚ. -/
def MaassRH (maass : Set (Standard 2)) : Prop := StandardRH maass

/-- Supply the degree j+1 lifts of GL₂ over ℚ for each positive j. -/
def SymmetricPowerRH (powers : ∀ j : ℕ, Set (Standard (j + 1))) : Prop :=
  ∀ j, 1 ≤ j → StandardRH (powers j)

/-- The degree over ℚ of a rank n standard function over K is n [K : ℚ]. -/
abbrev Catalogue := ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ),
  Set (Standard (n * Module.finrank ℚ K))

def RankRH (C : Catalogue.{u}) (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K], StandardRH (C K n)

def CuspidalRH (C : Catalogue) : Prop := ∀ n, 1 ≤ n → RankRH C n

theorem cuspidal_iff (C : Catalogue) :
    CuspidalRH C ↔ RankRH C 1 ∧ RankRH C 2 ∧ ∀ n, 3 ≤ n → RankRH C n := by
  refine ⟨fun h ↦ ⟨h 1 le_rfl, h 2 (by decide), fun n hn ↦ h n (by omega)⟩, ?_⟩
  rintro ⟨h1, h2, H⟩ n hn
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h
  · exact h1
  · exact h2
  · exact H _ h

/-- A family over K inherits the goal if each member divides a catalogued
completion throughout the strip. The extra factor may itself have zeros. -/
theorem CuspidalRH.specialize {C : Catalogue.{u}} (H : CuspidalRH C)
    (K : Type u) [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    {ι : Type*} (L : ι → ℂ → ℂ)
    (lift : ∀ i, ∃ f ∈ C K n, ∃ A : ℂ → ℂ, ∀ s : ℂ, 0 < s.re → s.re < 1 →
      f.Λ s = A s * L i s) : FamilyRH L := by
  intro i s a b z
  obtain ⟨f, hf, A, eq⟩ := lift i
  apply H n hn K ⟨f, hf⟩ s a b
  exact (eq s a b).trans (by rw [z, mul_zero])

#print axioms onLine_prod_iff
#print axioms zeta_iff
#print axioms DirichletRH.riemann
#print axioms dirichlet_iff_primitive
#print axioms continuation_iff
#print axioms HolomorphicRH.delta
#print axioms delta_iff_classical
#print axioms deltaTower_iff
#print axioms Standard.right_iff
#print axioms cuspidal_iff
#print axioms CuspidalRH.specialize

end GrandRH
