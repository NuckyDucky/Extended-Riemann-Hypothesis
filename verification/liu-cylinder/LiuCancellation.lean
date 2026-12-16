import LiuCylinder
import LiuDifference

/-!
The real-axis cancellation in OpenAI's class-residue calculation,
translated through OrbitAnalyticTurn.fixed and our dyadic real sign.
The group aggregate and layer calculation do not assume analytic
continuation for separate classes. The grouped equality also records
what follows if one has class-indexed residue functions.
-/
namespace FieldTarget.LiuCancellation
open NumberField PrimePairs PrimePairs.RelativeSelector
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G]

def classes (G : Type) [Group G] [Fintype G] : Finset (ConjClasses G) :=
  Finset.univ.image ConjClasses.mk

def size (C : ConjClasses G) : ℕ :=
  (Finset.univ.filter (fun g : G => ConjClasses.mk g = C)).card

/-- Each class occurs once per element. -/
theorem group_by_class (r : ConjClasses G → ℂ) :
    ∑ C ∈ classes G, (size C : ℂ) * r C = ∑ g : G, r (ConjClasses.mk g) := by
  have h : ∀ g ∈ (Finset.univ : Finset G), ConjClasses.mk g ∈ classes G :=
    fun g hg => Finset.mem_image_of_mem _ hg
  simpa only [size,Finset.sum_const,nsmul_eq_mul] using
    Finset.sum_fiberwise_of_maps_to' h r

/-- The partition is applied after raising Frobenius to its j-th power. -/
theorem powered (g : G) (j : ℕ) :
    ∑ C ∈ classes G, (size C : ℂ) *
      (if ConjClasses.mk (g^j) = C then (1:ℂ) / size C else 0) = 1 := by
  let D := ConjClasses.mk (g^j)
  have hd : D ∈ classes G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hp : 0 < size D :=
    Finset.card_pos.mpr ⟨g^j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_eq_single_of_mem D hd]
  · rw [ite_eq_left (show ConjClasses.mk (g^j) = D from rfl),mul_one_div,
        div_self (by exact_mod_cast hp.ne' : (size D : ℂ) ≠ 0)]
  · intro C _ hne
    rw [ite_eq_right (Ne.symm hne),mul_zero]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {F f : ℂ → ℂ} {x : ℝ}

/-- Our independent real sign calculation suffices for the rational order. -/
theorem rational_zero (hF : IsContinuation ℚ F) (hx : 0 < x) (hy : x < 1) :
    orderPerDegree ℚ F x = 0 := by
  have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hy.ne
  have h : meromorphicZeta F x ≠ 0 := by
    rw [hF.meromorphicZeta_eq_riemannZeta hn]
    exact CylinderDyadic.real_nonzero hx hy
  simp [orderPerDegree,WithTop.untop₀_eq_zero,hF.order_ne_top,
    (hF.meromorphicNFAt _).meromorphicOrderAt_eq_zero_iff,h]

/-- Every rational is fixed. The sum therefore reads the rational field. -/
theorem total (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Fintype Gal(K/ℚ)] (hF : IsContinuation ℚ F) :
    HasResidues (fun p => ∑ g : Gal(K/ℚ), (primeWeight g p : ℂ))
      (fun z => -orderPerDegree ℚ F z) := by
  have hfix (g : Gal(K/ℚ)) : ∀ a, g (algebraMap ℚ K a) = algebraMap ℚ K a := g.commutes
  simpa only [hfix,forall_const,ite_true] using OrbitAnalyticTurn.fixed (algebraMap ℚ K) hF

theorem weighted_real [Fintype Gal(K/ℚ)]
    (r : ConjClasses Gal(K/ℚ) → ℂ → ℂ)
    (hr : ∀ g : Gal(K/ℚ), HasResidues (fun p => (primeWeight g p : ℂ)) (r (ConjClasses.mk g)))
    (hx : 1/2 < x) (hy : x < 1) :
    ∑ C ∈ classes Gal(K/ℚ), (size C : ℂ) * r C x = 0 := by
  obtain ⟨F,hF,_⟩ := existsContinuation ℚ
  have h := HasResidues.sum (t := Finset.univ) (w := fun (g : Gal(K/ℚ)) p => (primeWeight g p : ℂ))
    (r := fun g => r (ConjClasses.mk g)) (fun g _ => hr g)
  rw [group_by_class (fun C => r C x)]
  have he := h.unique (total K hF) (z := (x:ℂ)) hx
  rw [rational_zero hF (by linarith) hy,neg_zero] at he
  exact he

/-- All elements other than the identity, with no per-class analytic input. -/
theorem nonsplit (hf : IsContinuation K f) (hF : IsContinuation ℚ F)
    [Fintype (Layer (algebraMap ℚ K))] :
    HasResidues (fun p => ∑ g : Layer (algebraMap ℚ K), (primeWeight g.val p : ℂ))
      (fun z => orderPerDegree K f z - orderPerDegree ℚ F z) :=
  OrbitAnalyticTurn.layer (algebraMap ℚ K) hf hF

omit [IsGalois ℚ K] in
theorem real_split (hf : IsContinuation K f) (hF : IsContinuation ℚ F)
    (hx : 1/2 < x) (hy : x < 1) (hz : f x = 0) :
    -orderPerDegree ℚ F x = 0 ∧
    (-orderPerDegree K f x) + (orderPerDegree K f x - orderPerDegree ℚ F x) = 0 ∧
    0 < (orderPerDegree K f x - orderPerDegree ℚ F x).re := by
  rw [rational_zero hF (by linarith) hy,neg_zero,sub_zero,neg_add_cancel]
  refine ⟨rfl,rfl,lt_of_le_of_ne (order_nonneg hf hy) ?_⟩
  intro h
  apply order_detects hf hz
  apply Complex.ext
  · exact h.symm
  · rw [orderPerDegree,← Complex.ofReal_intCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_div,Complex.ofReal_im,Complex.zero_im]

def Bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], LiuDifference.Bound L

theorem iff_prime : Bound ↔ LiuPrime.Bound := by
  constructor
  · intro h L _ _ _
    exact (LiuDifference.iff_test L).mp (h L)
  · intro h L _ _ _
    exact (LiuDifference.iff_test L).mpr (h L)

theorem grid_iff : Bound ↔ LiuGrid.Line := iff_prime.trans LiuCylinder.grid_iff
theorem criterion : Bound ↔ _root_.ExtendedRiemannHypothesis.Statement :=
  iff_prime.trans LiuCylinder.criterion

end
end FieldTarget.LiuCancellation

#print axioms FieldTarget.LiuCancellation.powered
#print axioms FieldTarget.LiuCancellation.total
#print axioms FieldTarget.LiuCancellation.weighted_real
#print axioms FieldTarget.LiuCancellation.nonsplit
#print axioms FieldTarget.LiuCancellation.real_split
#print axioms FieldTarget.LiuCancellation.criterion
