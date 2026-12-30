import GreenFieldEnergy
import GreenGramMerge
import GreenFoldPaint

noncomputable section
namespace GreenFieldGram
open GreenFieldEnergy GreenPrimeGram GreenGramMerge GreenWaveEnergy GreenWaveCell
open GreenWavePaint Finset FieldTarget DyadicPrimeWindow ArtinPrimitiveRootsConjecture
open scoped Classical

variable {α : Type} (w : ℕ → ℝ) (F : ℕ → α → ℝ) (p q : α)

/-- Split by successive bits. A zero-mass child needs no division. -/
def tree : ℕ → Finset ℕ → ℝ
  | 0, S => K S w F p q
  | n+1, S =>
    let A := S.filter (fun i => i.testBit n = true)
    let B := S \ A
    let a := T A w
    let b := T B w
    if 0 < a ∧ 0 < b then
      (tree n A / a + tree n B / b + a*b/(a+b) *
        (mu A w F p - mu B w F p) * (mu A w F q - mu B w F q)) * (a+b)
    else K S w F p q

theorem tree_eq (n : ℕ) (S : Finset ℕ) : tree w F p q n S = K S w F p q := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [tree]
    dsimp only
    split
    · rename_i ht
      let A := S.filter (fun i => i.testBit n = true)
      have e := GreenGramMerge.merge A (S \ A) w F p q (Finset.disjoint_left.mpr fun _ ha hs => (mem_sdiff.mp hs).2 ha) ht.1 ht.2
      rw [Finset.union_sdiff_of_subset (show A ⊆ S from filter_subset _ _)] at e
      rw [ih,ih]
      exact ((div_eq_iff (add_pos ht.1 ht.2).ne').mp e).symm
    · rfl

variable (f : ℕ → ℝ) (U V : ℝ)

def folded (i : ℕ) := -2 * (GreenFoldPaint.q (f i)).imJ

def total (D : Finset α) (n : ℕ) :=
  ∑ a ∈ D, ∑ b ∈ D, tree (h U V) F a b n (s U V)

theorem gram_test (D : Finset α) (n : ℕ) (hf : ∀ i, ∑ a ∈ D, F i a = f i)
    {B : ℝ} (hb : 0 < B) :
    pos f U V ≤ B ↔ total F U V D n ≤
      4*B*(B-net f U V) + energy (s U V) (h U V) (folded f) := by
  rw [GreenFieldEnergy.test f U V hb,gap,sub_le_iff_le_add]
  have he : folded f = fun i => |f i| := funext fun i => GreenFoldPaint.read_j _
  simp only [total,tree_eq,sum_K,hf,he]

/-- For the centered field score the two columns are the integer baseline
and the negative degree-weighted sum over split primes. -/
def columns (i : ℕ) (a : Bool) : ℝ :=
  let base : ℝ := ((i - i/2 : ℕ) : ℝ)
  if a then base else f i - base

theorem test (n : ℕ) {B : ℝ} (hb : 0 < B) :
    pos f U V ≤ B ↔ total (columns f) U V univ n ≤
      4*B*(B-net f U V) + energy (s U V) (h U V) (folded f) := by
  apply gram_test _ _ _ _ _ _ _ hb
  intro i
  simp [columns]

theorem wave_test {A I : Type} [Fintype I] [DecidableEq I]
    (seed : A → ℕ → ℝ) (rules : ℕ → A → Rule A I ℕ) (m : ℕ) (v : A)
    {B : ℝ} (hb : 0 < B) :
    let z := wave seed rules m v
    pos (z 1) U V ≤ B ↔
      (∑ i ∈ s U V, h U V i) * (∑ i ∈ s U V, h U V i * z 2 i) -
      (net (z 1) U V)^2 ≤ 4*B*(B-net (z 1) U V) +
        energy (s U V) (h U V) (folded (z 1)) := by
  intro z
  rw [GreenFieldEnergy.test _ _ _ hb,gap,sub_le_iff_le_add]
  have hz : ∀ i, z 2 i = (z 1 i)^2 := wave_power seed rules m v 2
  simp only [energy,net,hz,folded,GreenFoldPaint.read_j]

def budget (depth : ℝ → ℝ → ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∃ δ > 0, ∀ t : ℝ, ∃ u ≥ t, 0 ≤ u ∧
    let v := (1+δ)*u
    let B := Real.exp (κ*u)
    total (columns f) u v univ (depth u v) ≤
      4*B*(B-net f u v) + energy (s u v) (h u v) (folded f)

theorem criterion (depth : ℝ → ℝ → ℕ) :
    budget f depth ↔ CofinalPositiveCellArea f := by
  simp only [budget,CofinalPositiveCellArea,← test _ _ _ _ (Real.exp_pos _),pos]

theorem all_fields (depth : ℝ → ℝ → ℕ)
    (hd : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      (∃ ζ : L, IsPrimitiveRoot ζ 12) → (Discriminant23GaloisField →ₐ[ℚ] L) →
      budget (centeredSplitPrimeCellScore L) depth)
    (K : Type*) [Field K] [NumberField K] : DedekindZetaRH K :=
  GreenFieldEnergy.all_fields depth (fun L _ _ _ r i =>
    (GreenFieldEnergy.criterion _ depth).mpr ((criterion _ depth).mp (hd L r i))) K

#print axioms tree_eq
#print axioms gram_test
#print axioms test
#print axioms wave_test
#print axioms criterion
#print axioms all_fields
end GreenFieldGram
