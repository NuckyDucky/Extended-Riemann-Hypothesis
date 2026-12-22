import GreenPrimeGram

/-! Joining disjoint cell tables and isolating the arithmetic weights of a pulse pair. -/
namespace GreenGramMerge
open Finset GreenPrimeGram FieldTarget DyadicPrimeWindow
open SuperZetaResearch.LiuComparison
noncomputable section
variable {ι α : Type*}

def T (s : Finset ι) (h : ι → ℝ) := ∑ i ∈ s, h i

def mu (s : Finset ι) (h : ι → ℝ) (f : ι → α → ℝ) (p : α) :=
  (∑ i ∈ s, h i * f i p) / T s h

private theorem combine (a b u v x y L R : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((a+b)*(L+R)-(u+v)*(x+y))/(a+b) =
    (a*L-u*x)/a + (b*R-v*y)/b + a*b/(a+b)*(u/a-v/b)*(x/a-y/b) := by
  have hab := add_pos ha hb
  field_simp
  ring

theorem merge [DecidableEq ι] (s t : Finset ι) (h : ι → ℝ) (f : ι → α → ℝ)
    (p q : α) (hd : Disjoint s t) (hs : 0 < T s h) (ht : 0 < T t h) :
    K (s ∪ t) h f p q / (T s h + T t h) =
      K s h f p q / T s h + K t h f p q / T t h +
      T s h * T t h / (T s h + T t h) *
        (mu s h f p - mu t h f p) * (mu s h f q - mu t h f q) := by
  simp only [K, mu, T, sum_union hd]
  exact combine _ _ _ _ _ _ _ _ hs ht

section Pulse
variable (A : ι → α → Prop) [∀ i p, Decidable (A i p)]

def pulse (c : α → ℝ) (i : ι) (p : α) := if A i p then c p else 0

def W (s : Finset ι) (h : ι → ℝ) (p : α) :=
  ∑ i ∈ s, if A i p then h i else 0

def overlap (s : Finset ι) (h : ι → ℝ) (p q : α) :=
  ∑ i ∈ s, if A i p ∧ A i q then h i else 0

theorem factor (s : Finset ι) (h : ι → ℝ) (c : α → ℝ) (p q : α) :
    K s h (pulse A c) p q =
      c p * c q * (T s h * overlap A s h p q - W A s h p * W A s h q) := by
  have first (r : α) : (∑ i ∈ s, h i * pulse A c i r) = W A s h r * c r := by
    rw [W, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hi : A i r <;> simp [pulse, hi]
  have second : (∑ i ∈ s, h i * pulse A c i p * pulse A c i q) =
      overlap A s h p q * (c p * c q) := by
    rw [overlap, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases hp : A i p <;> by_cases hq : A i q <;> simp [pulse, hp, hq, mul_assoc]
  rw [K, second, first p, first q, T]
  ring

theorem diagonal_pulse (s : Finset ι) (h : ι → ℝ) (c : α → ℝ) (p : α) :
    K s h (pulse A c) p p = c p ^ 2 * W A s h p * (T s h - W A s h p) := by
  rw [factor]
  simp only [overlap, and_self, W]
  ring
end Pulse

theorem sextic_factor (s : Finset ℕ) (h : ℕ → ℝ) (p q : ℕ) :
    K s h F p q = discriminant23PrimeLogWeight p * discriminant23PrimeLogWeight q *
      (T s h * overlap (fun m r => r ∈ cellIndices m) s h p q -
        W (fun m r => r ∈ cellIndices m) s h p * W (fun m r => r ∈ cellIndices m) s h q) :=
  factor (fun m r => r ∈ cellIndices m) s h discriminant23PrimeLogWeight p q

#print axioms merge
#print axioms factor
#print axioms diagonal_pulse
#print axioms sextic_factor
end
end GreenGramMerge
