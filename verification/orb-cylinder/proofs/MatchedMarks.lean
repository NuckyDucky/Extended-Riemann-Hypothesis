import LiuRingDiagonal

/-! Bounded same-prime correlations, before taking the sum. -/
noncomputable section
namespace FieldTarget.GaussianMarkers
open Finset LiuAverage LiuDifference RingPaint
variable {I J : Type*}
def sign (b : Bool) : ℝ := if b then 1 else -1

def read (s : Finset I) (w : I → ℝ) (u : I → ℝ) (f : I → Bool) :=
  ∑ p ∈ s, w p * u p * sign (f p)

def miss (s : Finset I) (w : I → ℝ) (f g : I → Bool) :=
  ∑ p ∈ s, if f p = g p then 0 else w p

theorem matched (s : Finset I) (w : I → ℝ) (f g : I → Bool) :
    read s w (sign ∘ g) f = (∑ p ∈ s, w p) - 2 * miss s w f g := by
  rw [read, miss, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply]
  cases f p <;> cases g p <;> simp [sign] <;> ring

theorem rare_agreement {δ T : ℝ} {i : ℕ} {P : Finset Nat.Primes}
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 100 ≤ δ^2/10^12*T)
    (hi : (i:ℝ)/T ≤ δ*T) (hs : support δ T i P) (f g : Nat.Primes → Bool) :
    read P (term δ T i) (sign ∘ g) f + total P (term δ T i) ≤
      2 * ((P.filter fun p => f p = g p).card : ℝ) * small δ T ^ 2 := by
  have he :
      read P (term δ T i) (sign ∘ g) f + total P (term δ T i) =
      2 * ∑ p ∈ P.filter (fun p => f p = g p), term δ T i p := by
    rw [matched, total, miss, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split <;> ring
  rw [he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => (atom hd hd' ht hi hs (mem_filter.mp hp).1).2

/-- Each template may be given by bounded coordinates in the same fixed row family.
If all of those rows look alike, there is little mass on disagreements. -/
theorem separate [Fintype J] (s : Finset I) (w : I → ℝ) (f g : I → Bool)
    (u : J → I → ℝ) (a b : J → ℝ)
    (hf : ∀ p ∈ s, sign (f p) = ∑ j, a j * u j p)
    (hg : ∀ p ∈ s, sign (g p) = ∑ j, b j * u j p)
    (ha : ∀ j, |a j| ≤ 1) (hb : ∀ j, |b j| ≤ 1)
    {e : ℝ} (he : ∀ j, |read s w (u j) f - read s w (u j) g| ≤ e) :
    2 * miss s w f g ≤ (Fintype.card J : ℝ) * e := by
  have hsum : 4 * miss s w f g =
      ∑ j, (a j - b j) * (read s w (u j) f - read s w (u j) g) := by
    unfold miss read
    simp only [← sum_sub_distrib,mul_sum]
    rw [sum_comm (s := (univ : Finset J)) (t := s)]
    refine sum_congr rfl fun p hp => ?_
    calc
      _ = (sign (f p) - sign (g p)) * (w p * (sign (f p) - sign (g p))) := by
        cases f p <;> cases g p <;> simp [sign] <;> ring
      _ = ((∑ j, a j * u j p) - ∑ j, b j * u j p) *
          (w p * (sign (f p) - sign (g p))) := by
            exact congrArg (fun x => x * (w p * (sign (f p) - sign (g p))))
              (congrArg₂ (· - ·) (hf p hp) (hg p hp))
      _ = _ := by
        rw [← sum_sub_distrib,sum_mul]
        exact sum_congr rfl fun j _ => by ring
  have hbound : 4 * miss s w f g ≤ ∑ _j : J, 2*e := by
    rw [hsum]
    apply sum_le_sum
    intro j _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (by linarith [abs_sub (a j) (b j),ha j,hb j]) (he j)
      (abs_nonneg _) (by norm_num)
  rw [sum_const,card_univ,nsmul_eq_mul] at hbound
  linarith
end FieldTarget.GaussianMarkers

#print axioms FieldTarget.GaussianMarkers.rare_agreement
#print axioms FieldTarget.GaussianMarkers.separate
