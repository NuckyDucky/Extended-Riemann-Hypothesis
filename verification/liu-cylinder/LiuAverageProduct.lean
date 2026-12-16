import LiuAverageField
import LiuAverageSplit

/-!
A prime coefficient formula outside a fixed finite set suffices.
One polynomial product works for every permitted shift and every
starting cut. The transfer also keeps the requested rate when the
input already has that rate.
-/
noncomputable section
namespace FieldTarget.LiuAverage
open NumberField Finset LiuPrime Filter Topology Real
open scoped NumberField Classical

theorem large_prime {δ T : ℝ} (hδ : δ ≤ 1/16) {M : ℕ} (hT : 128+4*(M:ℝ) ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    (p : Nat.Primes) (hp : p ∈ P) : M < p.val := by
  have ht : 0 < T := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hpp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hu : δ*T ≤ 1/16*T := by gcongr
  have hl := abs_le.mp ((hs p).mp hp)
  have hx : (M:ℝ) < p.val := by linarith [hl.1,log_le_sub_one_of_pos hpp]
  exact_mod_cast hx

variable (K : Type) [Field K] [NumberField K]

def productAt (a : 𝓞 K) (T : ℝ) := valueProduct (minpoly ℤ a) (length T)

theorem all_shifts [IsGalois ℚ K] (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    {δ T : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) (hT : 128+4*(exceptions K a:ℝ) ≤ T)
    {i : ℕ} (hi : (i:ℝ)/T ≤ δ*T) {P : Finset Nat.Primes} (hs : support δ T i P)
    (p : Nat.Primes) (hp : p ∈ P) : Split K p ↔ p.val ∣ productAt K a T := by
  have ht : 128 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) (exceptions K a)]
  have hL : (0:ℝ) < length T := by exact_mod_cast length_pos T
  have hw := (window hd hδ ht hi hs p hp).2.2
  have hle : (p.val:ℝ) / length T ≤ 1 := by
    linarith [(tolerance_bounds hδ (show 0 ≤ T by linarith)).2]
  rw [div_le_iff₀ hL,one_mul] at hle
  exact split_iff_dvd K a ha p (large_prime hδ hT hi hs p hp) (by exact_mod_cast hle)

theorem mass_of_primes {c : ℕ → ℝ} {M : ℕ}
    (he : ∀ p : Nat.Primes, M < p.val → combined K p.val = c p.val)
    {δ : ℝ} (hδ : δ ≤ 1/16) {γ C : ℝ}
    (hb : ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T → ∀ P : Finset ℕ,
      (∑ m ∈ P, c m * gaussian (beta δ*T) (log m-(T-(i:ℝ)/T))) ≤ 1+C*exp (-(γ*T))) :
    ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T → ∀ P : Finset Nat.Primes, support δ T i P →
      mass K δ T i P ≤ 1/2+C/2*exp (-(γ*T)) := by
  filter_upwards [hb,eventually_ge_atTop (128+4*(M:ℝ))] with T h hT
  intro i hi P hs
  have hm := mass_le_combined K P δ T i
  have hle : 2*mass K δ T i P ≤ 1+C*exp (-(γ*T)) := by
    refine hm.trans (le_trans (le_of_eq ?_) (h i hi (P.image (fun p => p.val))))
    apply sum_congr rfl
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    rw [he p (large_prime hδ hT hi hs p hp)]
  linarith

theorem rows_of_mass [IsGalois ℚ K] (a : 𝓞 K) (ha : 0 < RingOfIntegers.exponent a)
    {δ : ℝ} (hd : 0 < δ) (hδ : δ ≤ 1/16) {γ C : ℝ} (hg : 0 < γ) (hγ : γ ≤ rate δ)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T →
      ∀ P : Finset Nat.Primes, support δ T i P → mass K δ T i P ≤ 1/2+C*exp (-(γ*T))) :
    ∀ᶠ T : ℝ in atTop, ∀ i : ℕ, (i:ℝ)/T ≤ δ*T → ∀ P : Finset Nat.Primes, support δ T i P →
      ∀ n ≤ length T, meanRow (Module.finrank ℚ K) (productAt K a T) δ T i P n ≤
        1/2 + inflate C * exp (-(γ*T)) := by
  filter_upwards [hb,eventually_ge_atTop (128+4*(exceptions K a:ℝ))] with T h hT
  intro i hi P hs n hn
  have ht : 128 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) (exceptions K a)]
  have ht' : 0 < T := by linarith
  have hx := estimate K hd hδ ht hi hs (all_shifts K a ha hd hδ hT hi hs) hn
  have he : tolerance δ T ≤ exp (-(γ*T)) := by
    rw [tolerance,exp_le_exp]
    unfold rate at hγ
    linarith [mul_le_mul_of_nonneg_right hγ ht'.le]
  have hm : 0 ≤ mass K δ T i P := by
    rw [mass_eq]
    exact sum_nonneg fun p _ => mul_nonneg (coeff_nonneg K δ T i p)
      (le_trans (by norm_num) (density_bounds p).1)
  have hu : exp (-(γ*T)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hg ht').le)
  exact (transfer (exp_pos _) hu
    (hx.trans (mul_le_mul_of_nonneg_right (by linarith : tolerance δ T/2 ≤ exp (-(γ*T))/2) hm))).2
      (h i hi P hs)

end FieldTarget.LiuAverage
end
#print axioms FieldTarget.LiuAverage.all_shifts
#print axioms FieldTarget.LiuAverage.mass_of_primes
#print axioms FieldTarget.LiuAverage.rows_of_mass
