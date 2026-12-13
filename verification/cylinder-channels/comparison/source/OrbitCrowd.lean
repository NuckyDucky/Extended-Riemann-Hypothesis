import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite occupancy of boundary strips
The mesh interface is from OpenAI math, Primes/Round/Mesh. Points in a
strip have distinct integer bins after normalizing the minimum spacing.
-/
namespace FieldTarget.OrbitCrowd
open Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

theorem count {ι : Type*} {U δ y : ℝ} (P : Finset ι) (x : ι → ℝ)
    (hu : 0 < U) (hδ : 0 ≤ δ)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|) :
    ((P.filter fun p => |x p - y| ≤ δ).card:ℝ) ≤ 2*δ*U+1 := by
  let S := P.filter fun p => |x p - y| ≤ δ
  let v (p : ι) := (x p - y + δ)*U
  have bounds {p : ι} (hp : p ∈ S) : 0 ≤ v p ∧ v p ≤ 2*δ*U := by
    obtain ⟨hl,hr⟩ := abs_le.mp (mem_filter.mp hp).2
    exact ⟨mul_nonneg (by linarith) hu.le, mul_le_mul_of_nonneg_right (by linarith) hu.le⟩
  have size : S.card ≤ (range (⌊2*δ*U⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun p => ⌊v p⌋₊)
    · intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (bounds hp).2))
    intro p hp r hr he
    change ⌊v p⌋₊ = ⌊v r⌋₊ at he
    by_contra hne
    have h := (div_le_iff₀ hu).mp (hsep p (mem_filter.mp hp).1 r (mem_filter.mp hr).1 hne)
    have hd : 1 ≤ |v p - v r| := by
      rw [show v p - v r = (x p-x r)*U by unfold v; ring, abs_mul, abs_of_pos hu]
      exact h
    have hl := Nat.floor_le (bounds hp).1
    have hr' := Nat.lt_floor_add_one (v p)
    rw [he] at hl hr'
    exact hd.not_gt (abs_lt.mpr (by
      constructor <;> linarith only [hl,hr',Nat.floor_le (bounds hr).1,Nat.lt_floor_add_one (v r)]))
  rw [card_range] at size
  have h : (S.card:ℝ) ≤ (⌊2*δ*U⌋₊ : ℝ)+1 := by exact_mod_cast size
  exact h.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

theorem strips {ι : Type*} {N : ℕ} {B R δ U : ℝ} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (hu : 0 < U) (hδ : 0 ≤ δ) (hR : 4*B ≤ R)
    (hsep : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → 1/U ≤ |x p - x r|)
    (t : ℝ) (S : Finset ι) (hs : S ⊆ P)
    (h : ∀ p ∈ S, ∃ (i : Fin N) (k : ℤ), |(k:ℝ)*B| ≤ R ∧ |x p + t - g.left i k| ≤ δ) :
    (S.card:ℝ) ≤ (N:ℝ)*(2*R/B+1)*(2*δ*U+1) := by
  classical
  have hB := g.period_pos
  let m := ⌊R/B⌋
  let K := Icc (-m) m
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg (by linarith) hB.le)
  have hK : (K.card : ℝ) ≤ 2*R/B+1 := by
    have he := congrArg (fun a : ℤ => (a : ℝ)) (Int.card_Icc_of_le (-m) m (by omega))
    push_cast at he
    change ((Icc (-m) m).card:ℝ) ≤ _
    rw [he, mul_div_assoc]
    unfold m
    linarith only [Int.floor_le (R/B)]
  let I := (univ : Finset (Fin N)) ×ˢ K
  let row (a : Fin N × ℤ) := P.filter fun p => |x p - (g.left a.1 a.2 - t)| ≤ δ
  have cover : S ⊆ I.biUnion row := by
    intro p hp
    obtain ⟨i,k,hk,hy⟩ := h p hp
    rw [abs_mul,abs_of_pos hB] at hk
    obtain ⟨hl,hr⟩ := abs_le.mp ((le_div_iff₀ hB).mpr hk)
    have hk1 : -k ≤ m := Int.le_floor.mpr (by push_cast; linarith only [hl])
    have hk2 : k ≤ m := Int.le_floor.mpr hr
    refine mem_biUnion.mpr ⟨(i,k),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨by dsimp; omega,hk2⟩⟩,
      mem_filter.mpr ⟨hs hp,?_⟩⟩
    change |x p - (g.left i k - t)| ≤ δ
    rwa [show x p - (g.left i k - t) = x p+t-g.left i k by ring]
  have cardI : (I.card:ℝ) ≤ (N:ℝ)*(2*R/B+1) := by
    unfold I
    rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  calc
    _ ≤ ((∑ a ∈ I, (row a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)
    _ ≤ ∑ _a ∈ I, (2*δ*U+1) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a _ => count (y := g.left a.1 a.2 - t) P x hu hδ hsep
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cardI (by positivity)

end FieldTarget.OrbitCrowd

#print axioms FieldTarget.OrbitCrowd.count
#print axioms FieldTarget.OrbitCrowd.strips
