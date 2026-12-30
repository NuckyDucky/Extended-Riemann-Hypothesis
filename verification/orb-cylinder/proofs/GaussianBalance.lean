import LiuAverage
import Mathlib.Tactic.Tauto

/-! Partial signs preserving an arbitrary finite family of rounded moments. -/
noncomputable section
namespace FieldTarget.GaussianLabels
open Finset
variable {I J : Type*} [DecidableEq I] [Fintype J]

theorem partial_signs (w : I → J → ℕ) (B : ℕ) (hw : ∀ i j, w i j ≤ B)
    (s : Finset I) :
    ∃ a b : Finset I, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧
      (∀ j, ∑ i ∈ a, w i j = ∑ i ∈ b, w i j) ∧
      2^(s \ (a ∪ b)).card ≤ (s.card * B + 1)^(Fintype.card J) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : 2^s.card ≤ (s.card * B + 1)^(Fintype.card J)
    · exact ⟨∅, ∅, by simp [h]⟩
    let code (t : Finset I) (j : J) :=
      (∑ i ∈ t, w i j) % (s.card * B + 1)
    let encode (t : Finset I) (j : J) : Fin (s.card * B + 1) :=
      ⟨code t j, Nat.mod_lt _ (Nat.succ_pos _)⟩
    have unwrap {t : Finset I} (ht : t ⊆ s) (j : J) : (encode t j).val = ∑ i ∈ t, w i j := by
      refine Nat.mod_eq_of_lt (Nat.lt_succ_of_le ?_)
      calc
        _ ≤ ∑ _i ∈ t, B := sum_le_sum fun i _ => hw i j
        _ = t.card * B := by simp
        _ ≤ _ := Nat.mul_le_mul_right B (card_le_card ht)
    have hc : (univ : Finset (J → Fin (s.card * B + 1))).card < s.powerset.card := by
      simpa [Fintype.card_fun] using lt_of_not_ge h
    obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
      (f := encode) (fun _ _ => mem_univ _)
    replace hx := mem_powerset.mp hx
    replace hy := mem_powerset.mp hy
    let X := x \ y
    let Y := y \ x
    let r := s \ (X ∪ Y)
    have heq : ∀ j, ∑ i ∈ X, w i j = ∑ i ∈ Y, w i j := by
      intro j
      have ht : (∑ i ∈ x, w i j) = ∑ i ∈ y, w i j := by
        rw [← unwrap hx, ← unwrap hy, he]
      rw [← sum_inter_add_sum_sdiff x y, ← sum_inter_add_sum_sdiff y x, inter_comm x y] at ht
      exact Nat.add_left_cancel ht
    have hrs : r ⊆ s := sdiff_subset
    have hr : r ⊂ s := by
      refine ⟨hrs, fun hh => hne ?_⟩
      ext i
      constructor
      · intro hi
        have hm := hh (hx hi)
        simp only [r,X,Y,mem_sdiff,mem_union] at hm
        tauto
      · intro hi
        have hm := hh (hy hi)
        simp only [r,X,Y,mem_sdiff,mem_union] at hm
        tauto
    obtain ⟨a,b,ha,hb,hd,hs,hc'⟩ := ih r hr
    have hXa : Disjoint X a :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ha hj)).2 (mem_union_left _ hi)
    have hYb : Disjoint Y b :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 (mem_union_right _ hi)
    refine ⟨X ∪ a, Y ∪ b, union_subset (Subset.trans sdiff_subset hx) (ha.trans hrs),
      union_subset (Subset.trans sdiff_subset hy) (hb.trans hrs), ?_, ?_, ?_⟩
    · refine disjoint_left.mpr fun i h₁ h₂ => ?_
      rcases mem_union.mp h₁ with hi | hi <;> rcases mem_union.mp h₂ with hj | hj
      · exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
      · exact (mem_sdiff.mp (hb hj)).2 (mem_union_left _ hi)
      · exact (mem_sdiff.mp (ha hi)).2 (mem_union_right _ hj)
      · exact disjoint_left.mp hd hi hj
    · intro j
      rw [sum_union hXa,sum_union hYb,heq j,hs j]
    · have hset : s \ (X ∪ a ∪ (Y ∪ b)) = r \ (a ∪ b) := by
        ext i
        simp only [r,mem_sdiff,mem_union]
        tauto
      rw [hset]
      exact hc'.trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_right B (card_le_card hrs)) 1) _)

/-- Quantise one unit interval of signed moments and retain the sign count.
Any finite family of real coordinates in [-1,1] is permitted. -/
theorem moment_signs (f : I → J → ℝ) (Q : ℕ) (hq : 0 < Q)
    (hf : ∀ i j, |f i j| ≤ 1) (s : Finset I) :
    ∃ a b : Finset I, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ a.card = b.card ∧
      (∀ j, (Q:ℝ) * |(∑ i ∈ a, f i j) - ∑ i ∈ b, f i j| ≤ s.card) ∧
      2^(s \ (a ∪ b)).card ≤ (s.card * (2*Q) + 1)^(Fintype.card J + 1) := by
  classical
  let w : I → Option J → ℕ := fun i j => match j with
    | none => 1
    | some j => ⌊(Q:ℝ) * (1 + f i j)⌋₊
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hnon (i : I) (j : J) : 0 ≤ (Q:ℝ) * (1 + f i j) :=
    mul_nonneg hq'.le (by linarith [(abs_le.mp (hf i j)).1])
  have hw : ∀ i j, w i j ≤ 2*Q := by
    rintro i (_ | j)
    · change 1 ≤ 2*Q
      omega
    · have hh := (Nat.floor_le (hnon i j)).trans
        (show (Q:ℝ)*(1 + f i j) ≤ 2*Q by nlinarith [(abs_le.mp (hf i j)).2])
      change ⌊(Q:ℝ) * (1 + f i j)⌋₊ ≤ 2*Q
      exact_mod_cast hh
  obtain ⟨a,b,ha,hb,hd,he,hc⟩ := partial_signs w (2*Q) hw s
  have hab : a.card = b.card := by simpa [w] using he none
  refine ⟨a,b,ha,hb,hd,hab,?_,by simpa using hc⟩
  intro j
  have hs (u : Finset I) :
      ((∑ i ∈ u, w i (some j) : ℕ) : ℝ) ≤ Q * ((u.card:ℝ) + ∑ i ∈ u, f i j) ∧
      (Q:ℝ) * ((u.card:ℝ) + ∑ i ∈ u, f i j) ≤ (∑ i ∈ u, w i (some j) : ℕ) + (u.card:ℝ) := by
    have hi : (∑ i ∈ u, (Q:ℝ)*(1 + f i j)) = (Q:ℝ) * (u.card + ∑ i ∈ u, f i j) := by
      rw [← mul_sum, sum_add_distrib]
      simp
    rw [← hi, Nat.cast_sum]
    constructor
    · exact sum_le_sum fun i _ => Nat.floor_le (hnon i j)
    · have hu := sum_le_sum (s := u) (fun i _ =>
        (Nat.lt_floor_add_one ((Q:ℝ)*(1 + f i j))).le)
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul,mul_one] at hu
      exact hu
  obtain ⟨ha1,ha2⟩ := hs a
  obtain ⟨hb1,hb2⟩ := hs b
  rw [he (some j),hab] at ha1 ha2
  have hbs : (b.card:ℝ) ≤ s.card := by exact_mod_cast card_le_card hb
  rw [← abs_of_pos hq', ← abs_mul,abs_le]
  constructor <;> linarith

end FieldTarget.GaussianLabels
#print axioms FieldTarget.GaussianLabels.partial_signs
#print axioms FieldTarget.GaussianLabels.moment_signs
