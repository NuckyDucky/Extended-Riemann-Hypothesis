import OrbPool
import Mathlib.Combinatorics.Pigeonhole

/-!
## A local block of prime windows

Adapted from Activation/High/Seed.lean (OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0). We use the global
cutoff for old sensors, and the local span for the joint price of new ones.
The logarithmic centers here are in the variable x = u/X.
-/
noncomputable section
namespace OrbArithmetic.Windows
open Filter Real Topology NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes Activation Activation.High
open private hi hi_pos m_ge m_pos small core_gap empty carrier_empty primes_empty from
  OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Seed
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 950000
variable {q d : ℕ} {P : ScaleParams} {wa wb : Nat.Primes → ℝ}

def Hot (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ) (ex : ℝ) (z : ℝ) : Prop :=
  ∀ x ∈ (Batch.mk .first z).window (radius P),
    x ≤ s.b / s.X ∧ log q / d + ex / s.m ≤ s.core.weight x wa

def Cluster (s : Scale q P) (d : ℕ) (wa : Nat.Primes → ℝ)
    (ex span need : ℝ) : Prop :=
  ∃ (Z : Finset ℝ) (u : ℝ), need ≤ (Z.card:ℝ) ∧
    (∀ z ∈ Z, z ∈ Set.Icc u (u+span)) ∧
    (∀ z ∈ Z, Hot s d wa ex z) ∧
    (∀ z ∈ Z, ∀ y ∈ Z, z ≠ y → 2*(radius P).inner ≤ |z-y|)

def blockOf (Z : Finset ℝ) : Block := Z.toList.map (Batch.mk .first)

lemma on_block {Z : Finset ℝ} {b : Batch} (hb : b ∈ blockOf Z) :
    ∃ z ∈ Z, b = Batch.mk .first z := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  exact ⟨z,Finset.mem_toList.mp hz,rfl⟩

lemma local_surplus (s : Scale q P) {Z : Finset ℝ} {u span ex C gain : ℝ}
    (range : ∀ z ∈ Z, z ∈ Set.Icc u (u+span))
    (hot : ∀ z ∈ Z, Hot s d wa ex z)
    (hg : 2 ≤ gain) (he : C * √(log s.m) + gain ≤ ex) :
    Surplus s wa wb (height s d C) [] (blockOf Z) empty gain
      (exp u) (min (hi s) (exp (u+span))) where
  gain_ge := hg
  lo_pos := exp_pos _
  hi_pos := lt_min (hi_pos s) (exp_pos _)
  bounds b hb := by
    obtain ⟨z,hz,rfl⟩ := on_block hb
    let b := Batch.mk .first z
    have cut := (hot z hz b.scale ⟨(b.left_lt_scale _).le,(b.scale_lt_right _).le⟩).1
    exact ⟨exp_le_exp.mpr (range z hz).1,le_min cut (exp_le_exp.mpr (range z hz).2)⟩
  disjoint := by simp [carrier_empty]
  backing := by simp [carrier_empty]
  cutoff b hb x hx p hp := by
    obtain ⟨z,hz,rfl⟩ := on_block hb
    simp only [primes_empty, Finset.notMem_empty, or_false, Band.mem_primes] at hp
    have hxpos := (Batch.mem_window.mp hx).1
    have hxhi := (hot z hz x hx).1
    have : x * s.m < x * p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxhi (m_pos s).le)
        ((small s).trans_le (s.regL.subset (s.regL.core_subset hp)).1)
    exact_mod_cast (mul_lt_mul_iff_right₀ hxpos).mp this
  enough b hb x hx := by
    obtain ⟨z,hz,rfl⟩ := on_block hb
    rw [height,add_assoc,show empty.weight x wb = 0 by simp [Band.weight,primes_empty],add_zero]
    calc
      _ ≤ (s.m:ℝ)*(log q / d) + ex := add_le_add_right he _
      _ = s.m*(log q / d + ex / s.m) := by rw [mul_add,mul_div_cancel₀ _ (m_pos s).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hot z hz x hx).2 (m_pos s).le

theorem seed_local (s : Scale q P) {C ex span need gain : ℝ}
    {cost : Hist → ℝ} (hstep : Step s wa wb (height s d C) cost)
    (cluster : Cluster s d wa ex span need)
    (hg : 2 ≤ gain) (he : C * √(log s.m) + gain ≤ ex) :
    ∃ cap hist Z, exp cap < 1 / s.b ∧ Pool (radius P) cap .first hist Z ∧
      need ≤ (Z.card:ℝ) ∧ cost hist ≤ cost [] + 1 / (s.b:ℝ)^39 +
      8 * (⌈need⌉₊:ℝ) * exp (span-gain/2) := by
  obtain ⟨S,u,hn,range,hot,apart⟩ := cluster
  obtain ⟨Z,hsub,hZ⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hn)
  have hz : ∀ z ∈ Z, Hot s d wa ex z := fun z h => hot z (hsub h)
  have hp : Pool (radius P) (log (hi s)) .first [blockOf Z] Z := by
    refine ⟨fun z h y hy => apart z (hsub h) y (hsub hy), ?_, ?_⟩
    · intro z h
      rw [le_log_iff_exp_le (hi_pos s)]
      refine (hz z h _ (Batch.mem_window.mpr ⟨exp_pos _,?_⟩)).1
      rw [log_exp,add_sub_cancel_left,abs_of_pos (radius P).inner_pos]
      exact core_gap
    · intro z h
      rw [List.flatten_singleton]
      exact List.mem_map_of_mem (Finset.mem_toList.mpr h)
  refine ⟨_,_,_,?_,hp,by rw [hZ]; exact Nat.le_ceil _,?_⟩
  · rw [exp_log (hi_pos s)]
    exact lt_of_le_of_lt
      (le_mul_of_one_le_right (hi_pos s).le (one_le_two.trans (m_ge s))) (small s)
  obtain ⟨U,hU,hcost⟩ := hstep []
  refine (hcost (local_surplus s (fun z h => range z (hsub h)) hz hg he)).trans ?_
  have hnb : 0 ≤ budget s := by unfold budget; positivity
  have hh := min_le_left (hi s) (exp (u+span))
  have hl := (lt_min (hi_pos s) (exp_pos (u+span))).le
  have hold := (mul_le_mul_of_nonneg_left (hU rfl) hl).trans
    ((mul_le_mul_of_nonneg_right hh hnb).trans_eq (FieldTarget.OrbitSchedule.first_charge s))
  refine add_le_add (add_le_add le_rfl hold) ?_
  rw [show (blockOf Z).length = ⌈need⌉₊ by simp [blockOf,hZ]]
  calc
    _ ≤ 8 * exp (-gain/2) * (⌈need⌉₊:ℝ) * (exp (u+span) / exp u) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (min_le_right _ _) (exp_pos _).le) (by positivity)
    _ = _ := by
      rw [← exp_sub,add_sub_cancel_left,sub_eq_add_neg,exp_add,neg_div]
      ring

#print axioms seed_local
end OrbArithmetic.Windows
